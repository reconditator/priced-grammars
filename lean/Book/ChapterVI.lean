/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.StrongLaw

/-!
# Statements — Chapter VI: Estimation and tuning

This file states, as one Lean theorem per clause, the results labelled VI.1, … of *Stochastic
Context-Free Grammars and the Harmonic Mean*. Each theorem's docstring opens with its label and the
statement. Each theorem is proved by `exact` with a term that names declarations of the library
`PricedGrammars`, so the theorem is the library's result assembled into the statement. Each
theorem's name says what the theorem proves, in the library's words; where the theorem restates one
theorem of the library it carries that theorem's name, with a word added where the bare name would
mislead or would repeat another statement's name. A statement about a witness grammar has a name
that begins `witness_` and names the grammar. The docstring head carries a key, such as E-VI-1, and
a label, VI.1, by which these docstrings cite the statement; the printed book numbers its results by
their place in its chapters. Two paragraphs recur in the docstrings. `Reading:` says how the binders
encode the sentence: which Lean object each symbol is, and how a quantifier or hypothesis is
carried. `Widened:` says where the theorem is more general than its clause in the chapter's usual
setting: a hypothesis it does not use, a wider range, or a fact it adds; the clause in that setting
follows. The clause is the statement a label names; words in quotation marks after a label, or set
beside the clause, are the wording the theorem formalises. A label with an `M`, such as VI.M1, is a
statement of the supporting mathematics, and a label that begins with another numeral, such as I.13
or II.2, is a statement of that chapter. A label with a `D` names a definition; the ones cited here
are, in the library's names: I.D4, a positive charge (`IsPositiveCharge`); I.D11, the expected
charge of a law (`expectedCharge`); I.D16 and I.D21, the named law of a table of positive weights
(`namedRows`); I.D19, its tree totals (`NamedLaw.treeTotal`, `DerivationLaw.weightedTreeOp`); I.D23,
the read-off at a share scale (`shareScaleReadOff`); I.D25, the size-biased production law and its
shares (`sizeBiasedLaw`, `sizeBiasedShares`); II.D4, expected visits and uses (`treeLawVisitation`,
`drawnUses`); VI.D3, count vectors that conserve flow and are anchored (`ConservesFlow`,
`IsAnchored`); VI.D10, regular estimators (`IsRAL`, `IsClassicallyRegular`); VI.D11, observation
data and their fit (`ObservationData`, `emLikelihoodAt`); VI.D12, the records of a law seen through
its finished derivations (`finishedRecordLaw`); VI.D18, a refinement
(`GrammarCoarsening.Refinement`); VI.D19, the coordinates with one pivot production per rule
(`Skeleton.witnessProduction`, `Skeleton.PivotChoice`). `JUNK VALUE` marks the value Lean's total
functions give where the mathematical object is not defined.

## Main results

* `pooled_safety`, `pooled_strong_consistency` (VI.3): for every corpus, at every charge, the pooled
  estimate is a closed share vector with support exactly the data support and its re-priced grammar
  is safe; under the data model it is strongly consistent.
* the clauses E-VI-4 (a)–(c) (VI.4), `tendsto_countSystemShares_of_tendsto_uses` (VI.4′): the count
  system of a corpus has one solution on the visited rules; the plug-in estimate is the
  maximum-likelihood share vector of the complete-derivation likelihood, and it is strongly
  consistent; the share map at counts converges along any counts that, scaled, converge to the
  expected uses.
* `tendsto_countSystemShares_of_isAnchored`, `tendsto_countSystemShares_isGatedClosedShare`
  (VI.4′(e)): the same where the limit counts have zeros but give every rule positive mass; the
  limit is a closed share vector.
* `shareLaw_identifiability` (VI.5): from complete derivations, shares are identified exactly on the
  rules visited with positive probability.
* `tendstoInDistribution_pooled_and_plugIn`, the clauses E-VI-7 (a)–(f) (VI.6, VI.7): both
  estimators are asymptotically normal, and the plug-in estimate is efficient among all classically
  regular estimators, its limit law `𝒩(0, I(m_true)⁻¹)`.
* the clauses E-VI-9 (a)–(f) (VI.9): EM in shares keeps every round subcritical, and a round never
  lowers the log-likelihood; `hasFDerivWithinAt_emLikelihood_face_of_emStep_eq`: a closed fixed
  point is stationary within its face; `witness_treeSkeleton_localMStep_lowers_fit`: the local
  step can lower the fit.
* `capped_prod_draw_eq_prod_pow_count`, `capped_logLik_le` (VI.11): where no draw is rejected the
  capped likelihood reads the counts alone; a log-likelihood written in visit numbers and frequency
  rows is greatest at those rows.
* `witness_branchOrHalt_exists_margin_of_haltBatch` (VI.13(i)): off the box event the margin arm
  can certify a supercritical law.
* the clauses E-VI-13 (i)–(iv) (VI.13): from samples, an outside law is imported with a certified
  margin, refused as certified supercritical, or the decision abstains.
* `shareMixing_safe`, `shrinkToward_equalShares_pricesSafely`,
  `softmaxShare_range_gauge_pricesSafely`, `integral_pricesSafely_and_bind_shareLaw`,
  `witness_treeSkeleton_chargedLfp_branchShares`,
  `witness_treeSkeleton_lintegral_nodeCount_bind_eq_top`,
  `witness_treeSkeleton_not_hasFiniteMeanSize_bind`, `witness_treeSkeleton_uniformSegmentLaw_mem`,
  `witness_treeSkeleton_uniformSegmentLaw_bind_ne_shareLaw` (VI.15, VI.17, VI.18): mixing and
  per-rule assembly of share vectors, shrinking toward equal shares, and the share softmax keep
  every share vector safe at every charge, while a derivation drawn from the pricing of a share
  vector itself drawn at random can have infinite expected size.
* the clauses E-VI-19 (a) to E-VI-22 (c), `cutIf_fderiv_expectedCharge_emphasisChart`,
  `cutIf_fiber_chart` (VI.19–VI.22, VI.27, VI.28): gradients and the metric in closed form, one
  adjoint solve per gradient, the global and local behaviour of Levenberg–Marquardt and Newton
  steps, and their behaviour when the residual Jacobian has constant rank short of full.
* `countTarget_closedForm`, `cutIf_chargedLfp_eq_iff_sum_div_prodChargeFun_eq`,
  `augmentedCount_pos_conservesFlow_isAnchored`, `countConditions_closest_theory`,
  `witness_countRefusalSkeleton_not_usesMeetCountConditions` (VI.24, VI.29–VI.32): targets in
  expected counts, in solved charges by an interval check, a prior read as counts, and count
  conditions settled by the one closest law or a refusal.
* `temperedShares_safe`, `shrinkToward_base_margins` (VI.25, VI.26): tempered shares are strictly
  positive and safe at every temperature; shrinking toward a base keeps a margin on the spectral
  radius.
* `mapRound_spec`, `emLikelihoodAt_le_of_emQAt_le` (VI.33, VI.34): the MAP round is strictly
  positive at every round, and every round that scores the posterior expected counts at least as
  well ascends.
* `forgetRows_repricedOutput_law`, `refinedShares_theory` (VI.35): a split loses no fit, and
  forgetting a law whose copies agree carries it onto a proper subcritical law of the unsplit
  grammar; `witness_splitMergeGrammar_mergeBack_fit_lt_of_complete`: a merge back can lower the fit.
* the clauses E-VI-37 (a)–(c) (VI.37): every limit table at a wall point has the wall point as its
  size-biased production law in the direction the charges diverge; the exits are not fixed.
* the clauses E-VI-38 (a)–(f)(iii) (VI.38): a critical law sits on the wall at each critical
  component; the shares read from its size tilts converge at every rule, with the limit given at
  every rule with at most one maximal critical component and, when no critical component reaches
  another, at every rule; the closure of the chart's image is the set of laws of spectral radius at
  most one; the size tilt of every safe law ends at its wall.
* the clauses E-VI-39 (a)–(c) (VI.39): a supercritical environment seen through its finished
  derivations draws the conditioned law; the plug-in is consistent at the conditioned import when
  that law is safe, and otherwise its rows converge and its shares converge at every rule with at
  most one maximal critical component; beyond, the limit along safe laws can depend on the path,
  and on one grammar the plug-in's shares almost surely have no limit.
* the clauses E-VI-40 (a)–(d)(ii), `ae_tendsto_plugIn_mStep`, `arm_mStep_of_ruleMass_eq_zero`
  (VI.40): the M-step at any law of finite expected size is the moment-matching projection, a
  Pythagorean identity; the plug-in reproduces the mean accumulated charge; the average of fitted
  grammars by the share map.
* the clauses E-VI-41 (a)–(e) (VI.41): a linear objective of the expected uses under count
  conditions — its value bounds every law, is approached where some strictly positive flow meets the
  conditions, is attained at a vertex and by a law exactly when an optimum is anchored.
* the clauses E-VI-42 (a)–(c), `contDiff_drawnChart_softmaxShare_comp`,
  `fderiv_sum_mul_log_drawnChart_comp` (VI.42): the log-likelihood gradient in share logits by one
  adjoint solve; every point in logits is a safe share vector.
* `exists_lt_countLogLik_gradientStep`, `exists_lt_log_emLikelihood_gradientStep` (VI.42(c)): a
  short enough gradient step raises the fit.
* the clauses E-VI-43 (a)–(b) (VI.43): a fit at a size target is the size tilt of the fit, the
  closest law on the observed support; the size-constrained maximum likelihood differs.
* the clauses E-VI-44 (a)–(e) (VI.44): the Jacobian determinants of the chart, of the expected uses
  and of their composite in witness-pivot coordinates, every factor positive.
* the clauses E-VI-45 (a)(i)–(d) (VI.45): the solved charge and the spectral radius are not
  quasi-convex in the shares; the share segment is neither a geometric nor a uses mixture; the
  expected uses are convex coordinates and the log-weights straight ones.
* `witness_tiedRows_isLocalMinOn_not_global`, `witness_tiedRows_isLocalMaxOn_not_global`
  (VI.45(a)(v), local optima that are not global): over a segment of share vectors with tied rows
  the solved charge has a local minimum that is not global, and over another segment, at other
  charges, a local maximum that is not global.
* `kolmogorovDist_corpusTotal_le_and_cumulantVector`,
  `isDataSample_kolmogorovDist_corpusTotal_le_shareLaw` (VI.46): the distance of a corpus total to
  the normal law, read from the pricing before any draw.
* `kolmogorovDist_corpusTotal_le_of_mass_eq_one`, `kolmogorovDist_count_le` (VI.46): the same
  distance at a critical law that finishes with probability one, given a third moment, and for
  counts, given none.
* `strictConvexOn_countDivergence_of_isAnchored` (VI.31(a)): the count function is strictly convex
  on the anchored flows, zeros included.
* `discDiv_map_le`, `ae_tendsto_weightedAverage`, `kolmogorovDist_inv_sqrt_mul_sum_le_21_div_4`,
  `isLocallyAsymptoticallyNormal_exists_eq_conv`,
  `tendsto_integral_withDensity_exp_of_tendsto_gaussian`, `mul_log_div_add_lt`,
  `spectralRadius_eq_of_lumping`, `spectralRadius_blockOn_preimage_eq_of_lumping` (VI.M1–VI.M7): the
  supporting mathematics — the data-processing inequality for the relative entropy of finite
  measures, a weighted strong law under pairwise independence and a second moment, the Berry–Esseen
  theorem with the constant 21/4, Hájek's convolution theorem, Le Cam's third lemma in its Gaussian
  form, the strict log-sum inequality at two terms, and the equal spectral radii of a nonnegative
  matrix and its lumping along an onto map of the indices, whole and block by block.
* `hasSubgaussianMGF_of_mem_Icc`, `measure_sum_ge_le_of_iIndepFun`, `strong_law_ae_real`,
  `tendstoInDistribution_clt_multivariateGaussian`, `tendstoInDistribution_deltaMethod`,
  `tendstoInDistribution_deltaMethod_of_aemeasurable`,
  `tendstoInDistribution_of_tendstoInMeasure_sub`, `real_inner_le_norm`,
  `posSemidef_covMatrix_sub_crossCovMatrix`, `geom_mean_le_arith_mean_weighted`,
  `exp_bound_and_sum_le_exp`, `hasFDerivAt_tsum_of_isPreconnected`,
  `hasDerivAt_tsum_of_isPreconnected`, `norm_image_sub_le_of_norm_hasFDerivWithin_le'`,
  `lfp_eq_iSup_iterate`, `measure_limsup_eq_one`, `tendsto_stirlingSeq_sqrt_pi`,
  `measureReal_biUnion_eq_sum_powerset`,
  `sum_measureReal_sub_sum_measureReal_inter_le_measureReal_biUnion`, `exists_seq_tendsto_ae`,
  `analyticAt_tsum_pow_mul`, `exists_nonneg_eq_sum_of_forall_nonneg`, `isCompact_univ_pi` (VI.M8):
  the standard theorems named in Volume III.

## Modeling decisions

Each theorem's `Reading:` paragraph repeats the conventions below that it uses.

* **Admissible grammar.** `G.IsAdmissibleGrammar s γ` (skeleton `G`, start `s`, charge `γ`):
  preconditioned at `s`, productive, and the charge positive on every active production — the three
  admissibility clauses and nothing else.
* **Words.** A *share vector* is strictly positive and sums to the out-degree `n_R` at every rule; a
  *closed* share vector may vanish at some productions, and its *support* is where it does not.
  *Interior* means strictly positive; a *face* is a set of closed share vectors with a common
  support. A closed share vector has *productive support*, or is *gated*, when the grammar cut down
  to its support is still productive, and it is then priced by that support, its *mask*. *Orphans*
  are rules the start does not reach along the support. The *from-zero solve* is the limit of the
  pricing equation iterated from zero; its values are the solved charges. A closed share vector is
  *fed* by observation data when it is gated and gives every observation positive probability.
* **The two arms.** A flag `cut : Bool` selects the priced skeleton `G.cutIf cut`: `G` itself
  (`false`, the full arm), or the cut skeleton `G_cut` (`true`, the cut arm), which keeps only the
  references inside a component. "Priced on `G` or by its cut pricing" is called clause (C) in the
  docstrings below; (C1) names the cut pricing and its cut law, (C2) says that on the cut arm the
  count system, the share map and the root mass are those of `G_cut`, and (C3) that every other
  object of a statement is that of the priced skeleton. The productions are those of `G`, so every
  production function is a `G.ProdFun`; on the cut arm the charge `γ` is the charge of the cut
  pricing (`γ_cut`), any positive charge on `G_cut`.
* **Laws.** The law at `(γ, m)` from `s` is `G.shareLaw cut γ m s`: the derivation measure on `G` of
  the drawn rows `G.drawnChart cut γ m` (the pricing output of the priced skeleton at the from-zero
  solve). On the cut arm this is the cut law of the cut pricing.
* **Data model (DM).** `G.IsDataSample P τ (G.shareLaw cut γ mstar s)`: i.i.d. derivations from `s`
  under the law at `(γ, m_true)`, `m_true` a share vector. The corpus of the first `n` draws is
  `sampleCorpus`, unweighted.
* **Estimators.** The plug-in estimate `m̂^pl` is the program's default: `plugInAt`
  (`plugInEstimate` / `cutPlugInEstimate`). The pooled estimate `m̂^loc` is `pooledAt` (the
  library's `pooledEstimate`, or `cutPooledEstimate` on the cut arm, which pools the piece charge).
  The base shares `m⁰` are a share vector.
* **Pricing coordinates.** Every estimate and every move installs shares only: a count vector is
  read into shares through the share map at counts (`shareAtCounts` / `countSystemShares`, share =
  count × production charge, renormalised per rule) with the from-zero solve redone at the new
  shares; the pricing output is whatever that solve prints. No statement here edits, mixes, floors,
  tilts or smooths a probability row: a law is measured (read by the chart), never installed.
* **Safety.** "prices safely" is `PricesSafely`: the from-zero solve is a fixed point and the drawn
  rows are proper, strictly positive and subcritical on `G`; "prices by its mask" is `PricesByMask`
  (the re-priced grammar of the support mask). Spectral radii are read in `ℝ≥0∞`
  (`spectralRadius ℂ (M.map Complex.ofReal)`) or through `Matrix.realRadius` on explicit witnesses.
* **Extrema without instances.** A least charge `c`, a maximum `max_R x(R)` or a count maximum
  enters as "every lower (upper) bound": such a form is implied by, and at the exact extremum
  implies, the form with the extremum itself.
* **Witnesses** are concrete skeletons built here, named after the grammar.

## Scope

This file proves nothing new: every theorem is `exact` of a term over the library. The claim of each
theorem is its type; a `Reading:` paragraph explains how the type encodes the sentence and adds
nothing to it. Besides the theorems, the file defines the witness grammars it names and
abbreviations of library objects (`PricesSafely`, `PricesByMask`, `pooledAt`, `emStepAt`, …); the
facts about the witnesses are proved in the library, much of it under
`PricedGrammars/Witness/`. Consistency, asymptotic normality and efficiency are stated under the
data model (DM), independent draws from one pricing; identifiability is by derivations. An open
question is not stated; where a docstring names one beside a theorem, nothing is claimed for it.
-/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace PricedGrammars.Book.ChapterVI

open PricedGrammars Skeleton

/-! ### Definitions local to this file, built from library objects -/

section LocalDefinitions

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V}

/-- The singleton observation data (`ObservationData.ofCorpus`) of the unweighted corpus of the
first `n + 1` derivations of a sequence (`sampleCorpus`, never empty). -/
noncomputable def sampleData (τ : ℕ → G.Derivation s) (n : ℕ) : G.ObservationData s :=
  Skeleton.ObservationData.ofCorpus (sampleCorpus τ (n + 1)) n.succ_pos

/-- The pooled estimate `m̂^loc` on the priced skeleton: the library `pooledEstimate`, or
`cutPooledEstimate` (pooled piece charge) on the cut arm. -/
noncomputable def pooledAt (cut : Bool) (c : G.Corpus s) (γ m0 : G.ProdFun) : G.ProdFun :=
  cond cut (c.cutPooledEstimate γ m0) (c.pooledEstimate γ m0)

/-- The pooled subtree charge `Γ̂` (`Γ̂^cut` on the cut arm). -/
noncomputable def pooledChargeAt (cut : Bool) (c : G.Corpus s) (γ : G.ProdFun) : V → ℝ :=
  cond cut (c.piecePooledCharge γ) (c.pooledCharge γ)

/-- The pooled production charges of the productions `Γ̂(·)` (`Γ̂^cut(·)` on the cut arm). -/
noncomputable def pooledProdChargeAt (cut : Bool) (c : G.Corpus s) (γ : G.ProdFun) : G.ProdFun :=
  cond cut (c.piecePooledProdCharge γ) (c.pooledProdCharge γ)

/-- The plug-in estimate `Γ̂^pl`, the Neumann solve (the sum of the Neumann series) of the count
system of the corpus counts on the priced skeleton. JUNK VALUES: those of
`Skeleton.countSystemSolution` (`0` at a rule the corpus does not visit, and at a coordinate whose
series does not converge). -/
noncomputable def plugInChargeAt (cut : Bool) (c : G.Corpus s) (γ : G.ProdFun) : V → ℝ :=
  (G.cutIf cut).countSystemSolution γ c.count

/-- **Prices safely** on the priced skeleton at `(γ, m)`: the from-zero solve is a fixed
point
of the charged operator, and the drawn rows are proper, strictly positive and subcritical on `G`
(the content of I.13(a)–(c) as a predicate on built objects). -/
abbrev PricesSafely (G : Skeleton V) (cut : Bool) (γ m : G.ProdFun) : Prop :=
  Skeleton.PricesSafely G cut γ m

/-- **Prices by its mask** at `(γ, m)` for a closed share vector `m`: the support mask is a kept
set of the priced skeleton and the grammar masked to it is productive, the from-zero solve of the
mask is a fixed point, and the re-priced output (the chart's) is proper, strictly positive on the
support and subcritical on `G`. -/
abbrev PricesByMask (G : Skeleton V) (cut : Bool) (γ m : G.ProdFun) : Prop :=
  Skeleton.PricesByMask G cut γ m

/-- The plug-in (`pl = true`) or the pooled (`pl = false`) estimate on the priced skeleton, so that
a clause holding for "either estimator" is one statement. -/
noncomputable def estimatorAt (pl cut : Bool) (c : G.Corpus s) (γ m0 : G.ProdFun) : G.ProdFun :=
  cond pl (plugInAt cut c γ m0) (pooledAt cut c γ m0)

end LocalDefinitions

/-! ### Definitions local to this file: the count system, the chart reading and the EM step -/

section CountSystemAndEM

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The root mass read on the priced skeleton: `a` itself on the full arm; on the cut arm the cut
root mass `a(R) + Σ_q N(q)·c_q(R)` over the counted references crossing a component boundary
(standing clause (C2)). -/
noncomputable def rootMassAt (cut : Bool) (G : Skeleton V) (N : G.ProdFun) (a : V → ℝ) :
    V → ℝ :=
  cond cut (G.cutRootMass N a) a

/-- The maximisation step `𝔪_{Γ̄_{N_q}}[N_q]` of a law `q` on derivations, on the priced skeleton.
-/
noncomputable def mStepAt (cut : Bool) (G : Skeleton V) (γ m0 : G.ProdFun) {s : V}
    (q : Measure (G.Derivation s)) : G.ProdFun :=
  cond cut (G.cutMStep γ m0 q) (G.mStep γ m0 q)

/-- The local variant of the maximisation step (the share map at the expected pooled subtree
charge) on the priced skeleton. -/
noncomputable def localMStepAt (cut : Bool) (G : Skeleton V) (γ m0 : G.ProdFun) {s : V}
    (q : Measure (G.Derivation s)) : G.ProdFun :=
  cond cut (G.cutLocalMStep γ m0 q) (G.localMStep γ m0 q)

/-- The EM step in shares on the priced skeleton. -/
noncomputable def emStepAt (cut : Bool) (G : Skeleton V) (γ m0 : G.ProdFun) {s : V}
    (d : G.ObservationData s) (m : G.ProdFun) : G.ProdFun :=
  cond cut (G.cutEmStep γ m0 d m) (G.emStep γ m0 d m)

/-- The EM iterates in shares on the priced skeleton. -/
noncomputable def emIterateAt (cut : Bool) (G : Skeleton V) (γ m0 : G.ProdFun) {s : V}
    (d : G.ObservationData s) (m : G.ProdFun) (k : ℕ) : G.ProdFun :=
  cond cut (G.cutEmIterate γ m0 d m k) (G.emIterate γ m0 d m k)

open Classical in
/-- The condition number of `∇²Obj` on the gauge quotient at a zero residual, where
`∇²Obj = J_resᵀJ_res`: the ratio of the largest to the least squared gain of `J_res` there. JUNK
VALUE: `0` when the least gain is `0`, that is, at a `J_res` of deficient rank on the gauge
quotient, where the condition number is infinite, and when there is no nonzero gauge-fixed
direction. -/
noncomputable def hessianCond (G : Skeleton V) (cut : Bool) (γ η : G.ProdFun) : ℝ :=
  sSup ((G.cutIf cut).quotientGainSet ((G.cutIf cut).residualJacobian γ η)) /
    sInf ((G.cutIf cut).quotientGainSet ((G.cutIf cut).residualJacobian γ η))

end CountSystemAndEM

/-! ### Witness skeletons -/

/-- **Witness skeleton** `S → ε | ⟨S⟩⟨S⟩` on one rule: production `false` is terminal, production
`true` references `S` twice. The statements named `witness_treeSkeleton_…` are about it, or about
the library's copy `BranchingDivergence.treeSkeleton`. -/
def treeGrammar : Skeleton Unit where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if p then 2 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The witness truth `m_true = (0.56, 1.44)` on `treeGrammar` (terminal production first). -/
noncomputable def treeSkeletonTruthShares : treeGrammar.ProdFun :=
  fun _ p => cond (show Bool from p) (1.44 : ℝ) 0.56

/-! ### Counts, the count test, the two estimators -/

/-- **Witness skeleton** `S → ⟨S⟩ | ε` on one rule: production `true` references `S` once,
production `false` is terminal. The statements named `witness_rigidSelfLoop_…` are about it. -/
def rigidSelfLoop : Skeleton Unit where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if p then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The count vector of the cyclic block of `rigidSelfLoop`: one use of the self-reference, none of
the terminal production. -/
noncomputable def rigidSelfLoopCounts : rigidSelfLoop.ProdFun :=
  fun _ p => cond (show Bool from p) (1 : ℝ) 0

/-- **E-VI-1** (VI.1). Anchoring: the count system is
solvable. Let `N` conserve flow with root mass `a` and be anchored. Then `ρ(M_N) < 1`; the count
system at `γ` has exactly one solution on the rules with `N > 0`, namely the Neumann solve `Γ̄_N` of
the count matrix, and there `Γ̄_N > 0` and `Γ̄_N ≥ γ_min`.

Reading: every object is read on the priced skeleton (for `cut = false`, `G`); the count matrix has
the zero row at a rule with `N(R) = 0`, so its spectral radius is that of the block on the rules
with `N > 0` — "`ρ(M_N) < 1` on the rules with `N > 0`" is the radius of the whole matrix. "Exactly
one solution" is: the Neumann solve solves the system, and every solution agrees with it on the
rules with `N(R) > 0` (the system constrains only those). The least charge `γ_min` enters as every
lower bound of the charge. That `Γ̄_N` is the Neumann series of the count matrix is the definition
of `countSystemSolution`, not a clause. The instances are `anchoredFlow_instances`, the necessity of
anchoring `witness_rigidSelfLoop_anchoring_needed`. -/
theorem countSystem_of_anchored {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (N : G.ProdFun) (a : V → ℝ)
    (hflow : (G.cutIf cut).ConservesFlow N a)
    (hanch : (G.cutIf cut).IsAnchored N a) :
    spectralRadius ℂ (((G.cutIf cut).countMatrix N).map Complex.ofReal) < 1 ∧
    (G.cutIf cut).IsCountSystemSolution γ N
      ((G.cutIf cut).countSystemSolution γ N) ∧
    (∀ x : V → ℝ, (G.cutIf cut).IsCountSystemSolution γ N x →
      ∀ R, 0 < G.ruleMass N R → x R = (G.cutIf cut).countSystemSolution γ N R) ∧
    (∀ R, 0 < G.ruleMass N R → 0 < (G.cutIf cut).countSystemSolution γ N R) ∧
    (∀ cmin : ℝ, (∀ R (p : G.Production R), cmin ≤ γ R p) →
      ∀ R, 0 < G.ruleMass N R → cmin ≤ (G.cutIf cut).countSystemSolution γ N R) := by
  exact Skeleton.countSystem_of_anchored (G.cutIf cut) γ hadm.charge_pos N a
    hflow hanch

/-- **E-VI-1, the share map at the solution in every subfield** (VI.1, "For every subfield `𝕂` of
`ℝ` …"). Let `N` conserve flow and be anchored. For every subfield `𝕂` of `ℝ`, at a positive
charge, counts `N` and base shares `m⁰` with values in `𝕂`, the share map at the solution of the
count system, `𝔪_{Γ̄_N}[N]`, has values in `𝕂`.

Reading: every object is read on the priced skeleton (for `cut = false`, `G`; on the cut arm, clause
(C2)); "with values in `𝕂`" is read of the charge `γ` as well as of `N` and `m⁰` (`hγK`, `hm0K`,
`hNK`); the share map at the solution is `countSystemShares`, with `m⁰` kept at the rules with
`N(R) = 0`; at `N = cnt` it is the plug-in estimate `plugInAt`. The root mass `a` is any root mass
with which `N` conserves flow and is anchored. The charge is any positive charge
(`IsPositiveCharge`); the grammar need not be admissible. -/
theorem countSystemShares_mem {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (cut : Bool) (K : Subfield ℝ) (γ m0 N : G.ProdFun) (a : V → ℝ)
    (hγ : (G.cutIf cut).IsPositiveCharge γ) (hγK : ∀ R (p : G.Production R), γ R p ∈ K)
    (hm0K : ∀ R (p : G.Production R), m0 R p ∈ K) (hNK : ∀ R (p : G.Production R), N R p ∈ K)
    (hflow : (G.cutIf cut).ConservesFlow N a) (hanch : (G.cutIf cut).IsAnchored N a) :
    ∀ R (p : G.Production R), (G.cutIf cut).countSystemShares γ m0 N R p ∈ K := by
  exact Skeleton.countSystemShares_mem (G := G.cutIf cut) K hγ hγK hm0K hNK hflow hanch

/-- **E-VI-1, the share map at the solution is rational at rational data** (VI.1, "at `𝕂 = ℚ`,
rational values"). Let `N` conserve flow and be anchored. At a positive charge, counts `N` and base
shares `m⁰` with rational values, the share map at the solution of the count system,
`𝔪_{Γ̄_N}[N]`, has rational values.

Reading: as in `countSystemShares_mem`; "rational values" is `∃ q : ℚ, x = q` at every production
(`hγrat`, `hm0rat`, `hNrat`, and the conclusion). -/
theorem countSystemShares_rational {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (cut : Bool) (γ m0 N : G.ProdFun) (a : V → ℝ)
    (hγ : (G.cutIf cut).IsPositiveCharge γ) (hγrat : ∀ R (p : G.Production R), ∃ q : ℚ, γ R p = q)
    (hm0rat : ∀ R (p : G.Production R), ∃ q : ℚ, m0 R p = q)
    (hNrat : ∀ R (p : G.Production R), ∃ q : ℚ, N R p = q)
    (hflow : (G.cutIf cut).ConservesFlow N a) (hanch : (G.cutIf cut).IsAnchored N a) :
    ∀ R (p : G.Production R), ∃ q : ℚ, (G.cutIf cut).countSystemShares γ m0 N R p = q := by
  exact Skeleton.countSystemShares_rational (G := G.cutIf cut) hγ hγrat hm0rat hNrat hflow hanch

/-- **E-VI-1, instances** (VI.1). The counts of every weighted corpus of complete
derivations conserve flow with root mass `Σ_i ω_i` at `s` and are anchored; so do the expected
counts of every law on complete derivations from `s` with finite mean size, and the law at any
share vector is a probability law with finite mean size; sums of flow-conserving anchored count
vectors are flow-conserving and anchored. On the cut arm every one of these is read with the cut
root mass (clause (C2)).

Reading: the root mass of a corpus is `totalWeight` at `s` and `0` elsewhere (`Corpus.rootMass`),
that of a law on derivations from `s` is `𝟙_s`; `rootMassAt` reads either on the priced skeleton.
The statement says that the law at a share vector is a probability measure with finite mean size, so
the second instance applies to it; that its expected counts are `v_s(R)·P(p|R)` is II.2
(`hasSum_transpose_pow_expectedVisits` in Chapter II), not restated. "Every weighted corpus"
includes the empty one (zero counts, zero root mass). -/
theorem anchoredFlow_instances {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) :
    (∀ c : G.Corpus s,
      (G.cutIf cut).ConservesFlow c.count (rootMassAt cut G c.count c.rootMass) ∧
        (G.cutIf cut).IsAnchored c.count (rootMassAt cut G c.count c.rootMass)) ∧
    (∀ q : Measure (G.Derivation s), IsProbabilityMeasure q → G.HasFiniteMeanSize q →
      (G.cutIf cut).ConservesFlow (G.expectedCountsUnder q)
          (rootMassAt cut G (G.expectedCountsUnder q) (Pi.single s 1)) ∧
        (G.cutIf cut).IsAnchored (G.expectedCountsUnder q)
          (rootMassAt cut G (G.expectedCountsUnder q) (Pi.single s 1))) ∧
    (∀ m : G.ProdFun, G.IsShareVector m →
      IsProbabilityMeasure (G.shareLaw cut γ m s) ∧ G.HasFiniteMeanSize (G.shareLaw cut γ m s)) ∧
    (∀ (N N' : G.ProdFun) (a a' : V → ℝ),
      (G.cutIf cut).ConservesFlow N a → (G.cutIf cut).IsAnchored N a →
      (G.cutIf cut).ConservesFlow N' a' → (G.cutIf cut).IsAnchored N' a' →
      (G.cutIf cut).ConservesFlow (fun R p => N R p + N' R p) (a + a') ∧
        (G.cutIf cut).IsAnchored (fun R p => N R p + N' R p) (a + a')) := by
  exact Skeleton.anchoredFlow_instances G s γ hadm cut

/-- **E-VI-1, witness** (VI.1: "anchoring is needed"). On `S → ⟨S⟩ | ε` the count vector
carrying one use of the self-reference and none of the terminal production conserves flow with
root mass zero, is not anchored, and its count matrix has spectral radius one; the grammar is
admissible at some positive charge.

Reading: "a cyclic block receiving neither root mass nor flow from outside" is this block with
`a = 0`; `ρ` is `Matrix.realRadius` of the count matrix; admissibility is `IsAdmissibleGrammar` at
the start `()` and some charge `γ`. -/
theorem witness_rigidSelfLoop_anchoring_needed :
    rigidSelfLoop.ConservesFlow rigidSelfLoopCounts 0 ∧
    ¬ rigidSelfLoop.IsAnchored rigidSelfLoopCounts 0 ∧
    Matrix.realRadius (rigidSelfLoop.countMatrix rigidSelfLoopCounts) = 1 ∧
    ∃ γ, rigidSelfLoop.IsAdmissibleGrammar () γ := by
  exact AnchoringWitness.anchoring_needed

/-- **E-VI-2** (VI.2). The count test: for every
weighted corpus the data support — the productions with `cnt > 0` at visited rules, every
production at unvisited rules — is productive on the priced skeleton (so on `G` and on `G_cut`),
and so is every support containing it; hence every closed share vector whose support contains the
data support is gated and prices by its mask.

Reading: the data support is the library `Corpus.dataSupport`, a kept set (`dataSupportKept`); a
support containing it is a family `F` with `dataSupport R ⊆ F R` at every rule, a kept set by that
containment; "priced safely by its mask" is `PricesByMask` on the priced skeleton, and gatedness is
`IsGatedClosedShare` there. A closed share vector whose support does not contain the data support
needs productive support in its own right: `witness_treeSkeleton_tendsto_chargedLfp_atTop` is a face
whose support is not productive. -/
theorem countTest {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (c : G.Corpus s) :
    ((G.cutIf cut).maskSub c.dataSupportKept).Productive ∧
    (∀ F : ∀ R, Finset (G.Production R), ∀ hF : (∀ R, c.dataSupport R ⊆ F R),
      ((G.cutIf cut).maskSub ⟨F, c.isKeptSet_dataSupport.mono hF⟩).Productive) ∧
    (∀ m : G.ProdFun, G.IsClosedShare m → (∀ R, c.dataSupport R ⊆ G.supportMask m R) →
      (G.cutIf cut).IsGatedClosedShare m ∧ PricesByMask G cut γ m) := by
  exact (Skeleton.Corpus.countTest G s γ hadm cut c).imp_right (And.imp_right fun h m hm hsub =>
    (h m hm hsub).imp_right fun hp => ⟨_, hp⟩)

/-- **E-VI-2, witness** (VI.2). On `S → ε | ⟨S⟩⟨S⟩` the face with support `{⟨S⟩⟨S⟩}` is not
productive, and the from-zero solve diverges along every approach to it.

Reading: the face is the kept set `{true}` (the self-referencing production); "every approach" is
every sequence of share vectors whose terminal share tends to zero — on one rule of out-degree two
that is exactly convergence to the face. Full arm (a one-rule skeleton is its own cut). -/
theorem witness_treeSkeleton_tendsto_chargedLfp_atTop :
    ¬ (treeGrammar.maskSub ⟨fun _ => {true}, BranchingDivergence.isKeptSet_doubling⟩).Productive ∧
    ∀ m : ℕ → treeGrammar.ProdFun, (∀ k, treeGrammar.IsShareVector (m k)) →
      Tendsto (fun k => m k () false) atTop (𝓝 0) →
      Tendsto (fun k =>
          treeGrammar.chargedLfp treeGrammar.unitCharge (m k) ()) atTop atTop := by
  exact ⟨BranchingDivergence.not_productive_maskSub_doubling,
    BranchingDivergence.tendsto_chargedLfp_atTop_of_tendsto_terminal⟩

/-- **E-VI-3 (a)** (VI.3(a); either arm). Safety at every size: for every corpus (any positive
provenance weights, any size), at every charge, the pooled estimate is a closed share vector with
support exactly the data support; `Γ̂(·)` is read only where defined (every reference of an observed
production is visited); `Σ_q cnt(q) Γ̂(q) ≥ γ_min·cnt(R) > 0` at visited rules; the re-priced
grammar is admissible (after preconditioning), proper, strictly positive on the support and
subcritical; the estimate is interior (every share positive) once every production of every visited
rule is observed.

Reading: `γ_min` enters as every lower bound `cmin` of the charge. The re-priced grammar is
`PricesByMask` on the priced skeleton; "admissible" is `IsAdmissibleGrammar` of the preconditioned
masked skeleton `G_A`, `A` the data support as a kept set, at the restricted charge (every rule
reachable from the start, every rule productive, the charge positive). "No linear algebra, no
coverage or sample-size hypothesis" is the absence of hypotheses, not a clause. On the cut arm the
visited references are read on `G` (which implies the in-component reading of `Γ̂^cut(·)`). -/
theorem pooled_safety {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (c : G.Corpus s) :
    G.IsClosedShare (pooledAt cut c γ m0) ∧
    G.supportMask (pooledAt cut c γ m0) = c.dataSupport ∧
    (∀ R (p : G.Production R), 0 < c.count R p → ∀ S, G.mult R p S ≠ 0 → c.IsVisited S) ∧
    (∀ cmin : ℝ, (∀ R (p : G.Production R), cmin ≤ γ R p) → ∀ R, c.IsVisited R →
      cmin * c.ruleCount R ≤ ∑ q : G.Production R, c.count R q * pooledProdChargeAt cut c γ R q ∧
      0 < ∑ q : G.Production R, c.count R q * pooledProdChargeAt cut c γ R q) ∧
    ((G.maskSub c.dataSupportKept).precondition s).IsAdmissibleGrammar
      ((G.maskSub c.dataSupportKept).reachStart s)
      ((G.maskSub c.dataSupportKept).restrictProdFun s (G.maskCharge γ c.dataSupportKept)) ∧
    PricesByMask G cut γ (pooledAt cut c γ m0) ∧
    ((∀ R, c.IsVisited R → ∀ p : G.Production R, 0 < c.count R p) →
      ∀ R (p : G.Production R), 0 < pooledAt cut c γ m0 R p) := by
  exact match Skeleton.Corpus.pooled_safety G s γ hadm cut m0 hm0 c with
    | ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, ⟨_, h6⟩, h7⟩

/-- **E-VI-3 (b)** (VI.3(b); either arm). Strong consistency at every charge: under
(DM), almost surely `Γ̂(R) → Γ̄_{γ,m_true}(R)`, `Γ̂(·) → Γ̄_{γ,m_true}(·)` and `m̂^loc → m_true` at
every rule; the
re-priced from-zero solve and output converge to the solved charges and output of `(γ, m_true)`;
`m̂^loc` is
eventually interior.

Reading: (DM) with `m_true` a share vector; the corpus of the first `n` draws, unweighted. On the
cut arm the limits are the solved charges and output of the cut pricing `(γ_cut, m_true)` (clause
(C1)), and the
estimator pools the piece charge.

Widened: that `P` is a probability measure is not asked: the draws have a law, so it is one. -/
theorem pooled_strong_consistency {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar) (hm0 : G.IsShareVector m0)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : ℕ → Ω → G.Derivation s) (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    ∀ᵐ ω ∂P,
      (∀ R, Tendsto (fun n => pooledChargeAt cut (sampleCorpus (fun i => τ i ω) n) γ R) atTop
        (𝓝 ((G.cutIf cut).chargedLfp γ mstar R))) ∧
      (∀ R (p : G.Production R),
        Tendsto (fun n => pooledProdChargeAt cut (sampleCorpus (fun i => τ i ω) n) γ R p) atTop
          (𝓝 ((G.cutIf cut).prodChargeFun γ
            ((G.cutIf cut).chargedLfp γ mstar) R p))) ∧
      (∀ R (p : G.Production R),
        Tendsto (fun n => pooledAt cut (sampleCorpus (fun i => τ i ω) n) γ m0 R p) atTop
          (𝓝 (mstar R p))) ∧
      (∀ R, Tendsto (fun n => (G.cutIf cut).repricedChargedLfp γ
          (pooledAt (G := G) cut (sampleCorpus (fun i => τ i ω) n) γ m0) R) atTop
        (𝓝 ((G.cutIf cut).chargedLfp γ mstar R))) ∧
      (∀ R (p : G.Production R), Tendsto (fun n => (G.cutIf cut).repricedOutput γ
          (pooledAt (G := G) cut (sampleCorpus (fun i => τ i ω) n) γ m0) R p) atTop
        (𝓝 (G.drawnChart cut γ mstar R p))) ∧
      (∀ᶠ n in atTop, ∀ R (p : G.Production R),
        0 < pooledAt cut (sampleCorpus (fun i => τ i ω) n) γ m0 R p) := by
  exact Skeleton.pooled_strong_consistency G s γ hadm cut mstar m0 hmstar hm0 P τ hdata

/-- **E-VI-3 (c)** (VI.3(c), witness). Pooling matters: on `S → ε | ⟨S⟩⟨S⟩` at unit charge
with `m_true = (0.56, 1.44)` (output `(0.7, 0.3)`, `Γ̄_true = 2.5`), the per-tree average of the
subtree-charge ratios converges almost surely to a limit different from `Γ̄_true = 2.5`.

Reading: the statement gives the exact data of the witness (`Γ̄_true = 5/2`, output `(7/10, 3/10)`)
and says that the average of the per-tree ratios has an almost-sure limit `L ≠ 5/2`; the numerical
value of the limit, `≈ 1.39`, is not stated. The per-tree ratio of `τ` is the pooled subtree charge
of the one-tree corpus `![τ]`. Full arm only (a one-rule skeleton is its own cut).

Widened: that `P` is a probability measure is not asked: the draws have a law, so it is one. -/
theorem witness_treeSkeleton_perTree_ratio_average {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : ℕ → Ω → treeGrammar.Derivation ())
    (hdata : treeGrammar.IsDataSample P τ
      (treeGrammar.shareLaw false treeGrammar.unitCharge treeSkeletonTruthShares ())) :
    treeGrammar.chargedLfp treeGrammar.unitCharge treeSkeletonTruthShares () = 5 / 2 ∧
    treeGrammar.chart treeGrammar.unitCharge treeSkeletonTruthShares () false = 7 / 10 ∧
    treeGrammar.chart treeGrammar.unitCharge treeSkeletonTruthShares () true = 3 / 10 ∧
    ∃ L : ℝ, L ≠ 5 / 2 ∧ ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n,
          (Skeleton.Corpus.unweighted ![τ i ω]).pooledCharge treeGrammar.unitCharge ()) / n)
        atTop (𝓝 L) := by
  exact PooledWitness.perTree_ratio_average P τ hdata

/-- **E-VI-3 (d)** (VI.3(d); either arm). Weighted corpora with data-provenance
weights independent of the trees: `m̂^loc → m_true` in probability when `Σ_i ω_i²/(Σ_i ω_i)² → 0`,
and almost surely when `max_i ω_i/Σ_i ω_i = O(1/n)`. That (a) holds for all tree weights is
E-VI-3 (a), which quantifies over every weighted corpus.

Reading: weights independent of the trees are a deterministic positive sequence `ω` (hence fixed
before any score, not computed from any pricing); the corpus of the first `n` draws carries the
first `n` weights (`Corpus.ofSeq`). `O(1/n)` is `∃ C, ∀ n > 0, ∀ i < n, ω_i/Σ_{j<n} ω_j ≤ C/n`.
Convergence in probability is coordinatewise `TendstoInMeasure`.

Widened: the base `m⁰` need not be a share vector. -/
theorem pooled_weighted_consistency {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar)
    (wt : ℕ → ℝ) (hwt : ∀ i, 0 < wt i)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : ℕ → Ω → G.Derivation s) (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    (Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, wt i ^ 2) / (∑ i ∈ Finset.range n, wt i) ^ 2)
        atTop (𝓝 0) →
      ∀ R (p : G.Production R), TendstoInMeasure P
        (fun n ω => pooledAt cut (Skeleton.Corpus.ofSeq (fun i => τ i ω) wt hwt n) γ m0 R p)
        atTop (fun _ => mstar R p)) ∧
    ((∃ C : ℝ, ∀ n : ℕ, 0 < n → ∀ i < n, wt i / ∑ j ∈ Finset.range n, wt j ≤ C / n) →
      ∀ᵐ ω ∂P, ∀ R (p : G.Production R),
        Tendsto (fun n =>
            pooledAt cut (Skeleton.Corpus.ofSeq (fun i => τ i ω) wt hwt n) γ m0 R p)
          atTop (𝓝 (mstar R p))) := by
  exact Skeleton.pooled_weighted_consistency G s γ hadm cut mstar m0 hmstar wt hwt P τ
    hdata

/-- The **recency weight** `2^{−(n−i)/L}` of the `i`-th of `n` derivations at half-life `L`. -/
noncomputable abbrev recencyWeight (L : ℝ) (n i : ℕ) : ℝ := Skeleton.halfLifeWeight L n i

/-- The corpus of the first `n` draws with the recency weights `recencyWeight L n` (a weight
family that depends on the corpus size). -/
noncomputable def recencyCorpus {V : Type*} [Fintype V] {G : Skeleton V} {s : V}
    (L : ℝ) (τ : ℕ → G.Derivation s) (n : ℕ) : G.Corpus s where
  size := n
  tree i := τ i
  weight i := recencyWeight L n i
  weight_pos _ := Real.rpow_pos_of_pos two_pos _

/-- **E-VI-3 (d), witness** (VI.3(d)). Recency weights `ω_i = 2^{−(n−i)/L}` at a fixed
half-life `L > 0` have bounded effective sample size `(Σ ω)²/Σ ω²` and the pooled estimate built
with them is not consistent.

Reading: the clause names no skeleton for this witness; it is stated on the witness skeleton
`S → ε | ⟨S⟩⟨S⟩` at unit charge with `m_true = (0.56, 1.44)`. "Not consistent" is the negation of
convergence in probability at every production. -/
theorem witness_treeSkeleton_halfLife_not_consistent (L : ℝ) (hL : 0 < L) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (τ : ℕ → Ω → treeGrammar.Derivation ())
    (hdata : treeGrammar.IsDataSample P τ
      (treeGrammar.shareLaw false treeGrammar.unitCharge treeSkeletonTruthShares ())) :
    (∃ K : ℝ, ∀ n : ℕ,
      (∑ i ∈ Finset.range n, recencyWeight L n i) ^ 2 /
        ∑ i ∈ Finset.range n, recencyWeight L n i ^ 2 ≤ K) ∧
    ¬ ∀ (R : Unit) (p : treeGrammar.Production R), TendstoInMeasure P
        (fun n ω => pooledAt false (recencyCorpus L (τ · ω) n) treeGrammar.unitCharge
          treeGrammar.equalShares R p)
        atTop (fun _ => treeSkeletonTruthShares R p) := by
  exact PooledWitness.halfLife_not_consistent L hL P τ hdata

/-- **E-VI-3 (d), almost-sure clause on an acyclic reach** (VI.3(d); either arm).
Weighted corpora with data-provenance weights forming a fixed sequence independent of the trees:
on a grammar whose reach from `s` has no cyclic component, `m̂^loc → m_true` almost surely at every
production as soon as the effective sample size `(Σ_i ω_i)²/Σ_i ω_i²` grows faster than `ln n`.

Reading: the weights and the corpus as in `pooled_weighted_consistency` (a deterministic positive
sequence `ω`; the corpus of the first `n` draws carries the first `n` weights, `Corpus.ofSeq`); the
base `m⁰` is any production function (it need not be a share vector; every rule is eventually
visited almost surely). "The reach from `s` has no cyclic component" is
`Condensation.IsAcyclicBelow G s` (every component of the down-closure of `s` is acyclic), read on
`G` on both arms; "grows faster than `ln n`" is `(Σ_{i<n} ω_i)²/Σ_{i<n} ω_i²/ln(n + 2) → ∞`. The
almost-sure clause at `max_i ω_i/Σ_i ω_i = O(1/n)` on every grammar is
`pooled_weighted_consistency`; on every grammar the condition
`max_{i≤n} ω_i/Σ_{i≤n} ω_i = o(1/ln n)` is enough for the plug-in
(`plugIn_weighted_consistency_log`), and the one proved for the pooled estimate is `o(1/(ln n)²)`
(`pooled_ae_tendsto_of_maxShare_log_sq`): the pooled subtree charge can be as large as the square of
a tree's size. On a cyclic reach the effective-sample-size condition is not enough:
`witness_treeSkeleton_spikeBlock_not_consistent`. -/
theorem pooled_ae_tendsto_of_isAcyclicBelow {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar) (hacyc : Condensation.IsAcyclicBelow G s)
    (wt : ℕ → ℝ) (hwt : ∀ i, 0 < wt i)
    (hess : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, wt i) ^ 2 /
      (∑ i ∈ Finset.range n, wt i ^ 2) / Real.log (n + 2)) atTop atTop)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : ℕ → Ω → G.Derivation s) (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    ∀ᵐ ω ∂P, ∀ R (p : G.Production R),
      Tendsto (fun n =>
          pooledAt cut (Skeleton.Corpus.ofSeq (fun i => τ i ω) wt hwt n) γ m0 R p)
        atTop (𝓝 (mstar R p)) := by
  exact Skeleton.pooled_ae_tendsto_of_isAcyclicBelow G s γ hadm cut mstar m0 hmstar hacyc wt
    hwt hess P τ hdata

/-- **E-VI-3 (d), almost-sure clause on every grammar** (VI.3(d); either arm).
Weighted corpora with data-provenance weights forming a fixed sequence independent of the trees: on
every grammar, `m̂^loc → m_true` almost surely at every production as soon as
`max_{i≤n} ω_i/Σ_{i≤n} ω_i = o(1/(ln n)²)`, in particular when the effective sample size
`(Σ_i ω_i)²/Σ_i ω_i²` grows faster than `(ln n)⁴`.

Reading: the weights and the corpus as in `pooled_weighted_consistency` (a deterministic positive
sequence `ω`; the corpus of the first `n` draws carries the first `n` weights, `Corpus.ofSeq`); the
base `m⁰` is any production function (it need not be a share vector, as in
`pooled_ae_tendsto_of_isAcyclicBelow`). `o(1/(ln n)²)` is
`(max_{i≤n} ω_i/Σ_{i≤n} ω_i)·ln(n + 2)² → 0` over the first `n + 1` weights (the shift keeps the
maximum over a nonempty range and the logarithm positive, as in `plugIn_weighted_consistency_log`);
"grows faster than `(ln n)⁴`" is `(Σ_{i<n} ω_i)²/Σ_{i<n} ω_i²/ln(n + 2)⁴ → ∞`. The "in particular"
is stated as the second arm of one disjunction (it implies the first, the maximal share being at
most `(Σ ω²)^{1/2}/Σ ω`), so both conditions are hypotheses of the clause. The grammar may be
cyclic; that an effective sample size growing faster than `ln n` is then not enough is
`witness_treeSkeleton_spikeBlock_not_consistent`. For the plug-in `o(1/ln n)` is enough
(`plugIn_weighted_consistency_log`). -/
theorem pooled_ae_tendsto_of_maxShare_log_sq {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar) (wt : ℕ → ℝ) (hwt : ∀ i, 0 < wt i)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : ℕ → Ω → G.Derivation s) (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    (Tendsto (fun n : ℕ => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt /
          (∑ i ∈ Finset.range (n + 1), wt i) * Real.log (n + 2) ^ 2) atTop (𝓝 0) ∨
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, wt i) ^ 2 /
          (∑ i ∈ Finset.range n, wt i ^ 2) / Real.log (n + 2) ^ 4) atTop atTop) →
    ∀ᵐ ω ∂P, ∀ R (p : G.Production R),
      Tendsto (fun n =>
          pooledAt cut (Skeleton.Corpus.ofSeq (fun i => τ i ω) wt hwt n) γ m0 R p)
        atTop (𝓝 (mstar R p)) := by
  exact Skeleton.pooled_ae_tendsto_of_maxShare_log_sq G s γ hadm cut mstar m0 hmstar wt
    hwt P τ hdata

/-- The **block weights** of the VI.3(d) witness at a constant `C`, as a list through block `l`:
an initial weight `1`, then block `l + 1` (`L = C ln(l + 2)`, `T` the total weight before it) is one
spike `T/L` followed by `⌈L²⌉` equal weights adding `T`. -/
noncomputable def spikeBlockList (C : ℝ) : ℕ → List ℝ
  | 0 => [1]
  | l + 1 =>
      (spikeBlockList C l) ++
        ((spikeBlockList C l).sum / (C * Real.log (l + 2)) ::
          List.replicate ⌈(C * Real.log (l + 2)) ^ 2⌉₊
            ((spikeBlockList C l).sum / ⌈(C * Real.log (l + 2)) ^ 2⌉₊))

/-- The **block-weight sequence** of the VI.3(d) witness at a constant `C`: the `i`-th entry of the
block list (the lists are prefixes of one another, and the list through block `i` has more than `i`
entries). -/
noncomputable def spikeBlockWeight (C : ℝ) (i : ℕ) : ℝ :=
  (spikeBlockList C i).getD i 0

/-- **E-VI-3 (d), witness: on a cyclic grammar `ln n` is not enough** (VI.3(d), the block-weight
witness). On `S → ε | ⟨S⟩⟨S⟩` at the unit charge with `m_true = (0.56, 1.44)`, at every constant
`C > 0` the block weights (block `l`: one spike of weight `T_l/L_l`, `T_l` the total weight before
it, `L_l = C ln(l + 1)`, then `⌈L_l²⌉` equal weights adding `T_l`) are positive, have effective
sample size `(Σ_i ω_i)²/Σ_i ω_i²` of order `(ln n)²` — so it grows faster than `ln n` — yet the
pooled estimate built with them almost surely does not converge.

Reading: the block weights are `spikeBlockWeight C` (an initial weight `1` makes `T_1 > 0`; blocks
are numbered from `1`, so `L_l > 0`). "Of order `(ln n)²`" is read as the upper bound
`≤ K·ln(n + 2)²` together with growth faster than `ln n`. "Almost surely does not converge" is:
almost surely the estimate at the production `⟨S⟩⟨S⟩` has no limit, the true share included. In
probability it does converge to the true share (`pooled_weighted_consistency`), the effective sample
size tending to infinity. Base shares `m⁰` are the equal shares, as in
`witness_treeSkeleton_halfLife_not_consistent`. Full arm (a one-rule skeleton is its own cut). -/
theorem witness_treeSkeleton_spikeBlock_not_consistent {Ω : Type*} [MeasurableSpace Ω] (P : Measure
    Ω)
    [IsProbabilityMeasure P] (τ : ℕ → Ω → treeGrammar.Derivation ())
    (hdata : treeGrammar.IsDataSample P τ
      (treeGrammar.shareLaw false treeGrammar.unitCharge treeSkeletonTruthShares ())) :
    ∀ C : ℝ, 0 < C → ∃ hwt : ∀ i, 0 < spikeBlockWeight C i,
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, spikeBlockWeight C i) ^ 2 /
          (∑ i ∈ Finset.range n, spikeBlockWeight C i ^ 2) / Real.log (n + 2))
        atTop atTop ∧
      (∃ K : ℝ, ∀ n : ℕ, (∑ i ∈ Finset.range n, spikeBlockWeight C i) ^ 2 /
          (∑ i ∈ Finset.range n, spikeBlockWeight C i ^ 2) ≤
        K * Real.log (n + 2) ^ 2) ∧
      ∀ᵐ ω ∂P, ¬ ∃ L : ℝ, Tendsto (fun n => pooledAt false
          (Skeleton.Corpus.ofSeq (fun i => τ i ω) (spikeBlockWeight C) hwt n)
          treeGrammar.unitCharge treeGrammar.equalShares () true) atTop (𝓝 L) := by
  exact fun C hC => PooledWitness.spikeBlock_not_consistent C hC (spikeBlockList C)
    (spikeBlockList.eq_1 C) (spikeBlockList.eq_2 C) P τ hdata

/-- **E-VI-3 (d), the moments of one derivation** (VI.3(d); cut arm by clause (C2)). Under the law
at a share vector, the count of every production in a derivation has an exponential moment, and the
subtree charge `X` pooled at every rule has a finite moment `𝔼 e^{θ√X}` for some `θ > 0`.

Reading: the statistics are the library's `Skeleton.perTreeStats` (production counts, then subtree
charges, the piece charges on the cut arm); the moments are integrability under
`shareLaw cut γ m_true s`. The exponent depends on the coordinate. -/
theorem exists_integrable_exp_perTreeStats {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar : G.ProdFun)
    (hmstar : G.IsShareVector mstar) :
    (∀ a : Σ R : V, G.Production R, ∃ θ : ℝ, 0 < θ ∧
      Integrable (fun τ => Real.exp (θ * Skeleton.perTreeStats cut γ τ (Sum.inl a)))
        (G.shareLaw cut γ mstar s)) ∧
    ∀ S : V, ∃ θ : ℝ, 0 < θ ∧
      Integrable (fun τ => Real.exp (θ * √(Skeleton.perTreeStats cut γ τ (Sum.inr S))))
        (G.shareLaw cut γ mstar s) := by
  exact Skeleton.exists_integrable_exp_perTreeStats hadm cut hmstar

/-- **E-VI-3 (d), witness: the pooled subtree charge has no exponential moment** (VI.3(d); a witness
grammar). On `S → ⟨S⟩⟨S⟩ | ε` at the unit charge, under the law at every share vector,
`𝔼 e^{θX} = ∞` for every `θ > 0`, with `X` the subtree charge pooled over the nodes: the square root
in `exists_integrable_exp_perTreeStats` is needed.

Reading: the expectation is the integral in `[0, ∞]`. -/
theorem witness_treeSkeleton_lintegral_exp_subtreeCharge_eq_top (m : treeGrammar.ProdFun)
    (hm : treeGrammar.IsShareVector m) (θ : ℝ) (hθ : 0 < θ) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (θ *
        Skeleton.perTreeStats false treeGrammar.unitCharge t (Sum.inr ())))
      ∂treeGrammar.shareLaw false treeGrammar.unitCharge m () = ⊤ := by
  exact PooledWitness.lintegral_exp_mul_perTreeStats_eq_top hm hθ

/-- **E-VI-4 (a)** (VI.4(a); either arm). For every corpus, at every charge: the count system of
`cnt` has one solution `Γ̂^pl` on the visited rules (the Neumann solve is one); `m̂^pl` is a closed
share vector whose support is the data support of VI.2; its re-priced solved charges on the visited
rules are `Γ̂^pl`; its pricing output on each visited rule is `cnt(p)/cnt(R)`.

Reading: "one solution" is: the Neumann solve `plugInChargeAt` solves the count system, and every
solution agrees with it on the visited rules (the count system constrains only those). "The same
at every charge (I.21(b))" is carried by the output formula, which does not mention the charge. On
the cut arm the count system and the share map are those of `G_cut`, and the output on `G` is the
count ratios. -/
theorem isCountSystemSolution_plugInChargeAt {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (c : G.Corpus s) :
    (G.cutIf cut).IsCountSystemSolution γ c.count (plugInChargeAt cut c γ) ∧
    (∀ x : V → ℝ, (G.cutIf cut).IsCountSystemSolution γ c.count x →
      ∀ R, c.IsVisited R → x R = plugInChargeAt cut c γ R) ∧
    G.IsClosedShare (plugInAt cut c γ m0) ∧
    G.supportMask (plugInAt cut c γ m0) = c.dataSupport ∧
    (∀ R, c.IsVisited R →
      (G.cutIf cut).repricedChargedLfp γ (plugInAt (G := G) cut c γ m0) R =
        plugInChargeAt cut c γ R) ∧
    (∀ R, c.IsVisited R → ∀ p : G.Production R,
      (G.cutIf cut).repricedOutput γ (plugInAt (G := G) cut c γ m0) R p =
        c.count R p / c.ruleCount R) := by
  exact ⟨(G.cutIf cut).isCountSystemSolution_countSystemSolution (c.summable_countMatrix_pow
      cut), fun _ hxs R hR => (G.cutIf
      cut).eq_countSystemSolution_of_isCountSystemSolution (c.summable_countMatrix_pow
      cut) (c.cutIf_count_closed cut) c.count_nonneg hxs R hR,
      (c.plugIn_isClosedShare_supportMask cut hadm.charge_pos hm0).1,
      (c.plugIn_isClosedShare_supportMask cut hadm.charge_pos hm0).2, fun R hR =>
      c.repricedChargedLfp_plugIn G s γ hadm cut m0 hm0 R hR, fun R hR p =>
      c.repricedOutput_plugIn G s γ hadm cut m0 hm0 R hR p⟩

/-- **E-VI-4 (b)** (VI.4(b); either arm). `m̂^pl` is the maximum-likelihood share
vector of the complete-derivation likelihood, at every charge: no closed share vector with
productive support gives the corpus a larger weighted likelihood `Π_i P_m(τ_i)^{ω_i}`.

Reading: the likelihood of `τ` at shares `m` is the product of the drawn rows over its applications
(`Derivation.prob` of `G.drawnChart cut γ m`), raised to the provenance weight (real power); it is
read without logarithms, so a zero probability is never a junk `log 0`. The competitors are the
closed share vectors with productive support on the priced skeleton (where the drawn rows are the
mask's pricing, I.24); `m̂^pl` is one of them by E-VI-4 (a). "The" maximiser is read as "a"
maximiser (shares at rules the corpus does not visit do not enter the likelihood). -/
theorem plugIn_maximizes_likelihood {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (c : G.Corpus s) :
    ∀ m : G.ProdFun, (G.cutIf cut).IsGatedClosedShare m →
      ∏ i, (c.tree i).prob (G.drawnChart cut γ m) ^ c.weight i ≤
        ∏ i, (c.tree i).prob (G.drawnChart cut γ (plugInAt cut c γ m0)) ^ c.weight i := by
  exact Corpus.plugIn_maximizes_likelihood G s γ hadm cut m0 hm0 c

/-- **E-VI-4 (c)** (VI.4(c); either arm). Consistency through the chart: if
production functions `Q̂_n` converge to a strictly positive subcritical law `Q^env`, then
`χ_γ⁻¹(Q̂_n) → χ_γ⁻¹(Q^env)`.

Reading: `Q^env` is a proper, strictly positive, subcritical assignment on `G`; the `Q̂_n` are any
production functions (laws given from outside, such as estimates, among them); convergence is
entrywise. On the cut arm the chart's read-off is that of `G_cut` at `γ_cut`. The almost-sure clause
"in particular `m̂^pl → m_true` under (DM)" is `ae_tendsto_plugIn`.

Widened: the `Q̂_n` need not be proper, strictly positive or subcritical. -/
theorem cutIf_tendsto_chartInv {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (Qhat : ℕ → G.ProdFun)
    (Qstar : G.ProdFun)
    (hQstar : G.IsProperLaw Qstar ∧ G.IsPositiveLaw Qstar ∧ G.IsSubcriticalLaw Qstar)
    (hconv : ∀ R (p : G.Production R), Tendsto (fun n => Qhat n R p) atTop (𝓝 (Qstar R p))) :
    ∀ R (p : G.Production R),
      Tendsto (fun n => (G.cutIf cut).chartInv γ (Qhat n) R p) atTop
        (𝓝 ((G.cutIf cut).chartInv γ Qstar R p)) := by
  exact Skeleton.cutIf_tendsto_chartInv G s γ hadm cut Qhat Qstar hQstar hconv

/-- **E-VI-4 (c), almost-sure clause** (VI.4(c); either arm). Under (DM), at every
charge, `m̂^pl → m_true` almost surely at every production.

Reading: (DM) with `m_true` a share vector; the plug-in of the first `n` draws, unweighted, with
base shares `m⁰`.

Widened: that `P` is a probability measure is not asked: the draws have a law, so it is one. -/
theorem ae_tendsto_plugIn {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar) (hm0 : G.IsShareVector m0)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : ℕ → Ω → G.Derivation s) (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    ∀ᵐ ω ∂P, ∀ R (p : G.Production R),
      Tendsto (fun n => plugInAt cut (sampleCorpus (fun i => τ i ω) n) γ m0 R p) atTop
        (𝓝 (mstar R p)) := by
  exact Skeleton.ae_tendsto_plugIn G s γ hadm cut mstar m0 hmstar hm0 P τ hdata

/-- **E-VI-4′(e)** (VI.4′(e); cut arm by clause (C2)). Consistency at counts, one deterministic
statement: if count vectors `N_n`, divided by positive numbers `a_n`, converge at every production
to the expected uses `t^m_s(p) = v_s(R)·P_{γ,m}(p|R)` of the pricing output of a share vector `m`,
then for every base `m⁰`, on either arm, the shares `𝔪_{Γ̄_{N_n}}[N_n]` (`Γ̄_{N_n}` the Neumann
series of the count matrix of `N_n`) converge to `m` at every production. Flow conservation of `N_n`
is not assumed. A limit with zero productions is `tendsto_countSystemShares_isGatedClosedShare`.

Reading: `𝔪_{Γ̄_{N_n}}[N_n]` is `countSystemShares` of the priced skeleton (the share map at counts
at the Neumann solve `countSystemSolution`, `m⁰` at rules with `N_n(R) = 0`); on the cut arm both
are those of `G_cut` (C2). `t^m_s` is the uses `LawVisitation.uses` of the drawn rows
`G.drawnChart cut γ mstar` (on the cut arm the cut law of (C1)) from `s`, read as a real (it is
`drawnUses cut γ mstar s`, visits × row). The sequence runs along any filter `l` on any index
type (the case `n → ∞` is `atTop` on `ℕ`); `a_n > 0` is asked eventually along `l`; `m⁰` is any
production function (the base share vectors among them). The almost-sure and in-probability readings
are `ae_tendsto_and_tendstoInMeasure_countSystemShares`; the instances are (i) `ae_tendsto_plugIn`,
(ii) `plugIn_weighted_consistency`, (iii) `ae_tendsto_mapEstimate`, (iv)
`ae_tendsto_emStep_ofCorpus`.

Widened: the counts `N_n` need not be nonnegative. -/
theorem tendsto_countSystemShares_of_tendsto_uses {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar) {ι : Type*} (l : Filter ι) (N : ι → G.ProdFun)
    (a : ι → ℝ) (ha : ∀ᶠ i in l, 0 < a i)
    (hN : ∀ R (p : G.Production R), Tendsto (fun i => N i R p / a i) l
      (𝓝 (LawVisitation.uses (G.drawnChart cut γ mstar) s p).toReal)) :
    ∀ R (p : G.Production R),
      Tendsto (fun i => (G.cutIf cut).countSystemShares γ m0 (N i) R p) l
        (𝓝 (mstar R p)) := by
  exact Skeleton.tendsto_countSystemShares_of_tendsto_uses hadm cut hmstar m0 ha hN

/-- **E-VI-4′(e), limits with zero productions** (VI.4′(e); cut arm by clause (C2)). At a strictly
positive charge and for every base `m⁰`, on either arm: let `N` conserve flow with a root mass, be
anchored at it and have positive mass at every rule; single productions may have count zero. If
count vectors `N_n`, divided by eventually positive numbers `a_n`, converge to `N` at every
production, then the shares of `N_n` converge at every production to those of `N`.

Reading: the shares of a count vector are `countSystemShares` of the priced skeleton, as in
`tendsto_countSystemShares_of_tendsto_uses`. The `N_n` need be neither nonnegative nor
flow-conserving. Positive mass at every rule cannot be dropped:
`witness_refusalSkeleton_not_tendsto_countSystemShares`. -/
theorem tendsto_countSystemShares_of_isAnchored {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V}
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) (cut : Bool)
    (m0 : G.ProdFun) {N : G.ProdFun} {r : V → ℝ} (hflow : G.ConservesFlow N r)
    (hanch : G.IsAnchored N r) (hmass : ∀ R, 0 < G.ruleMass N R) {ι : Type*} {l : Filter ι}
    {K : ι → G.ProdFun} {a : ι → ℝ} (ha : ∀ᶠ i in l, 0 < a i)
    (hK : ∀ R (p : G.Production R), Tendsto (fun i => K i R p / a i) l (𝓝 (N R p)))
    (R : V) (p : G.Production R) :
    Tendsto (fun i => (G.cutIf cut).countSystemShares γ m0 (K i) R p) l
      (𝓝 ((G.cutIf cut).countSystemShares γ m0 N R p)) := by
  exact Skeleton.tendsto_countSystemShares_of_isAnchored hγ cut m0 hflow hanch hmass ha hK R p

/-- **E-VI-4′(e), the limit is a closed share vector that attains the limit counts** (VI.4′(e); cut
arm by clause (C2)). At an admissible grammar with base shares a share vector, let `N` conserve flow
with root mass one at `s`, be anchored there and have positive mass at every rule. If `N_n`, divided
by eventually positive numbers, converge to `N`, then the shares of `N_n` converge to a gated closed
share vector `m` whose drawn rows are `N(p)/N(R)`, whose law from `s` has the expected uses `N`, and
which is positive at a production exactly when `N` is.

Reading: as in `tendsto_countSystemShares_of_isAnchored`; `N(R)` is `ruleMass N R`. -/
theorem tendsto_countSystemShares_isGatedClosedShare {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V}
    {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) {N : G.ProdFun}
    (hflow : G.ConservesFlow N (Pi.single s 1)) (hanch : G.IsAnchored N (Pi.single s 1))
    (hmass : ∀ R, 0 < G.ruleMass N R) {ι : Type*} {l : Filter ι} {K : ι → G.ProdFun} {a : ι → ℝ}
    (ha : ∀ᶠ i in l, 0 < a i)
    (hK : ∀ R (p : G.Production R), Tendsto (fun i => K i R p / a i) l (𝓝 (N R p))) :
    ∃ m : G.ProdFun, (G.cutIf cut).IsGatedClosedShare m ∧
      (∀ R (p : G.Production R),
        Tendsto (fun i => (G.cutIf cut).countSystemShares γ m0 (K i) R p) l (𝓝 (m R p))) ∧
      (∀ R (p : G.Production R), G.drawnChart cut γ m R p = N R p / G.ruleMass N R) ∧
      (∀ R (p : G.Production R),
        ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ENNReal) ∂G.shareLaw cut γ m s = ENNReal.ofReal (N R p)) ∧
      ∀ R (p : G.Production R), 0 < m R p ↔ 0 < N R p := by
  exact Skeleton.tendsto_countSystemShares_isGatedClosedShare hadm cut hm0 hflow hanch hmass ha hK

/-- **E-VI-4′(e), the shares are smooth in the counts, zeros included** (VI.4′(e)). At counts of
positive mass at every rule whose count matrix has spectral radius below one, and whose counted
production charge at the count system's solution vanishes at no rule, the count-system shares are
`C^k` in the counts for every `k`.

Reading: the counts are read as one real vector over all productions and may have zero or negative
entries; `k` runs over `WithTop ℕ∞`. -/
theorem contDiffAt_countSystemShares_of_ruleMass_pos {V : Type*} [Fintype V] [DecidableEq V]
    {H : Skeleton V} (γ m0 : H.ProdFun) {k : WithTop ℕ∞}
    {N0 : (Σ R : V, H.Production R) → ℝ} (hmass : ∀ R, 0 < H.ruleMass (fun R p => N0 ⟨R, p⟩) R)
    (hsub : spectralRadius ℂ ((H.countMatrix (fun R p => N0 ⟨R, p⟩)).map Complex.ofReal) < 1)
    (hden : ∀ R, ∑ q, N0 ⟨R, q⟩ *
      H.prodChargeFun γ (H.countSystemSolution γ (fun R p => N0 ⟨R, p⟩)) R q ≠ 0) :
    ContDiffAt ℝ k (fun N : (Σ R : V, H.Production R) → ℝ =>
      H.countSystemShares γ m0 (fun R p => N ⟨R, p⟩)) N0 := by
  exact Skeleton.contDiffAt_countSystemShares_of_ruleMass_pos γ m0 hmass hsub hden

open CountConditionsTrap in
/-- **E-VI-4′(e), witness: no limit at a rule that loses its mass** (VI.4′(e)). On `S → ⟨A⟩ | a`,
`A → b⟨A⟩ | c`, at every strictly positive charge, on either arm and for every base, there are count
vectors of positive mass at every rule, conserving flow with root mass one at `S`, that converge at
every production to a count vector conserving flow with root mass one at `S` and with no mass at
`A`, while the share of `A → b⟨A⟩` has no limit.

Reading: `CountConditionsTrap.refusalSkeleton`; the rule `0` is `S`, `1` is `A`; the production
`true` is the reference. -/
theorem witness_refusalSkeleton_not_tendsto_countSystemShares {γ : refusalSkeleton.ProdFun}
    (hγ : refusalSkeleton.IsPositiveCharge γ) (cut : Bool) (m0 : refusalSkeleton.ProdFun) :
    ∃ (K : ℕ → refusalSkeleton.ProdFun) (N : refusalSkeleton.ProdFun),
      (∀ i, refusalSkeleton.ConservesFlow (K i) (Pi.single 0 1)) ∧
      (∀ i R, 0 < refusalSkeleton.ruleMass (K i) R) ∧
      (∀ R (p : refusalSkeleton.Production R), Tendsto (fun i => K i R p) atTop (𝓝 (N R p))) ∧
      refusalSkeleton.ConservesFlow N (Pi.single 0 1) ∧ refusalSkeleton.ruleMass N 1 = 0 ∧
      ¬ ∃ L, Tendsto (fun i => (refusalSkeleton.cutIf cut).countSystemShares γ m0 (K i) 1 true)
        atTop (𝓝 L) := by
  exact CountShareLimitWitness.not_tendsto_countSystemShares hγ cut m0

/-- **E-VI-4′(e), the count system is solvable for all large counts** (VI.4′(e); cut arm by clause
(C2)). Under the hypotheses of `tendsto_countSystemShares_of_tendsto_uses`, that is, at count
vectors `N_i` with `N_i/a_i` tending to the expected uses `t^m_s` of a share vector `m` at every
production, the count matrix of `N_i` eventually has spectral radius below one, so its Neumann
series, which defines the solution `Γ̄_{N_i}`, converges.

Reading: the count matrix is `countMatrix` of the priced skeleton, and the spectral radius is
Mathlib's, valued in `[0, ∞]`; "eventually" is along the filter `l` of the convergence. -/
theorem eventually_spectralRadius_countMatrix_lt_one_of_tendsto_uses {V : Type*} [Fintype V]
    [DecidableEq V] (G : Skeleton V) (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) (mstar : G.ProdFun) (hmstar : G.IsShareVector mstar) {ι : Type*} (l : Filter ι)
    (N : ι → G.ProdFun) (a : ι → ℝ) (ha : ∀ᶠ i in l, 0 < a i)
    (hN : ∀ R (p : G.Production R), Tendsto (fun i => N i R p / a i) l
      (𝓝 (LawVisitation.uses (G.drawnChart cut γ mstar) s p).toReal)) :
    ∀ᶠ i in l, spectralRadius ℂ (((G.cutIf cut).countMatrix (N i)).map Complex.ofReal) < 1 := by
  exact Skeleton.eventually_spectralRadius_countMatrix_lt_one_of_tendsto_uses hadm cut hmstar ha hN

/-- **E-VI-4′(e), the two probabilistic readings** (VI.4′(e); cut arm by clause (C2)).
The clause is deterministic: for random count vectors `N_n`, almost-sure convergence of
`N_n/a_n` to the expected uses `t^m_s` at every production gives almost-sure convergence of the
shares `𝔪_{Γ̄_{N_n}}[N_n]` to `m` at every production; and, with `a_n` not depending on the draws,
convergence in probability at every production gives convergence in probability at every
production.

Reading: as in `tendsto_countSystemShares_of_tendsto_uses` (`countSystemShares` of the priced
skeleton, `t^m_s` the real part of `LawVisitation.uses` at `G.drawnChart cut γ mstar`, any `m⁰`). In
the almost-sure clause `a_n` may depend on the draws (only the in-probability clause excludes this)
and is positive eventually, almost surely; in the in-probability clause `a_n` is a deterministic
sequence, eventually positive. Convergence in probability is coordinatewise `TendstoInMeasure`, as
in E-VI-3 (d), here for any measure `P`.

Widened: the counts `N_n` need not be nonnegative, and in the in-probability clause `P` need not be
a probability measure. -/
theorem ae_tendsto_and_tendstoInMeasure_countSystemShares {V : Type*} [Fintype V] [DecidableEq V] (G
    : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℕ → Ω → G.ProdFun) :
    (∀ a : ℕ → Ω → ℝ, (∀ᵐ ω ∂P, ∀ᶠ n in atTop, 0 < a n ω) →
      (∀ᵐ ω ∂P, ∀ R (p : G.Production R), Tendsto (fun n => N n ω R p / a n ω) atTop
        (𝓝 (LawVisitation.uses (G.drawnChart cut γ mstar) s p).toReal)) →
      ∀ᵐ ω ∂P, ∀ R (p : G.Production R),
        Tendsto (fun n => (G.cutIf cut).countSystemShares γ m0 (N n ω) R p) atTop
          (𝓝 (mstar R p))) ∧
    (∀ a : ℕ → ℝ, (∀ᶠ n in atTop, 0 < a n) →
      (∀ R (p : G.Production R), TendstoInMeasure P (fun n ω => N n ω R p / a n) atTop
        (fun _ => (LawVisitation.uses (G.drawnChart cut γ mstar) s p).toReal)) →
      ∀ R (p : G.Production R), TendstoInMeasure P
        (fun n ω => (G.cutIf cut).countSystemShares γ m0 (N n ω) R p) atTop
        (fun _ => mstar R p)) := by
  exact ⟨fun _ ha hN => ae_tendsto_countSystemShares hadm cut hmstar m0 ha hN,
    fun _ ha hN => tendstoInMeasure_countSystemShares hadm cut hmstar m0 ha hN⟩

/-- **E-VI-4′(e) (ii), the plug-in on a weighted corpus** (VI.4′(e); either arm). Under
(DM), with data-provenance weights forming a fixed sequence independent of the
trees (not re-assigned as `n` grows): `m̂^pl → m_true` in probability when
`Σ_i ω_i²/(Σ_i ω_i)² → 0`, and almost surely when `max_i ω_i/Σ_i ω_i = O(1/n)` (E-VI-3 (d)'s
conditions, with its modes), at every production; the weaker `o(1/ln n)` condition is
`plugIn_weighted_consistency_log`.

Reading: as in E-VI-3 (d), with the pooled estimate `pooledAt` replaced by the plug-in
`plugInAt`: the weights are a deterministic positive sequence `ω`; the corpus of the first `n`
draws carries the first `n` weights (`Corpus.ofSeq`, so `a_n = Σ_{i<n} ω_i` is its total weight);
`O(1/n)` is `∃ C, ∀ n > 0, ∀ i < n, ω_i/Σ_{j<n} ω_j ≤ C/n`; convergence in probability is
coordinatewise `TendstoInMeasure`.

Widened: the base `m⁰` need not be a share vector. -/
theorem plugIn_weighted_consistency {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar)
    (wt : ℕ → ℝ) (hwt : ∀ i, 0 < wt i)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : ℕ → Ω → G.Derivation s) (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    (Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, wt i ^ 2) / (∑ i ∈ Finset.range n, wt i) ^ 2)
        atTop (𝓝 0) →
      ∀ R (p : G.Production R), TendstoInMeasure P
        (fun n ω => plugInAt cut (Skeleton.Corpus.ofSeq (fun i => τ i ω) wt hwt n) γ m0 R p)
        atTop (fun _ => mstar R p)) ∧
    ((∃ C : ℝ, ∀ n : ℕ, 0 < n → ∀ i < n, wt i / ∑ j ∈ Finset.range n, wt j ≤ C / n) →
      ∀ᵐ ω ∂P, ∀ R (p : G.Production R),
        Tendsto (fun n =>
            plugInAt cut (Skeleton.Corpus.ofSeq (fun i => τ i ω) wt hwt n) γ m0 R p)
          atTop (𝓝 (mstar R p))) := by
  exact Skeleton.plugIn_weighted_consistency G s γ hadm cut mstar m0 hmstar wt hwt P τ hdata

/-- **E-VI-4′(e) (ii), the plug-in on a weighted corpus, the almost-sure clauses at a maximal
weight share `o(1/ln n)` and on an acyclic reach** (VI.4′(e); either arm).
Under (DM), with data-provenance weights forming a fixed sequence independent of the trees (not
re-assigned as `n` grows): `m̂^pl → m_true` almost surely at every production when
`max_{i≤n} ω_i/Σ_{i≤n} ω_i = o(1/ln n)`, and, on a grammar whose reach from `s` has no cyclic
component, as soon as the effective sample size `(Σ_i ω_i)²/Σ_i ω_i²` grows faster than `ln n`.

Reading: as in `plugIn_weighted_consistency` (the plug-in `plugInAt` of the corpus `Corpus.ofSeq` of
the first `n` draws with the first `n` weights, so `a_n = Σ_{i<n} ω_i`); the base `m⁰` is any
production function, as in `tendsto_countSystemShares_of_tendsto_uses` (a widening); `o(1/ln n)` is
`(max_{i≤n} ω_i/Σ_{i≤n} ω_i)·ln(n + 2) → 0` over the first `n + 1` weights (the shift keeps the
maximum over a nonempty range and the logarithm positive); the acyclic reach and the growth of the
effective sample size as in `pooled_ae_tendsto_of_isAcyclicBelow`, the two hypotheses one
disjunction. The first condition is weaker than the `o(1/(ln n)²)` proved for the pooled estimate
(`pooled_ae_tendsto_of_maxShare_log_sq`), strictly so by `maxShare_log_of_log_sq_not_conversely`,
because the counts have exponential moments; the second is the same as there. The in-probability
clause and the `O(1/n)` case are `plugIn_weighted_consistency`. -/
theorem plugIn_weighted_consistency_log {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar) (wt : ℕ → ℝ) (hwt : ∀ i, 0 < wt i)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : ℕ → Ω → G.Derivation s) (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    (Tendsto (fun n : ℕ => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt /
          (∑ i ∈ Finset.range (n + 1), wt i) * Real.log (n + 2)) atTop (𝓝 0) ∨
      (Condensation.IsAcyclicBelow G s ∧
        Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, wt i) ^ 2 /
          (∑ i ∈ Finset.range n, wt i ^ 2) / Real.log (n + 2)) atTop atTop)) →
    ∀ᵐ ω ∂P, ∀ R (p : G.Production R),
      Tendsto (fun n =>
          plugInAt cut (Skeleton.Corpus.ofSeq (fun i => τ i ω) wt hwt n) γ m0 R p)
        atTop (𝓝 (mstar R p)) := by
  exact Skeleton.plugIn_weighted_consistency_log G s γ hadm cut mstar m0 hmstar wt hwt P τ
    hdata

/-- **E-VI-4′(e) (ii), witness: recency weights** (VI.4′(e)). On `S → ε | ⟨S⟩⟨S⟩` at the unit
charge, with draws from the pricing at `m_true = (0.56, 1.44)`, the recency weights
`ω_i = 2^{−(n−i)/L}` at a fixed half-life `L > 0` have a bounded effective sample size, and the
plug-in estimate built with them is not consistent, whatever the base `m⁰`.

Reading: as in `witness_treeSkeleton_halfLife_not_consistent`, the same statement for the pooled
estimate; the weights depend on the corpus size, so they are no weight sequence of
`plugIn_weighted_consistency`. "Not consistent" is the negation of convergence in probability at
every production. Full arm. -/
theorem witness_treeSkeleton_plugIn_halfLife_not_consistent (L : ℝ) (hL : 0 < L)
    (m0 : treeGrammar.ProdFun) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (τ : ℕ → Ω → treeGrammar.Derivation ())
    (hdata : treeGrammar.IsDataSample P τ
      (treeGrammar.shareLaw false treeGrammar.unitCharge treeSkeletonTruthShares ())) :
    (∃ K : ℝ, ∀ n : ℕ,
      (∑ i ∈ Finset.range n, recencyWeight L n i) ^ 2 /
        ∑ i ∈ Finset.range n, recencyWeight L n i ^ 2 ≤ K) ∧
    ¬ ∀ (R : Unit) (p : treeGrammar.Production R), TendstoInMeasure P
        (fun n ω => plugInAt false (recencyCorpus L (τ · ω) n) treeGrammar.unitCharge m0 R p)
        atTop (fun _ => treeSkeletonTruthShares R p) := by
  exact PooledWitness.plugIn_halfLife_not_consistent L hL m0 P τ hdata

/-- **E-VI-4′(e) (ii), the two almost-sure conditions compared** (VI.4′(e)). For positive weights,
`max_{i≤n} ω_i/Σ_{i≤n} ω_i = o(1/(ln n)²)`, the condition of the pooled estimate in
`pooled_ae_tendsto_of_maxShare_log_sq`, gives `o(1/ln n)`, the condition of the plug-in in
`plugIn_weighted_consistency_log`; and some positive weights satisfy the second and not the first.
So the plug-in asks strictly less of the weights. In probability the two estimates ask the same:
`plugIn_weighted_consistency` and `pooled_weighted_consistency` have one hypothesis,
`Σ_i ω_i²/(Σ_i ω_i)² → 0`.

Reading: the rates over the first `n + 1` weights with `ln(n + 2)`, as in both statements. The
weights of the second clause are `1`, with `i/(ln(i + 2))^{3/2}` added at the powers of two. -/
theorem maxShare_log_of_log_sq_not_conversely :
    (∀ wt : ℕ → ℝ, (∀ i, 0 < wt i) →
      Tendsto (fun n : ℕ => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt /
        (∑ i ∈ Finset.range (n + 1), wt i) * Real.log (n + 2) ^ 2) atTop (𝓝 0) →
      Tendsto (fun n : ℕ => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt /
        (∑ i ∈ Finset.range (n + 1), wt i) * Real.log (n + 2)) atTop (𝓝 0)) ∧
    ∃ wt : ℕ → ℝ, (∀ i, 0 < wt i) ∧
      Tendsto (fun n : ℕ => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt /
        (∑ i ∈ Finset.range (n + 1), wt i) * Real.log (n + 2)) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n : ℕ => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt /
        (∑ i ∈ Finset.range (n + 1), wt i) * Real.log (n + 2) ^ 2) atTop (𝓝 0) := by
  exact ⟨fun _ hwt h => WeightedSLLN.tendsto_maxShare_mul_log_of_log_sq hwt h,
    WeightedSLLN.exists_maxShare_log_not_log_sq⟩

/-- **E-VI-5** (VI.5). Identifiability: from complete derivations, shares at `γ` are
identified exactly on the rules visited with positive probability from `s`: two closed share
vectors with productive support give the same derivation law iff they agree on every rule the
first visits with positive probability (a rule not visited does not affect the law and is not
identified); under a strictly positive truth every rule is visited with positive probability.

Reading: "shares" range over the closed share vectors with productive support on the priced skeleton
(the truths at which a rule can go unvisited on a preconditioned skeleton); a rule is visited with
positive probability when the law gives positive mass to the derivations with a node labelled by it.
At a rule that is not visited the estimators take the value of `m⁰` (E-VI-3, E-VI-4).
Identifiability is from complete derivations; from strings it can fail
(`witness_divGraph_strings_not_identifiable`). -/
theorem shareLaw_identifiability {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) :
    (∀ m m' : G.ProdFun, (G.cutIf cut).IsGatedClosedShare m →
      (G.cutIf cut).IsGatedClosedShare m' →
      (G.shareLaw cut γ m s = G.shareLaw cut γ m' s ↔
        ∀ R, 0 < G.shareLaw cut γ m s {τ | 0 < τ.visitCount R} →
          ∀ p : G.Production R, m R p = m' R p)) ∧
    (∀ m : G.ProdFun, G.IsShareVector m → ∀ R,
      0 < G.shareLaw cut γ m s {τ | 0 < τ.visitCount R}) := by
  exact Skeleton.shareLaw_identifiability G s γ hadm cut

/-! ### Normality and efficiency -/

section Normality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The index of the per-tree statistics `X_τ = ((cnt_τ(p))_p, (Γ^Σ_τ(S))_S)`: productions, then
rules. -/
abbrev TotalIdx (G : Skeleton V) : Type _ := JointEstimator.Idx G

/-- **The per-tree statistics** `X_τ`: the production counts of the one-tree corpus `![τ]` and its
accumulated subtree charge `Γ^Σ_τ(S)` (the piece charge on the cut arm). -/
noncomputable abbrev treeTotals {G : Skeleton V} {s : V} (cut : Bool) (γ : G.ProdFun)
    (τ : G.Derivation s) : TotalIdx G → ℝ := Skeleton.perTreeStats cut γ τ

/-- **The map `𝔣_loc`** with `m̂^loc = 𝔣_loc(mean of X_τ)`: the share map at counts of the priced
skeleton at the pooled ratio `z_T(S)/z_cnt(S)`. -/
noncomputable abbrev pooledMap {G : Skeleton V} (cut : Bool) (γ m0 : G.ProdFun)
    (z : TotalIdx G → ℝ) : G.ProdFun := Skeleton.pooledShareMap cut γ m0 z

/-- **The map `𝔣_pl`** with `m̂^pl = 𝔣_pl(mean of cnt_τ)`: the shares of a count vector on the
priced skeleton. -/
noncomputable abbrev plugInMap {G : Skeleton V} (cut : Bool) (γ m0 : G.ProdFun)
    (z : (Σ R : V, G.Production R) → ℝ) : G.ProdFun := Skeleton.countShareMap cut γ m0 z

open Classical in
/-- **`Σ_loc = D𝔣_loc Cov(X) D𝔣_locᵀ`** under the law at `(γ, m_true)` from `s`: `D𝔣_loc` the
derivative
of `pooledMap` at the mean of `X_τ` (Mathlib `fderiv`, entrywise on coordinate directions) and
`Cov(X)` the covariance matrix of the per-tree statistics. JUNK VALUES: `fderiv` is `0` where the
map is not differentiable, and a mean or a covariance is `0` where its integrand is not integrable.
At an admissible grammar and a share vector it is the matrix of the normal limit law in
`tendstoInDistribution_pooled_and_plugIn`. -/
noncomputable def sigmaPooled (G : Skeleton V) (s : V) (cut : Bool) (γ mstar m0 : G.ProdFun) :
    Matrix (Σ R : V, G.Production R) (Σ R : V, G.Production R) ℝ :=
  let μ := G.shareLaw cut γ mstar s
  let z : TotalIdx G → ℝ := fun j => ∫ τ, treeTotals cut γ τ j ∂μ
  let D : Matrix (Σ R : V, G.Production R) (TotalIdx G) ℝ :=
    Matrix.of fun a j => fderiv ℝ (pooledMap cut γ m0) z (Pi.single j 1) a.1 a.2
  let C : Matrix (TotalIdx G) (TotalIdx G) ℝ :=
    Matrix.of fun i j =>
      covariance (fun τ => treeTotals cut γ τ i) (fun τ => treeTotals cut γ τ j) μ
  D * C * Dᵀ

open Classical in
/-- **`Σ_pl = D𝔣_pl Cov(cnt) D𝔣_plᵀ`** under the law at `(γ, m_true)` from `s`: `D𝔣_pl` the
derivative of `plugInMap` at the mean of the counts of one derivation, `Cov(cnt)` their covariance
matrix. JUNK VALUES: as for `sigmaPooled`; at an admissible grammar and a share vector it is the
matrix of the normal limit law in `tendstoInDistribution_pooled_and_plugIn`. -/
noncomputable def sigmaPlugIn (G : Skeleton V) (s : V) (cut : Bool) (γ mstar m0 : G.ProdFun) :
    Matrix (Σ R : V, G.Production R) (Σ R : V, G.Production R) ℝ :=
  let μ := G.shareLaw cut γ mstar s
  let cnt : G.Derivation s → (Σ R : V, G.Production R) → ℝ :=
    fun τ a => (Skeleton.Corpus.unweighted ![τ]).count a.1 a.2
  let z : (Σ R : V, G.Production R) → ℝ := fun j => ∫ τ, cnt τ j ∂μ
  let D : Matrix (Σ R : V, G.Production R) (Σ R : V, G.Production R) ℝ :=
    Matrix.of fun a j => fderiv ℝ (plugInMap cut γ m0) z (Pi.single j 1) a.1 a.2
  let C : Matrix (Σ R : V, G.Production R) (Σ R : V, G.Production R) ℝ :=
    Matrix.of fun i j => covariance (fun τ => cnt τ i) (fun τ => cnt τ j) μ
  D * C * Dᵀ

/-- **The influence function of `Γ̂`** under the law at `(γ, m_true)`:
`φ(τ)(S) = (Γ^Σ_τ(S) − Γ̄_true(S)·cnt_τ(S)) / 𝔼[cnt_τ(S)]`, the linearisation of the ratio of means.
JUNK VALUE: `0` at a rule whose expected count `𝔼[cnt_τ(S)]` is `0`, or infinite (the integral then
reads `0`). -/
noncomputable def pooledChargeInfluence (G : Skeleton V) (s : V) (cut : Bool)
    (γ mstar : G.ProdFun) (τ : G.Derivation s) : V → ℝ :=
  fun S =>
    (treeTotals cut γ τ (Sum.inr S) -
        (G.cutIf cut).chargedLfp γ mstar S *
          (Skeleton.Corpus.unweighted ![τ]).ruleCount S) /
      ∫ t, (Skeleton.Corpus.unweighted ![t]).ruleCount S ∂G.shareLaw cut γ mstar s

end Normality

open Classical in
/-- **E-VI-6** (VI.6; cut arm by clause (C)). Asymptotic normality: under (DM), at every
charge, on all rules, `√n(m̂^loc − m_true) ⇒ 𝒩(0, Σ_loc)`, `√n(m̂^pl − m_true) ⇒ 𝒩(0, Σ_pl)` and
`√n(Γ̂ − Γ̄_true) ⇒ 𝒩(0, Σ_{Γ̂})`, with `Σ_loc = D𝔣_loc Cov(X) D𝔣_locᵀ` and
`Σ_pl = D𝔣_pl Cov(cnt) D𝔣_plᵀ`
for the smooth maps `𝔣_loc`, `𝔣_pl` of the per-tree means; `Σ_loc` and `Σ_pl` have per-rule rank
`≤ n_R − 1`.

Reading: vectors over all productions are read in `EuclideanSpace ℝ (Σ R, G.Production R)`;
convergence in distribution is Mathlib's `TendstoInDistribution`, the limit
`multivariateGaussian 0 Σ`. The covariances are the explicit `sigmaPooled` / `sigmaPlugIn` (the
clause's formulas); `Σ_{Γ̂}` is existential (the clause gives no formula). "Each has per-rule rank
`≤ n_R − 1`" is read on the two share covariances (the block of the productions of each rule). No
estimator of `Σ` is constructed.

Widened: the base `m⁰` need not be a share vector. -/
theorem tendstoInDistribution_pooled_and_plugIn {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : ℕ → Ω → G.Derivation s) (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n •
        (WithLp.toLp 2 (fun a : Σ R : V, G.Production R =>
            pooledAt cut (sampleCorpus (fun i => τ i ω) n) γ m0 a.1 a.2)
          - WithLp.toLp 2 (fun a : Σ R : V, G.Production R => mstar a.1 a.2)))
      atTop (id : EuclideanSpace ℝ (Σ R : V, G.Production R) → EuclideanSpace ℝ (Σ R : V,
          G.Production R))
      (fun _ => P) (multivariateGaussian 0 (sigmaPooled G s cut γ mstar m0)) ∧
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n •
        (WithLp.toLp 2 (fun a : Σ R : V, G.Production R =>
            plugInAt cut (sampleCorpus (fun i => τ i ω) n) γ m0 a.1 a.2)
          - WithLp.toLp 2 (fun a : Σ R : V, G.Production R => mstar a.1 a.2)))
      atTop (id : EuclideanSpace ℝ (Σ R : V, G.Production R) → EuclideanSpace ℝ (Σ R : V,
          G.Production R))
      (fun _ => P) (multivariateGaussian 0 (sigmaPlugIn G s cut γ mstar m0)) ∧
    (∃ SigmaW : Matrix V V ℝ, TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n •
        (WithLp.toLp 2 (pooledChargeAt cut (sampleCorpus (fun i => τ i ω) n) γ)
          - WithLp.toLp 2 ((G.cutIf cut).chargedLfp γ mstar)))
      atTop (id : EuclideanSpace ℝ V → EuclideanSpace ℝ V)
      (fun _ => P) (multivariateGaussian 0 SigmaW)) ∧
    (∀ R, ((sigmaPooled G s cut γ mstar m0).submatrix (Sigma.mk R) (Sigma.mk R)).rank ≤
      G.n R - 1) ∧
    (∀ R, ((sigmaPlugIn G s cut γ mstar m0).submatrix (Sigma.mk R) (Sigma.mk R)).rank ≤
      G.n R - 1) := by
  exact ⟨Skeleton.tendstoInDistribution_pooledEstimate hadm cut hmstar m0 hdata,
    Skeleton.tendstoInDistribution_plugInEstimate hadm cut hmstar m0 hdata,
    Skeleton.tendstoInDistribution_pooledCharge hadm cut hmstar hdata,
    fun R => Skeleton.rank_pooledCovariance_le hadm cut hmstar m0 R,
    fun R => Skeleton.rank_plugInCovariance_le hadm cut hmstar m0 R⟩

/-- **E-VI-6, the estimators are two maps of the mean per-tree statistics** (VI.6; cut arm by clause
(C)). For every sequence of derivations from `s` and every `n ≥ 1`, the pooled estimate of the first
`n` is `𝔣_loc` at the mean of the per-tree statistics `X_τ` (the uses of the productions and the
subtree charges), and the plug-in estimate is `𝔣_pl` at the mean of the uses. At a share vector
`m_true` both maps take the value `m_true` at the expected statistics and are smooth there: `C^k`
for every order `k`, the analytic order included.

Reading: `X_τ` is `treeTotals`, `𝔣_loc` is `pooledMap` and `𝔣_pl` is `plugInMap`; the expectations
are under the law `shareLaw cut γ m_true s`; the maps are those whose derivatives at these
expectations enter `sigmaPooled` and `sigmaPlugIn`. The first two clauses read no law. -/
theorem estimators_eq_maps_and_contDiffAt {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    (mstar m0 : G.ProdFun) (hmstar : G.IsShareVector mstar) :
    (∀ (τ : ℕ → G.Derivation s) (n : ℕ), 0 < n →
      pooledAt cut (sampleCorpus τ n) γ m0 =
          pooledMap cut γ m0
            (fun j => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, treeTotals cut γ (τ k) j) ∧
        plugInAt cut (sampleCorpus τ n) γ m0 =
          plugInMap cut γ m0
            (fun a => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, treeTotals cut γ (τ k) (Sum.inl a))) ∧
    pooledMap cut γ m0 (fun j => ∫ τ, treeTotals cut γ τ j ∂G.shareLaw cut γ mstar s) = mstar ∧
    (∀ k : WithTop ℕ∞, ContDiffAt ℝ k (pooledMap cut γ m0)
      (fun j => ∫ τ, treeTotals cut γ τ j ∂G.shareLaw cut γ mstar s)) ∧
    plugInMap cut γ m0
      (fun a => ∫ τ, treeTotals cut γ τ (Sum.inl a) ∂G.shareLaw cut γ mstar s) = mstar ∧
    ∀ k : WithTop ℕ∞, ContDiffAt ℝ k (plugInMap cut γ m0)
      (fun a => ∫ τ, treeTotals cut γ τ (Sum.inl a) ∂G.shareLaw cut γ mstar s) := by
  exact ⟨fun τ _ hn => ⟨Skeleton.pooledEstimate_ofSeq_eq cut γ m0 τ hn,
      Skeleton.plugInEstimate_ofSeq_eq cut γ m0 τ hn⟩,
    (Skeleton.contDiffAt_pooledShareMap_meanPerTreeStats hadm cut hmstar m0).1,
    (Skeleton.contDiffAt_pooledShareMap_meanPerTreeStats hadm cut hmstar m0).2.1,
    (Skeleton.contDiffAt_countShareMap_meanPerTreeStats hadm cut hmstar m0).1,
    (Skeleton.contDiffAt_countShareMap_meanPerTreeStats hadm cut hmstar m0).2.1⟩

/-- **E-VI-7 (a)** (VI.7(a); cut arm by clause (C)). At every charge and share vector
`m_true`: `I(m_true) = Dχᵀ F_out Dχ`, with
`F_out = ⊕_R v_s(R)·(multinomial Fisher information of the
output row at R)` and `Dχ` the chart differential; `I(m_true)` is positive definite.

Reading: local coordinates `ϑ` are the non-pivot productions (`simplexCoords`); `Dχ` is
`chartCoordJacobian`, `F_out` is `outputFisher` (diagonal `v_s(R)/P(p|R)`, the multinomial Fisher
information on row-tangent directions, which is where `Dχ` maps). (DM) is not a hypothesis of this
identity about the model at `m_true`. -/
theorem fisherInfo_eq_chartCoordJacobian_and_posDef {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar : G.ProdFun)
    (hmstar : G.IsShareVector mstar) :
    G.fisherInfo cut γ mstar s =
        (G.chartCoordJacobian cut γ mstar)ᵀ * G.outputFisher cut γ mstar s *
          G.chartCoordJacobian cut γ mstar ∧
    (G.fisherInfo cut γ mstar s).PosDef := by
  exact ⟨fisherInfo_eq_chartCoordJacobian hadm cut hmstar, posDef_fisherInfo hadm cut hmstar⟩

/-- **E-VI-7 (b)** (VI.7(b)). Every regular asymptotically linear estimator (RAL, regular in
derivative form, VI.D10) has `Cov(IF) ⪰ I(m_true)⁻¹`, with equality iff `IF = I⁻¹ℓ̇` almost surely;
`IF` is its influence function and `ℓ̇` the score.

Reading: RAL is the library's `IsRAL` along the draws `τ` under `P` (an estimator is a function of
the first `n` derivations; (DM) is not a hypothesis); `Cov(IF)` is `limitCovariance`; `⪰` is
`PosSemidef` of the difference; "almost surely" is under the law at `(γ, m_true)`. Efficiency in the
classical (Hájek–Le Cam) sense is `isClassicallyRegular_iff_isRAL`,
`exists_eq_conv_of_isClassicallyRegular`, `plugIn_isClassicallyRegular_and_exists_eq_conv`.

Widened: (DM), that the draws are an i.i.d. sample of the law at `m_true`, is not assumed.

Widened: `P` is any measure for which `IsRAL` holds, of mass one or not. -/
theorem limitCovariance_information_bound {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar : G.ProdFun)
    (hmstar : G.IsShareVector mstar)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : ℕ → Ω → G.Derivation s) :
    ∀ (est : ∀ n : ℕ, (Fin n → G.Derivation s) → G.ProdFun)
      (ψ : G.Derivation s → G.CoordIdx → ℝ), G.IsRAL P τ cut γ mstar est ψ →
      (G.limitCovariance cut γ mstar s ψ - (G.fisherInfo cut γ mstar s)⁻¹).PosSemidef ∧
      (G.limitCovariance cut γ mstar s ψ = (G.fisherInfo cut γ mstar s)⁻¹ ↔
        ψ =ᵐ[G.shareLaw cut γ mstar s] G.efficientInfluence cut γ mstar s) := by
  exact fun est ψ h => Skeleton.limitCovariance_information_bound hadm cut hmstar h

/-- **E-VI-7 (c)** (VI.7(c)). `m̂^pl` is RAL with influence function `IF = I⁻¹ℓ̇`, and
`Σ_pl = I(m_true)⁻¹`: the smallest limit covariance of any RAL estimator.

Reading: `Σ_pl` is `sigmaPlugIn` (E-VI-6) read in local coordinates (its entries at the non-pivot
productions); "the smallest" is E-VI-7 (b) applied to this estimator and is not restated.

Widened: the base `m⁰` need not be a share vector. -/
theorem plugIn_isRAL_and_sigmaPlugIn_eq_fisherInfo_inv {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : ℕ → Ω → G.Derivation s) (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    G.IsRAL P τ cut γ mstar
        (fun _n t => plugInAt cut (Skeleton.Corpus.unweighted t) γ m0)
        (G.efficientInfluence cut γ mstar s) ∧
    (Matrix.of fun a b : G.CoordIdx => sigmaPlugIn G s cut γ mstar m0 a.1 b.1) =
      (G.fisherInfo cut γ mstar s)⁻¹ := by
  exact ⟨plugIn_isRAL hadm cut hmstar m0 hdata, plugIn_covariance_coords hadm cut hmstar m0⟩

/-- **E-VI-7 (d)** (VI.7(d)). `m̂^loc` is RAL, and
`Σ_loc − Σ_pl = Cov(IF^loc − I⁻¹ℓ̇) = ∂_x𝔪 Cov(ξ) ∂_x𝔪ᵀ ⪰ 0`, with `∂_x𝔪` the derivative of
`𝔪_x[N]` in `x` at the limit point (expected counts, `x = Γ̄_true`) and `ξ` the influence function
of `Γ̂` minus its `L²`-projection on the span of the score.

Reading: the covariances are read in local coordinates. The expected counts are the per-tree means
`𝔼[cnt_τ(p)]` (the share map at counts is invariant under scaling the counts, so any normalisation
gives the same derivative). The influence function of `Γ̂` is `pooledChargeInfluence`, the
linearisation `(Γ^Σ_τ − Γ̄_true·cnt_τ)/𝔼[cnt_τ]` of the ratio of means; `ξ` is the library's
`scoreResidual` of it; `∂_x𝔪` is the library's `countShareJacobian` of the priced skeleton.

Widened: the base `m⁰` need not be a share vector. -/
theorem pooled_efficiency_gap {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : ℕ → Ω → G.Derivation s) (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    ∃ ψloc : G.Derivation s → G.CoordIdx → ℝ,
      G.IsRAL P τ cut γ mstar
        (fun _n t => pooledAt cut (Skeleton.Corpus.unweighted t) γ m0) ψloc ∧
      (Matrix.of fun a b : G.CoordIdx => sigmaPooled G s cut γ mstar m0 a.1 b.1) -
          (Matrix.of fun a b : G.CoordIdx => sigmaPlugIn G s cut γ mstar m0 a.1 b.1) =
        G.limitCovariance cut γ mstar s (fun t => ψloc t - G.efficientInfluence cut γ mstar s t) ∧
      (Matrix.of fun a b : G.CoordIdx => sigmaPooled G s cut γ mstar m0 a.1 b.1) -
          (Matrix.of fun a b : G.CoordIdx => sigmaPlugIn G s cut γ mstar m0 a.1 b.1) =
        (G.cutIf cut).countShareJacobian γ m0
            (fun R p => ∫ t, (Skeleton.Corpus.unweighted ![t]).count R p
              ∂G.shareLaw cut γ mstar s)
            ((G.cutIf cut).chargedLfp γ mstar) *
          (Matrix.of fun S S' : V =>
            covariance (fun t => G.scoreResidual cut γ mstar s
                (pooledChargeInfluence G s cut γ mstar) t S)
              (fun t => G.scoreResidual cut γ mstar s (pooledChargeInfluence G s cut γ mstar) t S')
              (G.shareLaw cut γ mstar s)) *
          ((G.cutIf cut).countShareJacobian γ m0
            (fun R p => ∫ t, (Skeleton.Corpus.unweighted ![t]).count R p
              ∂G.shareLaw cut γ mstar s)
            ((G.cutIf cut).chargedLfp γ mstar))ᵀ ∧
      ((Matrix.of fun a b : G.CoordIdx => sigmaPooled G s cut γ mstar m0 a.1 b.1) -
          (Matrix.of fun a b : G.CoordIdx =>
            sigmaPlugIn G s cut γ mstar m0 a.1 b.1)).PosSemidef := by
  exact Skeleton.pooled_efficiency_gap hadm cut hmstar m0 hdata

/-- **E-VI-7 (e)** (VI.7(e), witness of a strict gap). On `S → ε | ⟨S⟩⟨S⟩` at unit charge
with
`m_true = (0.56, 1.44)`, the limit variance of the terminal share is strictly larger for the pooled
estimator than for the plug-in.

Reading: what is stated is the strict gap
`Σ_pl(t,t) < Σ_loc(t,t)` at the terminal production `t`, with `Σ` the E-VI-6 covariances. That the
plug-in value is `I(m_true)⁻¹` is E-VI-7 (c), not restated here. Full arm. -/
theorem witness_treeSkeleton_plugIn_lt_pooled_terminal :
    sigmaPlugIn treeGrammar () false treeGrammar.unitCharge treeSkeletonTruthShares
        treeGrammar.equalShares ⟨(), false⟩ ⟨(), false⟩ <
      sigmaPooled treeGrammar () false treeGrammar.unitCharge treeSkeletonTruthShares
        treeGrammar.equalShares ⟨(), false⟩ ⟨(), false⟩ := by
  exact PooledGapWitness.plugIn_lt_pooled_terminal PooledWitness.isShareVector_truthShares _

/-- **E-VI-7 (f)(i)** (VI.7(f)(i); cut arm by clause (C)). Under (DM), an estimator
asymptotically linear at `m_true` (VI.D10: influence function `IF` centred and square integrable,
`√n(ϑ(T_n) − ϑ(m_true)) = n^{-1/2} Σ_i IF(τ_i) + o_P(1)`) is classically regular at `m_true` iff it
is RAL,
and then its limit law is `𝒩(0, Cov(IF))`.

Reading: classical regularity is the library's `IsClassicallyRegular` (VI.D10: for every direction
`h`, `√n(ϑ(T_n) − ϑ(m_true)) − h` under the local `n`-sample law `localSampleLaw` — `n` independent
derivations at the local shares `localShares m_true h n`, the share vector moved by `h/√n` in chart
coordinates — converges in law to `L`, tested on bounded continuous functions, the same `L` for
every `h`). RAL is the library's `IsRAL` along the (DM) sample (regular in derivative form,
`𝔼[IF ℓ̇ᵀ] = Id`); its first three fields are the asymptotic-linearity hypotheses `hL2`, `hmean`,
`hAL`. `Cov(IF)` is `limitCovariance`; `𝒩(0, Σ)` is Mathlib's `multivariateGaussian 0 Σ` read on the
coordinates by `WithLp.ofLp`. The clause is stated as: every limit law of a classically regular such
estimator forces RAL and is the Gaussian (so "then its limit law" covers every `L` the regularity
admits), and RAL gives classical regularity with the Gaussian; together these are the equivalence
and the limit law. The local laws are probability laws only for large `n` at a share vector
(`eventually_isProbabilityMeasure_localSampleLaw`); classical regularity is a limit and reads no
finite `n`. -/
theorem isClassicallyRegular_iff_isRAL {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s :
    V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar : G.ProdFun)
    (hmstar : G.IsShareVector mstar)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : ℕ → Ω → G.Derivation s) (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s))
    (est : ∀ n : ℕ, (Fin n → G.Derivation s) → G.ProdFun)
    (ψ : G.Derivation s → G.CoordIdx → ℝ)
    (hL2 : ∀ a, MemLp (fun t => ψ t a) 2 (G.shareLaw cut γ mstar s))
    (hmean : ∀ a, ∫ t, ψ t a ∂G.shareLaw cut γ mstar s = 0)
    (hAL : TendstoInMeasure P
      (fun (n : ℕ) ω =>
        Real.sqrt n • (G.simplexCoords (est n fun i => τ i ω) - G.simplexCoords mstar)
          - (Real.sqrt n)⁻¹ • ∑ i : Fin n, ψ (τ i ω))
      atTop 0) :
    (∀ L : Measure (G.CoordIdx → ℝ), G.IsClassicallyRegular cut γ mstar s est L →
      G.IsRAL P τ cut γ mstar est ψ ∧
        L = (multivariateGaussian 0 (G.limitCovariance cut γ mstar s ψ)).map WithLp.ofLp) ∧
    (G.IsRAL P τ cut γ mstar est ψ →
      G.IsClassicallyRegular cut γ mstar s est
        ((multivariateGaussian 0 (G.limitCovariance cut γ mstar s ψ)).map WithLp.ofLp)) := by
  exact Skeleton.isClassicallyRegular_iff_isRAL hadm cut hmstar hdata hL2 hmean hAL

/-- **E-VI-7 (f)(ii)** (VI.7(f)(ii); cut arm by clause (C)). Every estimator classically regular at
`m_true`, asymptotically linear or not, has limit law
`L = 𝒩(0, I(m_true)⁻¹) ∗ M` for some probability law `M` on the local coordinates.

Reading: classical regularity is the library's `IsClassicallyRegular` as in
`isClassicallyRegular_iff_isRAL` (no asymptotic linearity assumed); `I(m_true)` is `fisherInfo`
(positive definite, E-VI-7 (a)); `∗` is Mathlib's additive convolution of measures `Measure.conv`;
the Gaussian is `multivariateGaussian 0 I(m_true)⁻¹` read on the coordinates by `WithLp.ofLp`. (DM)
is not a hypothesis: the statement is about the local laws at `m_true` (a widening). The scope —
estimators that are not classically regular are not compared — is the hypothesis of the clause, not
a further clause. -/
theorem exists_eq_conv_of_isClassicallyRegular {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar : G.ProdFun)
    (hmstar : G.IsShareVector mstar) :
    ∀ (est : ∀ n : ℕ, (Fin n → G.Derivation s) → G.ProdFun) (L : Measure (G.CoordIdx → ℝ)),
      G.IsClassicallyRegular cut γ mstar s est L →
      ∃ M : Measure (G.CoordIdx → ℝ), IsProbabilityMeasure M ∧
        L = ((multivariateGaussian 0 (G.fisherInfo cut γ mstar s)⁻¹).map WithLp.ofLp) ∗ M := by
  exact Skeleton.exists_eq_conv_of_isClassicallyRegular hadm cut hmstar

/-- **E-VI-7 (f), efficiency of the plug-in** (VI.7(f); cut arm by clause (C)).
`m̂^pl` is classically regular at `m_true` with limit law `𝒩(0, I(m_true)⁻¹)`, and the limit law of
every
classically regular estimator at `m_true` is that law convolved with a probability law: `m̂^pl` is
efficient among all classically regular estimators.

Reading: `m̂^pl` is `plugInAt` of the unweighted corpus of the first `n` derivations from any base
`m⁰`, as in `plugIn_isRAL_and_sigmaPlugIn_eq_fisherInfo_inv`; classical regularity, the Gaussian and
`∗` as in `isClassicallyRegular_iff_isRAL` and `exists_eq_conv_of_isClassicallyRegular`. "Every
other limit law is its limit law convolved with independent noise" is the second conjunct (a
probability law `M`; independence is what the convolution of laws means). (DM) is not a hypothesis
(a widening: classical regularity reads only the local laws).

Widened: the base `m⁰` need not be a share vector. -/
theorem plugIn_isClassicallyRegular_and_exists_eq_conv {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar) :
    G.IsClassicallyRegular cut γ mstar s
        (fun _n t => plugInAt cut (Skeleton.Corpus.unweighted t) γ m0)
        ((multivariateGaussian 0 (G.fisherInfo cut γ mstar s)⁻¹).map WithLp.ofLp) ∧
    ∀ (est : ∀ n : ℕ, (Fin n → G.Derivation s) → G.ProdFun) (L : Measure (G.CoordIdx → ℝ)),
      G.IsClassicallyRegular cut γ mstar s est L →
      ∃ M : Measure (G.CoordIdx → ℝ), IsProbabilityMeasure M ∧
        L = ((multivariateGaussian 0 (G.fisherInfo cut γ mstar s)⁻¹).map WithLp.ofLp) ∗ M := by
  exact ⟨plugIn_isClassicallyRegular hadm cut hmstar m0,
    Skeleton.exists_eq_conv_of_isClassicallyRegular hadm cut hmstar⟩

/-! ### Smoothing and EM in shares -/

/-- **E-VI-8 (a)** (VI.8(a)). Pseudocounts to
pseudo-shares. For every corpus, masses `N^ps_R > 0`, base `m⁰` and either estimator, the
pseudo-share vector `m̂^ps|_R = (cnt(R)·m̂|_R + N^ps_R·m⁰|_R)/(cnt(R) + N^ps_R)` is a strictly
positive share vector at
every `n` (no mask, no gate) and prices safely; unvisited rules carry `m⁰` exactly.

Reading: the theorem is stated for every closed share vector `m̂`, which covers both estimators
(E-VI-3(a), E-VI-4(a)). "Prices safely" is `PricesSafely`. That `m̂^ps` is a mixture of two share
rows, weighted by the counts, is the definition of `pseudoShares`; no counts are smoothed into a
probability row. The weight of `m⁰` is `N^ps_R/(cnt(R) + N^ps_R)`, so a rule with little data sits
near `m⁰`; the margins of a fixed shrink coefficient are VI.17 and VI.26. -/
theorem pseudoEstimate_safe {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (c : G.Corpus s) (α : V → ℝ)
    (hα : ∀ R, 0 < α R) (m0 : G.ProdFun) (hm0 : G.IsShareVector m0) (mhat : G.ProdFun)
    (hmhat : G.IsClosedShare mhat) :
    (∀ R (p : G.Production R), 0 < c.pseudoEstimate α mhat m0 R p) ∧
    G.IsShareVector (c.pseudoEstimate α mhat m0) ∧
    PricesSafely G cut γ (c.pseudoEstimate α mhat m0) ∧
    (∀ R, ¬ c.IsVisited R → ∀ p : G.Production R, c.pseudoEstimate α mhat m0 R p = m0 R p) := by
  exact Skeleton.Corpus.pseudoEstimate_safe G s γ hadm cut c α hα m0 hm0 mhat hmhat

/-- **E-VI-8 (b)** (VI.8(b)). Under (DM), for either estimator: `m̂^ps → m_true` almost surely, and
`√n(m̂^ps − m̂) → 0` in probability (the reason, not a clause: the shrink coefficient
`N^ps_R/(cnt(R) + N^ps_R)` of a rule is of order `1/n`); the limit law itself is
`tendstoInDistribution_pseudoEstimate`.

Reading: `pl` selects the estimator (`estimatorAt`); the corpus of the first `n` draws is
unweighted; convergence in probability is coordinatewise `TendstoInMeasure`. That the limit law is
that of VI.6 follows from this clause and E-VI-6 by Slutsky's lemma, and is
`tendstoInDistribution_pseudoEstimate`. -/
theorem pseudoEstimate_consistency {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar) (hm0 : G.IsShareVector m0) (α : V → ℝ) (hα : ∀ R, 0 < α R)
    (pl : Bool) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : ℕ → Ω → G.Derivation s) (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    (∀ᵐ ω ∂P, ∀ R (p : G.Production R),
      Tendsto (fun n => (sampleCorpus (fun i => τ i ω) n).pseudoEstimate α
          (estimatorAt pl cut (sampleCorpus (fun i => τ i ω) n) γ m0) m0 R p)
        atTop (𝓝 (mstar R p))) ∧
    (∀ R (p : G.Production R), TendstoInMeasure P
      (fun (n : ℕ) ω => Real.sqrt n *
        ((sampleCorpus (fun i => τ i ω) n).pseudoEstimate α
            (estimatorAt pl cut (sampleCorpus (fun i => τ i ω) n) γ m0) m0 R p -
          estimatorAt pl cut (sampleCorpus (fun i => τ i ω) n) γ m0 R p))
      atTop (fun _ => 0)) := by
  exact Skeleton.pseudoEstimate_consistency G s γ hadm cut mstar m0 hmstar hm0 α hα pl P τ
    hdata

open Classical in
/-- **E-VI-8(b)′, the limit law** (VI.8(b)′, the limit law of VI.6 through VI.8(b); the Slutsky
corollary). Under (DM), for either estimator, the pseudo-share vector has the limit law of VI.6:
`√n(m̂^ps − m_true) ⇒ 𝒩(0, Σ)` with `Σ = Σ_pl` for the plug-in and `Σ = Σ_loc` for the pooled
estimate.

Reading: `pl` selects the estimator as in `estimatorAt` (`pl = true` the plug-in `plugInAt`,
`pl = false` the pooled `pooledAt`), and the covariance follows it: `sigmaPlugIn` for `pl = true`,
`sigmaPooled` otherwise. `m̂^ps` is `c.pseudoEstimate α (estimatorAt pl cut c γ m0) m0` on the
unweighted corpus `c` of the first `n` draws; vectors over all productions are read in
`EuclideanSpace ℝ (Σ R, G.Production R)` via `WithLp.toLp 2`, convergence in distribution is
Mathlib's
`TendstoInDistribution` and the limit `multivariateGaussian 0 Σ`, exactly as in E-VI-6. -/
theorem tendstoInDistribution_pseudoEstimate {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar) (hm0 : G.IsShareVector m0) (α : V → ℝ) (hα : ∀ R, 0 < α R)
    (pl : Bool) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : ℕ → Ω → G.Derivation s) (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n •
        (WithLp.toLp 2 (fun a : Σ R : V, G.Production R =>
            (sampleCorpus (fun i => τ i ω) n).pseudoEstimate α
              (estimatorAt pl cut (sampleCorpus (fun i => τ i ω) n) γ m0) m0 a.1 a.2)
          - WithLp.toLp 2 (fun a : Σ R : V, G.Production R => mstar a.1 a.2)))
      atTop (id : EuclideanSpace ℝ (Σ R : V, G.Production R) → EuclideanSpace ℝ (Σ R : V,
          G.Production R))
      (fun _ => P)
      (multivariateGaussian 0
        (if pl then sigmaPlugIn G s cut γ mstar m0 else sigmaPooled G s cut γ mstar m0)) := by
  exact Skeleton.tendstoInDistribution_pseudoEstimate G s γ hadm cut mstar m0 hmstar hm0 α
    hα pl P τ hdata

/-- **E-VI-8 (c), rows with little data sit near the base** (VI.8(c)). For every corpus, masses
`N^ps_R > 0`, base share vector `m⁰` and either estimator, at every production `p` of a rule `R`,
`|m̂^ps_p − m⁰_p| ≤ n_R · cnt(R)/(cnt(R) + N^ps_R)`: at a rule with few counts against its mass the
row of shares is near the base's.

Reading: `m̂^ps` is `pseudoEstimate α m̂ m⁰` with masses `α` at any closed share vector `m̂`, both
estimators being closed share vectors (`pooled_safety`, `isCountSystemSolution_plugInChargeAt`). No
charge and no arm is read. The margin of a fixed shrink coefficient is VI.17 and VI.26. -/
theorem abs_pseudoEstimate_sub_base_le {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (c : G.Corpus s) (α : V → ℝ) (hα : ∀ R, 0 < α R) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (mhat : G.ProdFun) (hmhat : G.IsClosedShare mhat) :
    ∀ R (p : G.Production R), |c.pseudoEstimate α mhat m0 R p - m0 R p| ≤
      G.n R * (c.ruleCount R / (c.ruleCount R + α R)) := by
  exact c.abs_pseudoEstimate_sub_base_le hα hm0 hmhat

/-- **E-VI-8, contrast witness** (VI.8: "a row filled from uniform pseudocounts is the critical row
`(1/2, 1/2)` on `S → ⟨S⟩⟨S⟩ | ε`, which no share vector at any charge prices").

Reading: only the mathematical content is stated — the row `(1/2, 1/2)` on the witness skeleton is
the output of no share vector at any positive charge, on either arm. No object here forms a row from
counts: the row filled from pseudocounts appears in the clause only as a contrast, and no estimate
of this chapter is formed that way. -/
theorem witness_treeSkeleton_drawnChart_ne_half :
    ∀ (cut : Bool) (γ m : treeGrammar.ProdFun), treeGrammar.IsPositiveCharge γ →
      treeGrammar.IsShareVector m → treeGrammar.drawnChart cut γ m ≠ fun _ _ => 1 / 2 := by
  exact BranchingDivergence.drawnChart_ne_half

/-- **E-VI-9 (a)** (VI.9(a); cut arm by clause (C)). For every law `q`
on complete derivations from `s` with finite mean size, the expected counts `N_q` conserve flow
and are anchored; `m⁺ = 𝔪_{Γ̄_{N_q}}[N_q]` (with `m⁰` on the rules where `N_q(R) = 0`) is a closed
share vector with productive support whose from-zero solve on the rules with `N_q(R) > 0`
is the count system's solution `Γ̄_{N_q}`, whose pricing output there is `N_q(p)/N_q(R)`, and which
is the only gated closed share vector with `m_p ∝ N_q(p)·Γ̄_{γ,m}(p)` within every rule where
`N_q(R) > 0` and `m = m⁰` on the other rules.

Reading: `N_q` is `expectedCountsUnder q`; the M-step is `mStepAt` (`mStep`, or `cutMStep` on the
cut arm, which reads the count system of `G_cut`); the root mass of a law on derivations from `s`
is `𝟙_s`, read on the arm by `rootMassAt`. Proportionality within a rule is "there is a factor
`k` at that rule"; the solved charges at a closed share vector are the library
`repricedChargedLfp` (a closed share vector is priced by its mask). Every object is a count
vector or a share vector:
nothing here forms or edits a probability row. -/
theorem isGatedClosedShare_mStepAt {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (q : Measure (G.Derivation s)) [IsProbabilityMeasure q]
    (hq : G.HasFiniteMeanSize q) :
    (G.cutIf cut).ConservesFlow (G.expectedCountsUnder q)
        (rootMassAt cut G (G.expectedCountsUnder q) (Pi.single s 1)) ∧
    (G.cutIf cut).IsAnchored (G.expectedCountsUnder q)
        (rootMassAt cut G (G.expectedCountsUnder q) (Pi.single s 1)) ∧
    (G.cutIf cut).IsGatedClosedShare (mStepAt cut G γ m0 q) ∧
    (∀ R, 0 < G.ruleMass (G.expectedCountsUnder q) R →
      (G.cutIf cut).repricedChargedLfp γ (mStepAt cut G γ m0 q) R =
        (G.cutIf cut).countSystemSolution γ (G.expectedCountsUnder q) R) ∧
    (∀ R, 0 < G.ruleMass (G.expectedCountsUnder q) R → ∀ p : G.Production R,
      (G.cutIf cut).repricedOutput γ (mStepAt cut G γ m0 q) R p =
        G.expectedCountsUnder q R p / G.ruleMass (G.expectedCountsUnder q) R) ∧
    (∀ m : G.ProdFun, (G.cutIf cut).IsGatedClosedShare m →
      (∀ R, 0 < G.ruleMass (G.expectedCountsUnder q) R → ∃ k : ℝ, ∀ p : G.Production R,
        m R p = k * (G.expectedCountsUnder q R p *
          (G.cutIf cut).prodChargeFun γ
            ((G.cutIf cut).repricedChargedLfp γ m) R p)) →
      (∀ R, ¬ 0 < G.ruleMass (G.expectedCountsUnder q) R → ∀ p : G.Production R, m R p = m0 R p) →
      m = mStepAt cut G γ m0 q) := by
  exact ⟨((Skeleton.anchoredFlow_instances G s γ hadm cut).2.1 q inferInstance hq).1,
      ((Skeleton.anchoredFlow_instances G s γ hadm cut).2.1 q inferInstance hq).2,
      Skeleton.isGatedClosedShare_mStep G s γ hadm cut hm0 q hq,
      Skeleton.repricedChargedLfp_mStep G s γ hadm cut hm0 q hq,
      Skeleton.repricedOutput_mStep G s γ hadm cut hm0 q hq, fun _ hm hprop hzero =>
      Skeleton.eq_mStep_of_proportional G s γ hadm cut m0 q hq hm hprop hzero⟩

/-- **E-VI-9 (b)** (VI.9(b); every round subcritical; cut arm by clause (C)). At every fed `m` the
posterior mixture `P^post_m` is a law on complete derivations with finite
mean size (so E-VI-9 (a) applies to `N_m`); `m ↦ m⁺` sends the fed set `𝔽` into `𝔽`; `𝔽` contains
every strictly positive share vector. Hence every iterate from a fed start is a closed share
vector with productive support priced by its mask: its pricing output is proper, strictly
positive on its support and subcritical.

Reading: the observation data are external and fixed (observations enter by the share map): the
E-step CONDITIONS a measured law on external observations and installs nothing. `𝔽` is `IsFedAt`
(`IsFed`, or `IsCutFed` on the cut arm); the law at `m` is `repricedMeasureAt`; that every `O_i` is
nonempty is a field of `PartialObservation`. "Priced by its mask" is `PricesByMask`, which carries
the properness, the positivity on the support and the subcriticality. That the iterates are in
general not strictly positive is `witness_treeSkeleton_tree_leaf_round`. -/
theorem emIterateAt_pricesByMask_of_isFedAt {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (d : G.ObservationData s) :
    (∀ m : G.ProdFun, IsFedAt cut G γ d m →
      IsProbabilityMeasure (d.posteriorMix (repricedMeasureAt cut G γ m s)) ∧
        G.HasFiniteMeanSize (d.posteriorMix (repricedMeasureAt cut G γ m s))) ∧
    (∀ m : G.ProdFun, IsFedAt cut G γ d m → IsFedAt cut G γ d (emStepAt cut G γ m0 d m)) ∧
    (∀ m : G.ProdFun, G.IsShareVector m → IsFedAt cut G γ d m) ∧
    (∀ m : G.ProdFun, IsFedAt cut G γ d m → ∀ k : ℕ,
      (G.cutIf cut).IsGatedClosedShare (emIterateAt cut G γ m0 d m k) ∧
        PricesByMask G cut γ (emIterateAt cut G γ m0 d m k)) := by
  exact ⟨fun m hm => Skeleton.posteriorMix_isProbabilityMeasure_hasFiniteMeanSize_of_isFed G
      hadm cut d hm, fun m hm => Skeleton.isFed_arm_emStep G hadm cut hm0 d hm, fun m hm =>
      Skeleton.isFed_arm_of_isShareVector G hadm cut d hm, fun m hm k =>
      (Skeleton.isGatedClosedShare_and_pricing_arm_emIterate G hadm cut hm0 d hm k).imp_right
        fun h => ⟨_, h⟩⟩

/-- **E-VI-9 (b), witness** (VI.9(b)). On `S → ⟨S⟩⟨S⟩ | ε` at unit charge, with the
one observation "the one-node derivation": from every fed `m` the step is `m⁺ = (0, 2)` (a mask:
the iterate is not strictly positive). From `m = (5/4, 3/4)` (output `(1/4, 3/4)`, `Γ̄ = 2`) the
fit rises from `3/4` to `1`.

Reading: `treeGrammar` has the terminal production `false` and the binary production `true`; the
literals list `true` (the binary production) first, so `m = (5/4, 3/4)` is written
`cond p (5/4) (3/4)` and `m⁺ = (0, 2)` is `cond p 0 2`.
The observation "the one-node derivation" is the set of
derivations that never apply the binary production (the only such derivation is the one-node
one); the data are any observation data all of whose observations are that set (one observation
of weight one, or copies with weights summing to one: the same posterior mixture). The full
skeleton is read (`cut = false`; the witness has one rule, so the cut skeleton is the same). The
step does not read `m⁰` (the start rule is always counted), so `m⁰` is arbitrary. -/
theorem witness_treeSkeleton_tree_leaf_round :
    ∀ d : treeGrammar.ObservationData (),
      (∀ i, (d.obs i).carrier = {τ | τ.useCount ⟨(), true⟩ = 0}) →
      (∀ m0 m : treeGrammar.ProdFun, treeGrammar.IsFed treeGrammar.unitCharge d m →
        treeGrammar.emStep treeGrammar.unitCharge m0 d m =
          fun _ p => cond (show Bool from p) 0 2) ∧
      treeGrammar.chart treeGrammar.unitCharge
          (fun _ p => cond (show Bool from p) (5 / 4) (3 / 4)) =
        (fun _ p => cond (show Bool from p) (1 / 4) (3 / 4)) ∧
      treeGrammar.chargedLfp treeGrammar.unitCharge
          (fun _ p => cond (show Bool from p) (5 / 4) (3 / 4)) = (fun _ => 2) ∧
      treeGrammar.emLikelihood treeGrammar.unitCharge d
          (fun _ p => cond (show Bool from p) (5 / 4) (3 / 4)) = 3 / 4 ∧
      treeGrammar.emLikelihood treeGrammar.unitCharge d
          (fun _ p => cond (show Bool from p) 0 2) = 1 := by
  exact ShareEMWitness.tree_leaf_round

/-- **E-VI-9 (c)** (VI.9(c); cut arm by clause (C)). For
every fed `m`, `ℓ(m⁺) ≥ ℓ(m)`, so the code length `−ℓ` never rises across a round; `e^{ℓ}` is at
most one; along the iterates from a fed start `e^{ℓ}` is nondecreasing and converges.

Reading: the fit `Π_i P_m(O_i)^{ω_i} = e^{ℓ(m)}` is `emLikelihoodAt`, the step `emStepAt`, the
iterates `emIterateAt`; "the code length never rises" is the per-step inequality read through
`−ln` and is not a separate conjunct. At a strictly positive limit
point the fit's limit is
`tendsto_emLikelihood_emIterate_of_mapClusterPt` and share convergence at an isolated one is
`tendsto_emIterate_of_mapClusterPt_of_isolated`; elsewhere (a ridge of fixed points, a limit on a
face) convergence is OPEN. -/
theorem emLikelihoodAt_le_emStepAt {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (d : G.ObservationData s) :
    (∀ m : G.ProdFun, IsFedAt cut G γ d m →
      emLikelihoodAt cut G γ d m ≤ emLikelihoodAt cut G γ d (emStepAt cut G γ m0 d m)) ∧
    (∀ m : G.ProdFun, IsFedAt cut G γ d m → emLikelihoodAt cut G γ d m ≤ 1) ∧
    (∀ m : G.ProdFun, IsFedAt cut G γ d m →
      Monotone (fun k : ℕ => emLikelihoodAt cut G γ d (emIterateAt cut G γ m0 d m k)) ∧
        ∃ ℓ : ℝ, Tendsto (fun k : ℕ => emLikelihoodAt cut G γ d (emIterateAt cut G γ m0 d m k))
          atTop (𝓝 ℓ)) := by
  exact ⟨fun _ hm => Skeleton.arm_emLikelihood_le_emStep G s γ hadm cut m0 hm0 d hm, fun _ hm
      => Skeleton.arm_emLikelihood_le_one G s γ hadm cut d hm, fun _ hm =>
      ⟨Skeleton.monotone_arm_emLikelihood_emIterate G s γ hadm cut m0 hm0 d hm,
      Skeleton.exists_tendsto_arm_emLikelihood_emIterate G s γ hadm cut m0 hm0 d hm⟩⟩

/-- **E-VI-9 (d)** (VI.9(d); cut arm by clause (C)). A fed `m` is
fixed exactly when `N_m(p)·Γ̄_m(p) ∝ m_p` within every rule where `N_m(R) > 0` and `m = m⁰` on the
rules where `N_m(R) = 0`. Equal shares are fixed exactly when `N_m(p)·Γ̄(p)` is constant within
every rule where `N_m(R) > 0` and `m⁰` is equal shares on the other rules.

Reading: `N_m` is `emCounts`; `Γ̄_m` is the solved charge through each production at the from-zero
solve
of `m`; proportionality within a rule is "there is a factor `k` at that rule". Convergence of the
iterates (a limit point exists; at a strictly positive one the fit converges to its value there;
an isolated one is the limit) is `exists_isClosedShare_mapClusterPt_emIterate`,
`tendsto_emLikelihood_emIterate_of_mapClusterPt`, `tendsto_emIterate_of_mapClusterPt_of_isolated`
and `tendsto_emIterate_of_mapClusterPt_of_finite`; nothing here states it. That every strictly
positive fixed point is stationary is `hasFDerivAt_emLikelihood_coordShares_of_emStep_eq`. That
fixed points need not be isolated is `witness_rigidSelfLoop_univ_fixed`, with the instance
`witness_rigidSelfLoop_threeHalves`. -/
theorem emStepAt_eq_self_iff {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (d : G.ObservationData s) :
    (∀ m : G.ProdFun, IsFedAt cut G γ d m →
      (emStepAt cut G γ m0 d m = m ↔
        ((∀ R, 0 < G.ruleMass (emCounts cut G γ d m) R → ∃ k : ℝ, ∀ p : G.Production R,
            emCounts cut G γ d m R p * (G.cutIf cut).prodChargeFun γ
              ((G.cutIf cut).repricedChargedLfp γ m) R p = k * m R p) ∧
          ∀ R, ¬ 0 < G.ruleMass (emCounts cut G γ d m) R → ∀ p : G.Production R,
            m R p = m0 R p))) ∧
    (IsFedAt cut G γ d G.equalShares →
      (emStepAt cut G γ m0 d G.equalShares = G.equalShares ↔
        ((∀ R, 0 < G.ruleMass (emCounts cut G γ d G.equalShares) R → ∀ p q : G.Production R,
            emCounts cut G γ d G.equalShares R p * (G.cutIf cut).prodChargeFun γ
                ((G.cutIf cut).repricedChargedLfp γ G.equalShares) R p =
              emCounts cut G γ d G.equalShares R q * (G.cutIf cut).prodChargeFun γ
                ((G.cutIf cut).repricedChargedLfp γ G.equalShares) R q) ∧
          ∀ R, ¬ 0 < G.ruleMass (emCounts cut G γ d G.equalShares) R → ∀ p : G.Production R,
            G.equalShares R p = m0 R p))) := by
  exact ⟨fun _ hm => Skeleton.arm_emStep_eq_self_iff G s γ hadm cut m0 hm0 d hm,
      Skeleton.arm_emStep_equalShares_eq_iff G s γ hadm cut m0 hm0 d⟩

/-- **E-VI-9 (d), witness: every strictly positive share vector is fixed** (VI.9(d)). On `S → ⟨S⟩ |
ε` at unit charge, with the one observation
"every derivation": `P^post_m = P_m`, and every strictly positive share vector is fixed.

Reading: `rigidSelfLoop` (production `true` is `⟨S⟩`, `false` is `ε`); the data are any
observation data all of whose observations are the set of all derivations (the same posterior
mixture as the one observation). The full skeleton is read; the step does not read `m⁰` (the
start rule is always counted), so `m⁰` is arbitrary. The instance `(3/2, 1/2)` is
`witness_rigidSelfLoop_threeHalves`. -/
theorem witness_rigidSelfLoop_univ_fixed :
    ∀ d : rigidSelfLoop.ObservationData (), (∀ i, (d.obs i).carrier = Set.univ) →
      ∀ m0 m : rigidSelfLoop.ProdFun, rigidSelfLoop.IsShareVector m →
        d.posteriorMix (rigidSelfLoop.repricedMeasure rigidSelfLoop.unitCharge m ()) =
            rigidSelfLoop.repricedMeasure rigidSelfLoop.unitCharge m () ∧
          rigidSelfLoop.emStep rigidSelfLoop.unitCharge m0 d m = m := by
  exact ShareEMWitness.rigidSelfLoop_univ_fixed

/-- **E-VI-9 (d), witness instance** (VI.9(d)). On `S → ⟨S⟩ | ε` at unit charge,
with the one observation "every derivation", at `m = (3/2, 1/2)`: output `(1/2, 1/2)`, `Γ̄ = 2`,
`N_m = (1, 1)`, `Γ̄_{N_m} = 2`, `m⁺ = (3/2, 1/2)`.

Reading: as `witness_rigidSelfLoop_univ_fixed`; the literals list `true` (`⟨S⟩`) first, so
`m = cond p (3/2) (1/2)`; `N_m` is `emCounts` on the full arm and `Γ̄_{N_m}` the count system's
solution `countSystemSolution` at `N_m`. -/
theorem witness_rigidSelfLoop_threeHalves :
    ∀ d : rigidSelfLoop.ObservationData (), (∀ i, (d.obs i).carrier = Set.univ) →
      ∀ m0 : rigidSelfLoop.ProdFun,
        rigidSelfLoop.chart rigidSelfLoop.unitCharge
            (fun _ p => cond (show Bool from p) (3 / 2) (1 / 2)) = (fun _ _ => 1 / 2) ∧
          rigidSelfLoop.chargedLfp rigidSelfLoop.unitCharge
            (fun _ p => cond (show Bool from p) (3 / 2) (1 / 2)) = (fun _ => 2) ∧
          emCounts false rigidSelfLoop rigidSelfLoop.unitCharge d
            (fun _ p => cond (show Bool from p) (3 / 2) (1 / 2)) = (fun _ _ => 1) ∧
          rigidSelfLoop.countSystemSolution rigidSelfLoop.unitCharge (fun _ _ => 1) = (fun _ => 2) ∧
          rigidSelfLoop.emStep rigidSelfLoop.unitCharge m0 d
              (fun _ p => cond (show Bool from p) (3 / 2) (1 / 2)) =
            fun _ p => cond (show Bool from p) (3 / 2) (1 / 2) := by
  exact ShareEMWitness.rigidSelfLoop_threeHalves

/-- **E-VI-9 (d), stationarity** (VI.9(d); cut arm by clause (C)). At every strictly positive share
vector `m`
fixed by the EM step, the fit `e^{ℓ}` read in the local share coordinates has derivative zero at the
coordinates of `m`.

Reading: the fit is `emLikelihoodAt` (the fit `e^{ℓ}` of E-VI-9 (c)) and the step `emStepAt`; the
local share coordinates are the chart `simplexCoords` with inverse `coordShares` (the pivot of
each rule carries `n_R` minus the other coordinates), so "the derivative of `e^{ℓ}` vanishes" is
`HasFDerivAt` of `ϑ ↦ e^{ℓ(coordShares ϑ)}` with derivative `0` at `simplexCoords m`. A strictly
positive share vector is fed (E-VI-9 (b), third conjunct), so no fed hypothesis is stated. At a
closed fixed point on a face (a share zero somewhere) the fit has no neighbourhood among share
vectors; its stationarity within the face is
`hasFDerivWithinAt_emLikelihood_face_of_emStep_eq`. -/
theorem hasFDerivAt_emLikelihood_coordShares_of_emStep_eq {V : Type*} [Fintype V] [DecidableEq V] (G
    : Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (d : G.ObservationData s) (m : G.ProdFun)
    (hm : G.IsShareVector m) (hfix : emStepAt cut G γ m0 d m = m) :
    HasFDerivAt (fun ϑ => emLikelihoodAt cut G γ d (G.coordShares ϑ))
      (0 : (G.CoordIdx → ℝ) →L[ℝ] ℝ) (G.simplexCoords m) := by
  exact Skeleton.hasFDerivAt_emLikelihood_coordShares_of_emStep_eq hadm cut hm0 d hm hfix

/-- **E-VI-9 (d), stationarity on a face** (VI.9(d); cut arm by clause (C)). At an admissible
grammar with base shares a share vector, let `m` be a fed closed share vector that the EM step
fixes; some of its shares may be zero. Within the closed share vectors that vanish wherever `m`
does, the fit has derivative zero at `m`.

Reading: the derivative is taken within that set, in the shares themselves (`HasFDerivWithinAt`);
the arms are written out (`bif cut then … else …`). Directions that open a zero share are outside
the set, and nothing is stated about them. At a strictly positive `m` see
`hasFDerivAt_emLikelihood_coordShares_of_emStep_eq`. -/
theorem hasFDerivWithinAt_emLikelihood_face_of_emStep_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    (d : G.ObservationData s) {m : G.ProdFun}
    (hm : if cut then G.IsCutFed γ d m else G.IsFed γ d m)
    (hfix : (bif cut then G.cutEmStep γ m0 d m else G.emStep γ m0 d m) = m) :
    HasFDerivWithinAt (fun m' => bif cut then G.cutEmLikelihood γ d m' else G.emLikelihood γ d m')
      (0 : G.ProdFun →L[ℝ] ℝ)
      {m' | (G.cutIf cut).IsClosedShare m' ∧ ∀ R p, m R p = 0 → m' R p = 0} m := by
  exact Skeleton.hasFDerivWithinAt_emLikelihood_face_of_emStep_eq hadm cut hm0 d hm hfix

/-- **E-VI-9 (d), limit points** (VI.9(d); cut arm by clause (C)). For every
fed start `m` and every strictly positive share vector `m^lim` that is a limit point of the iterates
`m, m⁺, m⁺⁺, …`, the round fixes `m^lim`, and the fit `e^{ℓ}` read in the local share coordinates
has derivative zero at the coordinates of `m^lim`.

Reading: the iterates are `emIterateAt` (the `k`-th iterate of `emStepAt` from `m`), as in
E-VI-9 (c); "limit point" is a cluster point of the iterate sequence along `atTop`
(`MapClusterPt`, a limit of some subsequence), in the product topology on share families;
"strictly positive" is `IsShareVector`; the stationarity conjunct is the form of
`hasFDerivAt_emLikelihood_coordShares_of_emStep_eq` at `m^lim`. That a limit point exists is
`exists_isClosedShare_mapClusterPt_emIterate`, and the convergence of the iterates at an isolated
strictly positive limit point is `tendsto_emIterate_of_mapClusterPt_of_isolated`; nothing here
states either. Limit points on a face (a share zero somewhere) are not covered, and nothing here
states anything about them. -/
theorem emStep_eq_and_hasFDerivAt_of_mapClusterPt {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (d : G.ObservationData s) (m : G.ProdFun)
    (hfed : IsFedAt cut G γ d m) (mbar : G.ProdFun) (hmbar : G.IsShareVector mbar)
    (hlim : MapClusterPt mbar atTop (fun k : ℕ => emIterateAt cut G γ m0 d m k)) :
    emStepAt cut G γ m0 d mbar = mbar ∧
      HasFDerivAt (fun ϑ => emLikelihoodAt cut G γ d (G.coordShares ϑ))
        (0 : (G.CoordIdx → ℝ) →L[ℝ] ℝ) (G.simplexCoords mbar) := by
  exact Skeleton.emStep_eq_and_hasFDerivAt_of_mapClusterPt hadm cut hm0 d hfed hmbar hlim

/-- **E-VI-9(d)′, convergence (i): a limit point exists** (VI.9(d)′; cut arm by clause (C)). From
every fed start `m` the rounds `m, m⁺, m⁺⁺, …` have a limit point among the closed share vectors.

Reading: the iterates are `emIterateAt` (the `k`-th iterate of `emStepAt` from `m`), as in
E-VI-9 (c); "limit point" is a cluster point of the iterate sequence along `atTop`
(`MapClusterPt`), in the product topology on share families, as in
`emStep_eq_and_hasFDerivAt_of_mapClusterPt`; "a closed share vector" is `IsClosedShare`
(nonnegative, summing to `n_R` at every live rule; the productions and out-degrees of the priced
skeleton are those of `G`, so one predicate serves both arms). The limit point need not be strictly
positive, nor gated (its support need not stay productive); nothing here states either. -/
theorem exists_isClosedShare_mapClusterPt_emIterate {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (d : G.ObservationData s) (m : G.ProdFun)
    (hfed : IsFedAt cut G γ d m) :
    ∃ mbar : G.ProdFun, G.IsClosedShare mbar ∧
      MapClusterPt mbar atTop (fun k : ℕ => emIterateAt cut G γ m0 d m k) := by
  exact Skeleton.exists_isClosedShare_mapClusterPt_emIterate hadm cut hm0 d hfed

/-- **E-VI-9(d)′, convergence (ii): the fit's limit at a limit point** (VI.9(d)′; cut arm by
clause (C)). From every fed start `m`, at every strictly positive limit
point `m̄` of the rounds, the fit's limit along the rounds (E-VI-9 (c)) is the fit at `m̄`.

Reading: the fit is `emLikelihoodAt` (the fit `e^{ℓ}` of E-VI-9 (c)); the iterates, "limit point"
and "strictly positive" (`IsShareVector`, whose shares are positive at every production) are
read as in `emStep_eq_and_hasFDerivAt_of_mapClusterPt`; "the fit's limit is the fit at `m̄`" is
`Tendsto` of the fit along the iterates to `𝓝 (emLikelihoodAt … mbar)`. Limit points on a face are
not covered, and nothing here states anything about them. -/
theorem tendsto_emLikelihood_emIterate_of_mapClusterPt {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (d : G.ObservationData s) (m : G.ProdFun)
    (hfed : IsFedAt cut G γ d m) (mbar : G.ProdFun) (hmbar : G.IsShareVector mbar)
    (hlim : MapClusterPt mbar atTop (fun k : ℕ => emIterateAt cut G γ m0 d m k)) :
    Tendsto (fun k : ℕ => emLikelihoodAt cut G γ d (emIterateAt cut G γ m0 d m k)) atTop
      (𝓝 (emLikelihoodAt cut G γ d mbar)) := by
  exact Skeleton.tendsto_emLikelihood_emIterate_of_mapClusterPt hadm cut hm0 d hfed hmbar hlim

/-- **E-VI-9(d)′, convergence (iii): an isolated limit point is the limit** (VI.9(d)′; cut arm by
clause (C)). From every fed start `m`, if a strictly positive limit
point `m̄` of the rounds is isolated among the strictly positive fixed points of the round (some
neighbourhood of `m̄` holds no other strictly positive fixed share vector), the share iterates
converge to `m̄`.

Reading: the iterates, "limit point" and "strictly positive" (`IsShareVector`) are read as in
`emStep_eq_and_hasFDerivAt_of_mapClusterPt`; "isolated" is `hiso`: a neighbourhood `U ∈ 𝓝 mbar`
(product topology on share families) in which every strictly positive share vector fixed by the
round `emStepAt` is `mbar`; "converge" is `Tendsto` of the iterates to `𝓝 mbar`. Not claimed (open):
convergence when the strictly positive fixed points near a limit point form a continuum (a ridge:
every strictly positive share vector is fixed in `witness_rigidSelfLoop_univ_fixed`), and
convergence toward a face; nothing here states either. -/
theorem tendsto_emIterate_of_mapClusterPt_of_isolated {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (d : G.ObservationData s) (m : G.ProdFun)
    (hfed : IsFedAt cut G γ d m) (mbar : G.ProdFun) (hmbar : G.IsShareVector mbar)
    (hlim : MapClusterPt mbar atTop (fun k : ℕ => emIterateAt cut G γ m0 d m k))
    (hiso : ∃ U ∈ 𝓝 mbar, ∀ m' ∈ U, G.IsShareVector m' →
      emStepAt cut G γ m0 d m' = m' → m' = mbar) :
    Tendsto (fun k : ℕ => emIterateAt cut G γ m0 d m k) atTop (𝓝 mbar) := by
  exact Skeleton.tendsto_emIterate_of_mapClusterPt_of_isolated hadm cut hm0 d hfed hmbar hlim
    hiso

/-- **E-VI-9(d)′, convergence: finitely many fixed points** (VI.9(d)′; cut arm by clause (C)).
When the round has finitely many strictly positive fixed points, every run from a fed start with a
strictly positive limit point converges to it.

Reading: the strictly positive fixed points of the round are the set
`{m' | G.IsShareVector m' ∧ emStepAt … m' = m'}`, and "finitely many" is `Set.Finite`; the
iterates, "limit point", "strictly positive" and "converges" are read as in
`tendsto_emIterate_of_mapClusterPt_of_isolated`. The base shares `m⁰` and the data `d` are those of
the run, so the finiteness is of the round the run iterates. -/
theorem tendsto_emIterate_of_mapClusterPt_of_finite {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (d : G.ObservationData s) (m : G.ProdFun)
    (hfed : IsFedAt cut G γ d m)
    (hfin : {m' : G.ProdFun | G.IsShareVector m' ∧ emStepAt cut G γ m0 d m' = m'}.Finite)
    (mbar : G.ProdFun) (hmbar : G.IsShareVector mbar)
    (hlim : MapClusterPt mbar atTop (fun k : ℕ => emIterateAt cut G γ m0 d m k)) :
    Tendsto (fun k : ℕ => emIterateAt cut G γ m0 d m k) atTop (𝓝 mbar) := by
  exact Skeleton.tendsto_emIterate_of_mapClusterPt_of_finite hadm cut hm0 d hfed hfin hmbar
    hlim

/-- **E-VI-9 (e) (i), (iii)** (VI.9(e)(i); cut arm by clause (C)). On
singleton observations (the data of a corpus) one EM step from every fed `m` is the plug-in
estimate `m̂^pl`; and the local variant (the share map at the expected pooled subtree charge of a
law `q` with finite mean size) is a gated closed share vector priced by its mask. The step
to it can lower the fit: `witness_treeSkeleton_localMStep_lowers_fit`.

Reading: singleton data are `ObservationData.ofCorpus` (each `ω_i` the normalised tree weight);
"from every `m ∈ 𝔽`" is from every fed `m`. Share mixtures (clause (e)(ii)) are
`isGatedClosedShare_mix_emStepAt`. -/
theorem emStepAt_ofCorpus_eq_plugInAt {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s :
    V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) :
    (∀ (c : G.Corpus s) (hc : 0 < c.size) (m : G.ProdFun),
      IsFedAt cut G γ (Skeleton.ObservationData.ofCorpus c hc) m →
      emStepAt cut G γ m0 (Skeleton.ObservationData.ofCorpus c hc) m =
        plugInAt cut c γ m0) ∧
    (∀ q : Measure (G.Derivation s), IsProbabilityMeasure q → G.HasFiniteMeanSize q →
      (G.cutIf cut).IsGatedClosedShare (localMStepAt cut G γ m0 q) ∧
        PricesByMask G cut γ (localMStepAt cut G γ m0 q)) := by
  exact ⟨fun c hc m hm => Skeleton.arm_emStep_ofCorpus_eq_plugInEstimate G s γ hadm cut m0 c
      hc m hm, fun q _ hfin => (Skeleton.isGatedClosedShare_and_pricing_arm_localMStep G s γ
      hadm cut hm0 q hfin).imp_right fun h => ⟨_, h⟩⟩

open BranchingDivergence PooledWitness ShareEMWitness in
/-- **E-VI-9 (e) (iii), witness: the local step can lower the fit** (VI.9(e)). On
`S → ⟨S⟩⟨S⟩ | ε` at the unit charge, with every observation the three-node derivation alone and any
base shares, shares written `⟨S⟩⟨S⟩` first: from every fed share vector the EM step is `(14/9, 4/9)`
and the local maximisation step at the same posterior is `(26/19, 12/19)`; both are fed; the fit is
`4/27` at the first and strictly below `4/27` at the second. So the local step taken
from `(14/9, 4/9)` strictly lowers the fit.

Reading: `BranchingDivergence.treeSkeleton`, whose production `true` is `⟨S⟩⟨S⟩`; `cherryTree` is
the three-node derivation; the local step is `localMStep` at the posterior mixture, as `emStep` is
`mStep` there. -/
theorem witness_treeSkeleton_localMStep_lowers_fit (d : treeSkeleton.ObservationData ())
    (hd : ∀ i, (d.obs i).carrier = {cherryTree}) (m0 : treeSkeleton.ProdFun) :
    (∀ m, treeSkeleton.IsFed treeSkeleton.unitCharge d m →
      treeSkeleton.emStep treeSkeleton.unitCharge m0 d m =
          (fun _ p => cond (show Bool from p) (14 / 9) (4 / 9)) ∧
        treeSkeleton.localMStep treeSkeleton.unitCharge m0
            (d.posteriorMix (treeSkeleton.repricedMeasure treeSkeleton.unitCharge m ())) =
          fun _ p => cond (show Bool from p) (26 / 19) (12 / 19)) ∧
    treeSkeleton.IsFed treeSkeleton.unitCharge d
      (fun _ p => cond (show Bool from p) (14 / 9) (4 / 9)) ∧
    treeSkeleton.IsFed treeSkeleton.unitCharge d
      (fun _ p => cond (show Bool from p) (26 / 19) (12 / 19)) ∧
    treeSkeleton.emLikelihood treeSkeleton.unitCharge d
      (fun _ p => cond (show Bool from p) (14 / 9) (4 / 9)) = 4 / 27 ∧
    treeSkeleton.emLikelihood treeSkeleton.unitCharge d
      (fun _ p => cond (show Bool from p) (26 / 19) (12 / 19)) < 4 / 27 := by
  exact LocalRoundWitness.localMStep_lowers_fit d hd m0

/-- **E-VI-4′(e) (i), consistency of one step on complete data** (VI.4′(e); cut arm by clause
(C)). Under (DM), on the data of the first `n ≥ 1` unweighted draws, one EM
step from any fed shares `m_n` (which may change with `n` and with the draws) converges to `m_true`
almost surely at every production.

Reading: the data of the first `n + 1` draws is `sampleData` (`ObservationData.ofCorpus` of
`sampleCorpus`, at index `n`, so the corpus is never empty and its size needs no hypothesis); the
fed shares are a family `m : ℕ → Ω → G.ProdFun`, fed (`IsFedAt`) for those data at every `n` and
every outcome, with no measurability asked.

Widened: the base `m⁰` need not be a share vector.

Widened: that `P` is a probability measure is not asked: the draws have a law, so it is one. -/
theorem ae_tendsto_emStep_ofCorpus {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : ℕ → Ω → G.Derivation s) (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s))
    (m : ℕ → Ω → G.ProdFun)
    (hfed : ∀ n ω, IsFedAt cut G γ (sampleData (fun i => τ i ω) n) (m n ω)) :
    ∀ᵐ ω ∂P, ∀ R (p : G.Production R),
      Tendsto (fun n => emStepAt cut G γ m0 (sampleData (fun i => τ i ω) n) (m n ω) R p) atTop
        (𝓝 (mstar R p)) := by
  exact Skeleton.ae_tendsto_emStep_ofCorpus G s γ hadm cut mstar m0 hmstar P τ hdata m hfed

/-- **E-VI-9 (e) (ii), share mixtures** (VI.9(e)(ii); cut arm by clause (C)). Damped, averaged and
smoothed rounds are share mixtures: for `m ∈ 𝔽`, `ϑ ∈ [0, 1]` and a closed share vector `m'`, the
mixture `(1−ϑ)m⁺ + ϑm'` is a closed share vector, priced by its mask when `ϑ < 1` or `m'` has
productive support; it lies in `𝔽` whenever `ϑ < 1` or `m' ∈ 𝔽`; it is strictly positive when
`ϑ > 0` and `m'` is. The fit can fall across these rounds (`witness_dampedWitness_damped_round`).

Reading: the mixture is formed in shares (`•`, `+` on production functions), never on output rows.
"Priced by its mask" is stated where the mixture's support is productive: when `ϑ < 1` (its support
contains that of `m⁺`) or when `m'` is itself gated (at `ϑ = 1` the mixture is `m'`, and an ungated
closed `m'` is not priced by any mask). The usual choices of `m'` (the current or an earlier
iterate, the base, pseudo-shares) are all gated. -/
theorem isGatedClosedShare_mix_emStepAt {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s
    : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (d : G.ObservationData s) :
    ∀ m : G.ProdFun, IsFedAt cut G γ d m → ∀ ϑ : ℝ, 0 ≤ ϑ → ϑ ≤ 1 →
      ∀ m' : G.ProdFun, G.IsClosedShare m' →
        ((ϑ < 1 ∨ (G.cutIf cut).IsGatedClosedShare m') →
          (G.cutIf cut).IsGatedClosedShare ((1 - ϑ) • emStepAt cut G γ m0 d m + ϑ • m') ∧
            PricesByMask G cut γ ((1 - ϑ) • emStepAt cut G γ m0 d m + ϑ • m')) ∧
        ((ϑ < 1 ∨ IsFedAt cut G γ d m') →
          IsFedAt cut G γ d ((1 - ϑ) • emStepAt cut G γ m0 d m + ϑ • m')) ∧
        (0 < ϑ → (∀ R (p : G.Production R), 0 < m' R p) →
          ∀ R (p : G.Production R), 0 < ((1 - ϑ) • emStepAt cut G γ m0 d m + ϑ • m') R p) := by
  exact fun m hm ϑ h0 h1 m' hm' => ⟨fun h =>
      (Skeleton.isGatedClosedShare_and_pricing_mix_arm_emStep G s γ hadm cut m0 hm0 d hm h0 h1
      hm' h).imp_right fun h => ⟨_, h⟩, fun h =>
      Skeleton.isFed_mix_arm_emStep G s γ hadm cut m0 hm0 d hm h0 h1 hm' h,
      fun hϑ hpos => Skeleton.mix_arm_emStep_pos G s γ hadm cut m0 hm0 d hm h1 hϑ hpos⟩

/-- **Witness skeleton** `S → ⟨A⟩⟨A⟩ | ε | ⟨A⟩`, `A → ε | ε` on `Fin 2` (`S = 0`, `A = 1`): at `S`
the productions `0, 1, 2` are `p₁ = ⟨A⟩⟨A⟩`, `p₂ = ε`, `p₃ = ⟨A⟩`; at `A` the productions `0, 1` are
`a`, `b`, both terminal. The statement about it is `witness_dampedWitness_damped_round`. -/
def dampedWitness : Skeleton (Fin 2) where
  Production R := Fin (if R = 0 then 3 else 2)
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if R = 0 ∧ S = 1 then (if (p : ℕ) = 0 then 2 else if (p : ℕ) = 2 then 1 else 0)
    else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The witness charges `(1, 50, 50; 1, 50)` on `dampedWitness`. -/
noncomputable def dampedWitnessCharge : dampedWitness.ProdFun :=
  fun _ p => if ((show Fin _ from p) : ℕ) = 0 then 1 else 50

/-- The witness start `m = (1/2, 3/2, 1; 1/2, 3/2)` on `dampedWitness`. -/
noncomputable def dampedWitnessShares : dampedWitness.ProdFun :=
  fun R p => if R = 0 then
      (if ((show Fin _ from p) : ℕ) = 0 then 1 / 2 else if ((show Fin _ from p) : ℕ) = 1 then 3 / 2
        else 1)
    else (if ((show Fin _ from p) : ℕ) = 0 then 1 / 2 else 3 / 2)

/-- The witness step `m⁺ = (0, 171/91, 102/91; 2, 0)` on `dampedWitness`. -/
noncomputable def dampedWitnessStep : dampedWitness.ProdFun :=
  fun R p => if R = 0 then
      (if ((show Fin _ from p) : ℕ) = 0 then 0
        else if ((show Fin _ from p) : ℕ) = 1 then 171 / 91 else 102 / 91)
    else (if ((show Fin _ from p) : ℕ) = 0 then 2 else 0)

/-- **E-VI-9 (e) (ii), witness: the fit can fall across a damped round** (VI.9(e)(ii)). On `S →
⟨A⟩⟨A⟩ | ε | ⟨A⟩, A → ε | ε` at charges `(1, 50, 50; 1, 50)`, with the one
observation `{S → ε; S → ⟨A⟩ with A → a}`: from `m = (1/2, 3/2, 1; 1/2, 3/2)` (fit
`40921/92177`) the step is `m⁺ = (0, 171/91, 102/91; 2, 0)` (fit `1`); the damped round
`(9/10)m + (1/10)m⁺` has fit `1665107099/3899563151`, below the fit at `m`. The cause: `Γ̄(A)`
falls from `200/53` to `2000/677`, which cheapens `⟨A⟩⟨A⟩` and raises its draw at `S`.

Reading: `dampedWitness`, `dampedWitnessCharge`, `dampedWitnessShares`, `dampedWitnessStep`. The
observation is the set of derivations that never apply `p₁` nor `b` (exactly the two derivations
named); the data are any observation data all of whose observations are that set. The full skeleton
is read; both rules are always counted, so `m⁰` is arbitrary. The last two clauses are the
probability of `⟨A⟩⟨A⟩` at `S`, which rises from about `0.546` to about `0.566`. -/
theorem witness_dampedWitness_damped_round :
    ∀ d : dampedWitness.ObservationData 0,
      (∀ i, (d.obs i).carrier = {τ | τ.useCount ⟨0, (0 : Fin 3)⟩ = 0 ∧
        τ.useCount ⟨1, (1 : Fin 2)⟩ = 0}) →
      ∀ m0 : dampedWitness.ProdFun,
        dampedWitness.emStep dampedWitnessCharge m0 d dampedWitnessShares =
            dampedWitnessStep ∧
          dampedWitness.emLikelihood dampedWitnessCharge d dampedWitnessShares =
            40921 / 92177 ∧
          dampedWitness.emLikelihood dampedWitnessCharge d dampedWitnessStep = 1 ∧
          dampedWitness.emLikelihood dampedWitnessCharge d
              ((9 / 10 : ℝ) • dampedWitnessShares + (1 / 10 : ℝ) • dampedWitnessStep) =
            1665107099 / 3899563151 ∧
          dampedWitness.chargedLfp dampedWitnessCharge dampedWitnessShares 1
              = 200 / 53 ∧
          dampedWitness.chargedLfp dampedWitnessCharge
              ((9 / 10 : ℝ) • dampedWitnessShares + (1 / 10 : ℝ) • dampedWitnessStep) 1 =
            2000 / 677 ∧
          dampedWitness.chart dampedWitnessCharge dampedWitnessShares 0 (0 : Fin 3) =
            50350 / 92177 ∧
          dampedWitness.chart dampedWitnessCharge
              ((9 / 10 : ℝ) • dampedWitnessShares + (1 / 10 : ℝ) • dampedWitnessStep) 0
              (0 : Fin 3) = 2208610950 / 3899563151 := by
  exact ShareEMWitness.damped_round

/-- **E-VI-9 (f)** (VI.9(f); cut arm by clause (C)). For a body
assignment `β` over tokens `T`: a token word outside the language of `s` has an empty string
observation and is not data; the string observations of words `𝐰_1, …, 𝐰_N` in the language,
with weights `ω_i > 0` summing to one, are observation data; and on such data E-VI-9 (b)–(e)
hold as stated: every round from strings is subcritical (a closed share vector with productive
support, priced by its mask), the string fit `Π_i P_m(𝐰_i)^{ω_i}` is the observed fit and never
falls along plain rounds, the fixed points and the share mixtures are as in (d) and (e)(ii), and
when every `𝐰_i` has exactly one derivation one step is the plug-in estimate of those derivations
((e)(i)).

Reading: bodies, the ordered yield and string observations are the library `BodyAssignment`,
`BodyAssignment.yield`, `stringObs`, `InLanguage`, `stringObservation`; `P_m(𝐰)` is `stringProb`
(`cutStringProb` on the cut arm), the mass of `O_𝐰` under the law at the closed share vector `m`.
"The string observations are observation data" is: for words in the language and such weights there
are data whose observations are the `O_{𝐰_i}` with weights `ω_i`; the clauses (b)–(e) are then
stated for every data `d` whose `i`-th observation is the string observation of a word `𝐰_i`
(indexed by the data). (a) and (e)(iii) (the local variant, for every law `q` with finite mean size)
do not read the data and are not restated. The weights are normalised (`Σ ω_i = 1`), the convention
of `ObservationData`. In (e)(i) the corpus of the unique derivations carries the data weights; the
plug-in reads counts up to scale. No finiteness of an observation and no unambiguity of the grammar
is assumed; the E-step is the library posterior mixture, whatever means compute it. Identifiability
of shares from strings fails in general: `witness_divGraph_strings_not_identifiable`. The witness
readings are `witness_treeSkeleton_tree_string_round` and `witness_rigidSelfLoop_string_fixed`. -/
theorem stringObs_emStepAt_theory {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) {T : Type*} (β : G.BodyAssignment T) :
    (∀ w : List T, β.stringObs s w = ∅ ↔ ¬ β.InLanguage s w) ∧
    (∀ (N : ℕ) (w : Fin N → List T) (α : Fin N → ℝ), (∀ i, β.InLanguage s (w i)) →
      (∀ i, 0 < α i) → ∑ i, α i = 1 →
      ∃ (d : G.ObservationData s) (h : d.size = N), ∀ i,
        (d.obs i).carrier = β.stringObs s (w (Fin.cast h i)) ∧ d.weight i = α (Fin.cast h i)) ∧
    ∀ (d : G.ObservationData s) (w : Fin d.size → List T),
      (∀ i, (d.obs i).carrier = β.stringObs s (w i)) →
      (∀ m : G.ProdFun, IsFedAt cut G γ d m →
        IsProbabilityMeasure (d.posteriorMix (repricedMeasureAt cut G γ m s)) ∧
          G.HasFiniteMeanSize (d.posteriorMix (repricedMeasureAt cut G γ m s))) ∧
      (∀ m : G.ProdFun, IsFedAt cut G γ d m → IsFedAt cut G γ d (emStepAt cut G γ m0 d m)) ∧
      (∀ m : G.ProdFun, G.IsShareVector m → IsFedAt cut G γ d m) ∧
      (∀ m : G.ProdFun, IsFedAt cut G γ d m → ∀ k : ℕ,
        (G.cutIf cut).IsGatedClosedShare (emIterateAt cut G γ m0 d m k) ∧
          PricesByMask G cut γ (emIterateAt cut G γ m0 d m k)) ∧
      (∀ m : G.ProdFun, emLikelihoodAt cut G γ d m =
        ∏ i, (cond cut (β.cutStringProb γ m s (w i)) (β.stringProb γ m s (w i))).toReal ^
          d.weight i) ∧
      (∀ m : G.ProdFun, IsFedAt cut G γ d m →
        ∏ i, (cond cut (β.cutStringProb γ m s (w i)) (β.stringProb γ m s (w i))).toReal ^
            d.weight i ≤
          ∏ i, (cond cut (β.cutStringProb γ (emStepAt cut G γ m0 d m) s (w i))
            (β.stringProb γ (emStepAt cut G γ m0 d m) s (w i))).toReal ^ d.weight i) ∧
      (∀ m : G.ProdFun, IsFedAt cut G γ d m → emLikelihoodAt cut G γ d m ≤ 1) ∧
      (∀ m : G.ProdFun, IsFedAt cut G γ d m →
        Monotone (fun k : ℕ => emLikelihoodAt cut G γ d (emIterateAt cut G γ m0 d m k)) ∧
          ∃ ℓ : ℝ, Tendsto (fun k : ℕ => emLikelihoodAt cut G γ d (emIterateAt cut G γ m0 d m k))
            atTop (𝓝 ℓ)) ∧
      (∀ m : G.ProdFun, IsFedAt cut G γ d m →
        (emStepAt cut G γ m0 d m = m ↔
          ((∀ R, 0 < G.ruleMass (emCounts cut G γ d m) R → ∃ k : ℝ, ∀ p : G.Production R,
              emCounts cut G γ d m R p * (G.cutIf cut).prodChargeFun γ
                ((G.cutIf cut).repricedChargedLfp γ m) R p = k * m R p) ∧
            ∀ R, ¬ 0 < G.ruleMass (emCounts cut G γ d m) R → ∀ p : G.Production R,
              m R p = m0 R p))) ∧
      (IsFedAt cut G γ d G.equalShares →
        (emStepAt cut G γ m0 d G.equalShares = G.equalShares ↔
          ((∀ R, 0 < G.ruleMass (emCounts cut G γ d G.equalShares) R → ∀ p q : G.Production R,
              emCounts cut G γ d G.equalShares R p * (G.cutIf cut).prodChargeFun γ
                  ((G.cutIf cut).repricedChargedLfp γ G.equalShares) R p =
                emCounts cut G γ d G.equalShares R q * (G.cutIf cut).prodChargeFun γ
                  ((G.cutIf cut).repricedChargedLfp γ G.equalShares) R q) ∧
            ∀ R, ¬ 0 < G.ruleMass (emCounts cut G γ d G.equalShares) R → ∀ p : G.Production R,
              G.equalShares R p = m0 R p))) ∧
      (∀ m : G.ProdFun, IsFedAt cut G γ d m → ∀ ϑ : ℝ, 0 ≤ ϑ → ϑ ≤ 1 →
        ∀ m' : G.ProdFun, G.IsClosedShare m' →
          ((ϑ < 1 ∨ (G.cutIf cut).IsGatedClosedShare m') →
            (G.cutIf cut).IsGatedClosedShare
                ((1 - ϑ) • emStepAt cut G γ m0 d m + ϑ • m') ∧
              PricesByMask G cut γ ((1 - ϑ) • emStepAt cut G γ m0 d m + ϑ • m')) ∧
          ((ϑ < 1 ∨ IsFedAt cut G γ d m') →
            IsFedAt cut G γ d ((1 - ϑ) • emStepAt cut G γ m0 d m + ϑ • m')) ∧
          (0 < ϑ → (∀ R (p : G.Production R), 0 < m' R p) →
            ∀ R (p : G.Production R), 0 < ((1 - ϑ) • emStepAt cut G γ m0 d m + ϑ • m') R p)) ∧
      (∀ τ : Fin d.size → G.Derivation s, (∀ i, β.stringObs s (w i) = {τ i}) →
        ∀ m : G.ProdFun, IsFedAt cut G γ d m →
          emStepAt cut G γ m0 d m =
            plugInAt cut (⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s) γ m0) := by
  exact ⟨fun _ => Skeleton.BodyAssignment.stringObs_eq_empty_iff β, fun N w α hw hα hsum =>
      Skeleton.exists_observationData_stringObs G β s N w α hw hα hsum, fun d w hd => ⟨fun m
      hm => Skeleton.posteriorMix_isProbabilityMeasure_hasFiniteMeanSize_of_isFed G hadm cut d
      hm, fun m hm => Skeleton.isFed_arm_emStep G hadm cut hm0 d hm, fun m hm =>
      Skeleton.isFed_arm_of_isShareVector G hadm cut d hm, fun m hm k =>
      (Skeleton.isGatedClosedShare_and_pricing_arm_emIterate G hadm cut hm0 d hm k).imp_right
        fun h => ⟨_, h⟩, fun m =>
      Skeleton.arm_emLikelihood_eq_prod_stringProb G cut γ β d w hd m, fun m hm =>
      Skeleton.prod_stringProb_le_arm_emStep G s γ hadm cut m0 hm0 β d w hd hm, fun m hm =>
      Skeleton.arm_emLikelihood_le_one G s γ hadm cut d hm, fun m hm =>
      ⟨Skeleton.monotone_arm_emLikelihood_emIterate G s γ hadm cut m0 hm0 d hm,
      Skeleton.exists_tendsto_arm_emLikelihood_emIterate G s γ hadm cut m0 hm0 d hm⟩, fun m
      hm => Skeleton.arm_emStep_eq_self_iff G s γ hadm cut m0 hm0 d hm, fun hfed =>
      Skeleton.arm_emStep_equalShares_eq_iff G s γ hadm cut m0 hm0 d hfed, fun m hm ϑ h0 h1
      m' hm' => ⟨fun h => (Skeleton.isGatedClosedShare_and_pricing_mix_arm_emStep G s γ hadm
      cut m0 hm0 d hm h0 h1 hm' h).imp_right fun h => ⟨_, h⟩, fun h =>
      Skeleton.isFed_mix_arm_emStep G s γ hadm cut m0 hm0 d hm h0 h1 hm' h, fun hϑ hpos =>
      Skeleton.mix_arm_emStep_pos G s γ hadm cut m0 hm0 d hm h1 hϑ hpos⟩, fun τ hτ m hm =>
      Skeleton.arm_emStep_eq_plugInEstimate_of_stringObs_eq_singleton G s γ hadm cut m0 β d w
      hd τ hτ hm⟩⟩

/-- **E-VI-9 (f), witness reading of (b)** (VI.9(f)). Read with bodies `S → S S | a`
on `S → ⟨S⟩⟨S⟩ | ε`, the string `a` is in the language, its string observation is exactly the
observation of `witness_treeSkeleton_tree_leaf_round` (the derivations that never apply the binary
production: the one-node derivation only), and on data all of whose observations are the string `a`
the step from every fed `m` is `(0, 2)`.

Reading: `treeGrammar` (production `true` is `⟨S⟩⟨S⟩`, `false` is `ε`); the bodies are given by
their words (`β.body true` reads `S S`, `β.body false` reads the token `a`), which fix a body
assignment over any token type `T` and token `a`; the existence of such an assignment is the
first conjunct. The full skeleton at unit charge, as in `witness_treeSkeleton_tree_leaf_round`; `m⁰`
is arbitrary. -/
theorem witness_treeSkeleton_tree_string_round {T : Type*} (a : T) :
    (∃ β : treeGrammar.BodyAssignment T,
      (β.body (R := ()) true).word = [.ref (), .ref ()] ∧
        (β.body (R := ()) false).word = [.token a]) ∧
    ∀ β : treeGrammar.BodyAssignment T,
      (β.body (R := ()) true).word = [.ref (), .ref ()] →
      (β.body (R := ()) false).word = [.token a] →
      β.InLanguage () [a] ∧
        β.stringObs () [a] = {τ | τ.useCount ⟨(), true⟩ = 0} ∧
        ∀ d : treeGrammar.ObservationData (), (∀ i, (d.obs i).carrier = β.stringObs () [a]) →
          ∀ m0 m : treeGrammar.ProdFun, treeGrammar.IsFed treeGrammar.unitCharge d m →
            treeGrammar.emStep treeGrammar.unitCharge m0 d m =
              fun _ p => cond (show Bool from p) 0 2 := by
  exact ShareEMWitness.tree_string_round a

/-- **E-VI-9 (f), witness reading of (d)** (VI.9(f)). Read with bodies `S → S | a` on
`S → ⟨S⟩ | ε`, the string `a` is in the language and its string observation is every derivation
(infinitely many), the observation of `witness_rigidSelfLoop_univ_fixed`; on data all of whose
observations are the string `a`, every strictly positive share vector is fixed.

Reading: `rigidSelfLoop` (production `true` is `⟨S⟩`, `false` is `ε`); the bodies are given by their
words (`β.body true` reads `S`, `β.body false` reads the token `a`) over any token type `T` and
token `a`; the existence of such an assignment is the first conjunct. "Infinitely many" is
`Set.Infinite` of the observation. The full skeleton at unit charge; `m⁰` is arbitrary. -/
theorem witness_rigidSelfLoop_string_fixed {T : Type*} (a : T) :
    (∃ β : rigidSelfLoop.BodyAssignment T,
      (β.body (R := ()) true).word = [.ref ()] ∧ (β.body (R := ()) false).word = [.token a]) ∧
    ∀ β : rigidSelfLoop.BodyAssignment T,
      (β.body (R := ()) true).word = [.ref ()] →
      (β.body (R := ()) false).word = [.token a] →
      β.InLanguage () [a] ∧ β.stringObs () [a] = Set.univ ∧ (β.stringObs () [a]).Infinite ∧
        ∀ d : rigidSelfLoop.ObservationData (), (∀ i, (d.obs i).carrier = β.stringObs () [a]) →
          ∀ m0 m : rigidSelfLoop.ProdFun, rigidSelfLoop.IsShareVector m →
            rigidSelfLoop.emStep rigidSelfLoop.unitCharge m0 d m = m := by
  exact ShareEMWitness.rigidSelfLoop_string_fixed a

open PricedGrammars.ReplicatingDivergenceWitness in
/-- **E-VI-9 (f), shares are not identifiable from strings** (VI.9(f), "in general not
identifiable"). Read with bodies `s → a | a` (two productions with the same one-token body) on
`s → ε | ε`: the string `a` is in the language, every derivation yields it, and it has two
derivations (the grammar is ambiguous). At every positive charge every share vector gives `a`
probability one and every two share vectors give every word the same probability, while distinct
share vectors give distinct derivation laws (E-VI-5). The grammar is a witness grammar only: nothing
is stated about ambiguous grammars in general.

Reading: `ReplicatingDivergenceWitness.divGraph` (one rule, two productions `0`, `1` of `Fin 2`,
no references); both bodies read the token `a` over any token type `T`, and the existence of such
an assignment is the first conjunct. "Ambiguous" is two distinct derivations in the string
observation of `a`. The probability of a word is `BodyAssignment.stringProb` (the full arm; on
this skeleton no reference crosses a component, and one arm suffices for a witness) and the
derivation law of a share vector is `repricedMeasure`, the law `stringProb` measures. No law on
strings is formed or installed. -/
theorem witness_divGraph_strings_not_identifiable {T : Type*} (a : T) :
    (∃ β : divGraph.BodyAssignment T,
      ∀ p, (β.body (R := ()) p).word = [.token a]) ∧
    ∀ β : divGraph.BodyAssignment T,
      (∀ p, (β.body (R := ()) p).word = [.token a]) →
      β.InLanguage () [a] ∧ β.stringObs () [a] = Set.univ ∧
        (∃ τ ∈ β.stringObs () [a], ∃ τ' ∈ β.stringObs () [a], τ ≠ τ') ∧
        ∀ γ : divGraph.ProdFun,
          divGraph.IsPositiveCharge γ →
          ∀ m m' : divGraph.ProdFun,
            divGraph.IsShareVector m →
            divGraph.IsShareVector m' →
            β.stringProb γ m () [a] = 1 ∧
              (∀ w : List T, β.stringProb γ m () w = β.stringProb γ m' () w) ∧
              (m ≠ m' → divGraph.repricedMeasure γ m () ≠
                divGraph.repricedMeasure γ m' ()) := by
  exact StringAmbiguityWitness.strings_not_identifiable a

/-! ### Lexicon and certified decisions under sampling -/

/-- **E-VI-10 (a)** (VI.10(a); cut arm by clause (C)). Let `L` be a rule each of whose productions
emits one token and references no rule, with token charges `u = γ(L, ·) > 0` and counts
`count(t) > 0`, `N_L = Σ_t count(t)`. At shares `m` the output row of `L` is `P(t|L) ∝ m_t/u(t)`. At
any charge the frequencies are reproduced by the plug-in row on `L`,
`m_t = n_L·count(t)·u(t) / Σ_{t'} count(t')·u(t')`, and `Γ̄(L)` is then the expected token charge
under the corpus, `Σ_t count(t)·u(t)/N_L`.

Reading: a token-emitting production is a production of `L` with no reference (`c_p ≡ 0`) whose
charge is the token charge; the counts are any positive reals (corpus counts are an instance). `m`
is any real function on the productions, a share vector or not, and `Γ` any nonnegative fixed point
of the priced skeleton at `(γ, m)`; in the second clause `m` carries that row at `L`; the output is
`pricingOutput`. The proportionality `P(t|L) ∝ m_t/u(t)` is stated as the normalised identity, which
is what "proportional within the rule" says. The token charges are given, not fitted: the statement
calibrates no lexicon. -/
theorem referenceless_pricingOutput_eq_shares_div_charge {V : Type*} [Fintype V] [DecidableEq V] (G
    : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (L : V)
    (hL : ∀ (p : G.Production L) (S : V), G.mult L p S = 0) (count : G.Production L → ℝ)
    (hcount : ∀ p, 0 < count p) :
    (∀ m : G.ProdFun, ∀ Γ : V → ℝ,
      (G.cutIf cut).IsNonnegFixedPoint γ m Γ → ∀ p : G.Production L,
        (G.cutIf cut).pricingOutput γ m Γ L p =
          m L p / γ L p / ∑ q : G.Production L, m L q / γ L q) ∧
    (∀ m : G.ProdFun,
      (∀ p : G.Production L, m L p = G.n L * count p * γ L p / ∑ q, count q * γ L q) →
      ∀ Γ : V → ℝ, (G.cutIf cut).IsNonnegFixedPoint γ m Γ →
        (∀ p : G.Production L,
            (G.cutIf cut).pricingOutput γ m Γ L p = count p / ∑ q, count q) ∧
          Γ L = (∑ q, count q * γ L q) / ∑ q, count q) := by
  exact ⟨fun m Γ hΓ p => cutIf_pricingOutput_of_forall_mult_eq_zero cut hL hΓ p, fun
      m hm Γ hΓ => ⟨fun p => referenceless_pricingOutput_eq_count G cut hL
      (hadm.charge_pos L) count hcount hm hΓ p, referenceless_nonnegFixedPoint_eq_count G cut hL
      (hadm.charge_pos L) count hcount hm hΓ⟩⟩

/-- **E-VI-10 (b)** (VI.10(b)). Zero counts: a token with `count(t) = 0` has frequency
zero, which no strictly positive pricing reproduces; the row of (a) is then the closed share vector
with that token masked, and its re-priced grammar reproduces the frequencies.

Reading: counts are nonnegative with `N_L > 0` and some token of count zero; "no strictly positive
pricing" quantifies over every share vector at the charge in force with any fixed point; the masked
vector is any gated closed share vector whose row at `L` is (a)'s formula — its support at `L` is
exactly the observed tokens — read by its mask (`repricedOutput`). -/
theorem referenceless_not_pricingOutput_eq_count_of_zero {V : Type*} [Fintype V] [DecidableEq V] (G
    : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (L : V)
    (hL : ∀ (p : G.Production L) (S : V), G.mult L p S = 0) (count : G.Production L → ℝ)
    (hcount : ∀ p, 0 ≤ count p) (hN : 0 < ∑ q, count q) (t : G.Production L) (ht : count t = 0) :
    (∀ m : G.ProdFun, G.IsShareVector m → ∀ Γ : V → ℝ,
      (G.cutIf cut).IsNonnegFixedPoint γ m Γ →
      ¬ ∀ p : G.Production L,
        (G.cutIf cut).pricingOutput γ m Γ L p = count p / ∑ q, count q) ∧
    (∀ m : G.ProdFun, (G.cutIf cut).IsGatedClosedShare m →
      (∀ p : G.Production L, m L p = G.n L * count p * γ L p / ∑ q, count q * γ L q) →
      (∀ p : G.Production L, p ∈ G.supportMask m L ↔ 0 < count p) ∧
        ∀ p : G.Production L,
          (G.cutIf cut).repricedOutput γ m L p = count p / ∑ q, count q) := by
  exact ⟨fun m hm Γ hΓ => not_forall_pricingOutput_eq_count_div_sum G s hadm cut count t ht hm
      hΓ, fun m hm hrow => ⟨fun p => referenceless_mem_supportMask_iff G (hadm.charge_pos L)
      count hcount hN hrow p, fun p => referenceless_repricedOutput_eq_count G s hadm cut hL count
      hcount hN hm hrow p⟩⟩

/-- **E-VI-11** (VI.11). The visit-level box: under either protocol — complete parses of `Q^env`
under its termination hypothesis, or the capped protocol with no hypothesis on `Q^env` — with
probability `≥ 1 − δ_conf`, simultaneously for every visited rule `R` and every production `p`,
`|cnt(p)/cnt(R) − Q^env(p|R)| ≤ rad_R`, uniformly in the data-dependent `cnt(R)`.

Reading: the environment enters as an i.i.d. stream of production draws with row law `Q^env`
(`hlaw`), which is what "an external generator of `Q^env` driven expansion by expansion" is; the
complete-parse protocol reads `N` complete derivations generated by that stream (`StreamGenerated` —
a batch of complete derivations exists only if the generation terminates, which is that protocol's
hypothesis), the capped protocol reads any trace with no rejection and in order (`NoRejection`,
`InOrder`; non-anticipation is carried by reading the trace's draws off the same stream). `rad_R` is
the telescoped radius `radiusTel n_tot δ (cnt(R))`, and the bound holds uniformly in the
data-dependent `cnt(R)` because the radius is evaluated at the observed visit count. No charge
enters the statement; the box is the event that VI.12 and VI.13 start from. -/
theorem protocolBox_measure_deviation_le_both {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V) (s : V)
    [∀ R : V, MeasurableSpace (G.Production R)] [∀ R : V, MeasurableSingletonClass (G.Production R)]
    [∀ R : V, DecidableEq (G.Production R)] [Nonempty ((R : V) × G.Production R)]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ∀ R : V, ℕ → Ω → G.Production R) (Q : G.ProdFun)
    (hind : iIndepFun (fun (rk : (_ : V) × ℕ) ω => Y rk.1 rk.2 ω) P)
    (hmeas : ∀ R k, Measurable (Y R k))
    (hlaw : ∀ R k p, P.real {ω | Y R k ω = p} = Q R p)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (∀ (N : ℕ) (w : Ω → Fin N → G.Derivation s),
      (∀ ω, TreeSampleBox.StreamGenerated G (fun R k => Y R k ω) (w ω)) →
      P {ω | ∃ R p, 0 < TreeSampleBox.batchVisits G (w ω) R ∧
          ConfidenceBox.radiusTel (PrefixDeviation.numParameters V G.Production) δ
              (TreeSampleBox.batchVisits G (w ω) R) <
            |TreeSampleBox.empFreq G (w ω) R p - Q R p|} ≤ ENNReal.ofReal δ) ∧
    (∀ T : Ω → CappedSampler.Trace V, (∀ ω, CappedSampler.NoRejection (T ω)) →
      (∀ ω, CappedSampler.InOrder (T ω)) →
      P {ω | ∃ R p, 0 < CappedSampler.visits (T ω) R ∧
          ConfidenceBox.radiusTel (PrefixDeviation.numParameters V G.Production) δ
              (CappedSampler.visits (T ω) R) <
            |CappedSampler.empFreq (PrefixDeviation.streamAt Y ω) (T ω) R p - Q R p|} ≤
        ENNReal.ofReal δ) := by
  exact ProtocolBox.measure_deviation_le_both G s P Y Q hind hmeas hlaw δ hδ0 hδ1


/-- **E-VI-11, the capped likelihood** (VI.11). Under the capped protocol, for a batch in which no
draw is rejected, the product of the probabilities of the draws is `Π_{(R,p)} P(p|R)^{cnt(p)}`, with
no correction for truncated derivations: the likelihood reads the counts alone.

Reading: `Y` is the draw stream of each rule, `T` the trace, `NoRejection T` that every consumed
draw is kept; `cnt(p)` is `CappedSampler.count Y T R p`; `P` is any assignment of reals to the
productions. -/
theorem capped_prod_draw_eq_prod_pow_count {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) [∀ R : V, DecidableEq (G.Production R)] (P : G.ProdFun)
    (T : CappedSampler.Trace V) (hkeep : CappedSampler.NoRejection T)
    (Y : ∀ R : V, ℕ → G.Production R) :
    ∏ t ∈ Finset.range T.length,
        P (CappedSampler.draw Y T t).1 (CappedSampler.draw Y T t).2 =
      ∏ q : (R : V) × G.Production R, P q.1 q.2 ^ CappedSampler.count Y T q.1 q.2 := by
  exact CappedTransfer.prod_draw_eq_prod_pow_count hkeep Y (fun q => P q.1 q.2) le_rfl

/-- **E-VI-11, the log-likelihood is greatest at its frequency rows** (VI.11). At any visit
numbers `v` and frequency rows `P̂`, among probability rows `P` with `P(p|R) ≠ 0` wherever
`P̂(p|R) ≠ 0`, the log-likelihood `Σ_R v(R) Σ_p P̂(p|R) ln P(p|R)` is greatest at `P = P̂`.

Reading: `CappedTransfer.logLik v P̂ P` is that sum; `ln 0` reads `0`, which the support condition
keeps out. -/
theorem capped_logLik_le {V : Type*} [Fintype V] (G : Skeleton V) (v : V → ℕ)
    (Phat P : G.ProdFun) (hhat : ∀ R, ConfidenceBox.IsRow (Phat R))
    (hrow : ∀ R, ConfidenceBox.IsRow (P R))
    (hsupp : ∀ (R : V) (p : G.Production R), Phat R p ≠ 0 → P R p ≠ 0) :
    CappedTransfer.logLik v Phat P ≤ CappedTransfer.logLik v Phat Phat := by
  exact CappedTransfer.logLik_le v hhat hrow hsupp

/-- **E-VI-12** (VI.12). Corner transfer, in expected
charges and shares. On the box event: `M_dn ≤ M_{Q^env} ≤ M_up` and `Φ^dn ≤ Φ_{Q^env} ≤ Φ^up`
pointwise, the upper corner an attained maximum over the box row (the lower corner's attainment is
`expectedChargeCornerDn_attained`), and each entry of `M_up` (of `M_dn`) at a rule carrying a
production an attained maximum (minimum) over the box row; `Φ^up`, `Φ^dn` are monotone; for a
subcritical `Q^env`, `(Φ^dn)^k(0) ≤ Γ̄^γ_{Q^env}` for every `k`, and `Γ̄^γ_{Q^env} ≤ u` for every `u
≥ 0` with `Φ^up(u) ≤ u`; the interval propagation of the share map over the box and the bracket
encloses `χ_γ^{-1}(Q^env)`; and when the box admits a supercritical law no such `u` exists, so the
layer abstains.

Reading: the box event is `RowsInBox P̂ h Q^env` with empirical rows `P̂` and radii `h ≥ 0`; `Φ^up`,
`Φ^dn` are `expectedChargeCornerUp`, `expectedChargeCornerDn` and `Φ_{Q^env}` is `expectedChargeOp`,
all on the priced skeleton (on the cut arm, on `G_cut`, clause (C2)); `Γ̄^γ_{Q^env}` is
`expectedCharge`; the enclosure is `shareEnclosureDn`/`shareEnclosureUp` over the bracket
`[(Φ^dn)^k(0), u]`. "Each an exact knapsack vertex per row" is stated as attainment: the upper
corner value is realised by some row of the box and dominates every row of the box (the lower
corner, realised and below every row, is `expectedChargeCornerDn_attained`); that a vertex of the
box realises each is `expectedChargeCorner_attained_at_vertices`. The
same reading covers the corner matrices: at every rule `R` and every rule `S`, `M_up[R,S]`
(`cornerUp`) is realised by some row of the box and dominates `Σ_p q_p c_p(S)` over every row `q` of
the box, and `M_dn[R,S]` (`cornerDn`) is realised and lies below every row. "The layer abstains"
means that no margin is certified. -/
theorem expectedChargeCorner_transfer_of_rowsInBox {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (Phat : G.ProdFun) (h : V → ℝ)
    (hrow : ∀ R, ConfidenceBox.IsRow (Phat R)) (hh : ∀ R, 0 ≤ h R)
    (hbox : G.RowsInBox Phat h Q) :
    (∀ R S, CornerTransfer.cornerDn G Phat h R S ≤ G.meanMatrix Q R S ∧
      G.meanMatrix Q R S ≤ CornerTransfer.cornerUp G Phat h R S) ∧
    (∀ (x : V → ℝ) (R : V),
      (G.cutIf cut).expectedChargeCornerDn γ Phat h x R
          ≤ (G.cutIf cut).expectedChargeOp γ Q x R ∧
        (G.cutIf cut).expectedChargeOp γ Q x R ≤
          (G.cutIf cut).expectedChargeCornerUp γ Phat h x R) ∧
    (∀ (x : V → ℝ) (R : V),
      (∃ q : G.Production R → ℝ, ConfidenceBox.IsRow q ∧ q ∈ ConfidenceBox.box (Phat R) (h R) ∧
        (G.cutIf cut).expectedChargeCornerUp γ Phat h x R =
          ∑ p : G.Production R, q p * (G.cutIf cut).prodChargeFun γ x R p) ∧
      (∀ q : G.Production R → ℝ, q ∈ ConfidenceBox.box (Phat R) (h R) →
        ∑ p : G.Production R, q p * (G.cutIf cut).prodChargeFun γ x R p ≤
          (G.cutIf cut).expectedChargeCornerUp γ Phat h x R)) ∧
    (∀ R S : V,
      ((∃ q : G.Production R → ℝ, ConfidenceBox.IsRow q ∧ q ∈ ConfidenceBox.box (Phat R) (h R) ∧
          CornerTransfer.cornerUp G Phat h R S = ∑ p : G.Production R, q p * (G.mult R p S : ℝ)) ∧
        ∀ q : G.Production R → ℝ, q ∈ ConfidenceBox.box (Phat R) (h R) →
          ∑ p : G.Production R, q p * (G.mult R p S : ℝ) ≤ CornerTransfer.cornerUp G Phat h R S) ∧
      ((∃ q : G.Production R → ℝ, ConfidenceBox.IsRow q ∧ q ∈ ConfidenceBox.box (Phat R) (h R) ∧
          CornerTransfer.cornerDn G Phat h R S = ∑ p : G.Production R, q p * (G.mult R p S : ℝ)) ∧
        ∀ q : G.Production R → ℝ, q ∈ ConfidenceBox.box (Phat R) (h R) →
          CornerTransfer.cornerDn G Phat h R S ≤ ∑ p : G.Production R, q p * (G.mult R p S : ℝ))) ∧
    (∀ x y : V → ℝ, (∀ R, x R ≤ y R) → ∀ R,
      (G.cutIf cut).expectedChargeCornerUp γ Phat h x R ≤
          (G.cutIf cut).expectedChargeCornerUp γ Phat h y R ∧
        (G.cutIf cut).expectedChargeCornerDn γ Phat h x R ≤
          (G.cutIf cut).expectedChargeCornerDn γ Phat h y R) ∧
    (G.IsSubcriticalLaw Q → ∀ (k : ℕ) (R : V),
      ((G.cutIf cut).expectedChargeCornerDn γ Phat h)^[k] 0 R ≤
        (G.cutIf cut).expectedCharge γ Q R) ∧
    (∀ u : V → ℝ, (∀ R, 0 ≤ u R) →
      (∀ R, (G.cutIf cut).expectedChargeCornerUp γ Phat h u R ≤ u R) →
      (∀ R, (G.cutIf cut).expectedCharge γ Q R ≤ u R) ∧
        ∀ (k : ℕ) (R : V) (p : G.Production R),
          (G.cutIf cut).shareEnclosureDn γ Phat h
              (((G.cutIf cut).expectedChargeCornerDn γ Phat h)^[k] 0) u R p ≤
            (G.cutIf cut).chartInv γ Q R p ∧
          (G.cutIf cut).chartInv γ Q R p ≤
            (G.cutIf cut).shareEnclosureUp γ Phat h
              (((G.cutIf cut).expectedChargeCornerDn γ Phat h)^[k] 0) u R p) ∧
    (∀ Q' : G.ProdFun, G.IsProperLaw Q' → G.RowsInBox Phat h Q' →
      1 < spectralRadius ℂ ((G.meanMatrix Q').map Complex.ofReal) →
      ¬ ∃ u : V → ℝ, (∀ R, 0 ≤ u R) ∧
        ∀ R, (G.cutIf cut).expectedChargeCornerUp γ Phat h u R ≤ u R) := by
  exact (fun t => ⟨t.1, t.2.1, t.2.2.1,
    fun R S => CornerTransfer.cornerMatrix_attained G Phat h hrow hh R S, t.2.2.2⟩)
    (CertifiedDecisions.expectedChargeCorner_transfer G s γ hadm cut Q hQ Phat h
      hrow hh hbox)

/-- **E-VI-12′, attainment of the lower corner on the box** (VI.12′). Corner transfer, attainment
of the lower corner: at every rule `R` and every point `x`, the lower corner
operator `Φ^dn(x)(R)` is realised by some row of the box `𝔹_R` and lies at or below `Σ_p
q_p·γ_x(p)`, the production charges at `x` averaged under each row `q` of the box — the dual of
`expectedChargeCorner_transfer_of_rowsInBox`'s attainment of `Φ^up`.

Reading: `Φ^dn` is `expectedChargeCornerDn` on the priced skeleton (on the cut arm, on `G_cut`,
clause (C2)); the box at `R` is `ConfidenceBox.box (P̂ R) (h R)` around the empirical row `P̂ R` (a
row at every rule, `hrow`) at radius `h R ≥ 0`; `γ_x(p)` is `prodChargeFun`. "Each an exact knapsack
vertex per row" is stated as attainment, as in `expectedChargeCorner_transfer_of_rowsInBox`; that a
vertex of the box attains it is `expectedChargeCorner_attained_at_vertices`.

Widened: attainment is a fact about the box and the objective alone, so neither the environment
`Q^env` nor the box event is mentioned, and `γ` is any production function (the grammar need not be
admissible). -/
theorem expectedChargeCornerDn_attained {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (γ : G.ProdFun) (cut : Bool) (Phat : G.ProdFun) (h : V → ℝ)
    (hrow : ∀ R, ConfidenceBox.IsRow (Phat R)) (hh : ∀ R, 0 ≤ h R) :
    ∀ (x : V → ℝ) (R : V),
      (∃ q : G.Production R → ℝ, ConfidenceBox.IsRow q ∧ q ∈ ConfidenceBox.box (Phat R) (h R) ∧
        (G.cutIf cut).expectedChargeCornerDn γ Phat h x R =
          ∑ p : G.Production R, q p * (G.cutIf cut).prodChargeFun γ x R p) ∧
      (∀ q : G.Production R → ℝ, q ∈ ConfidenceBox.box (Phat R) (h R) →
        (G.cutIf cut).expectedChargeCornerDn γ Phat h x R ≤
          ∑ p : G.Production R, q p * (G.cutIf cut).prodChargeFun γ x R p) := by
  exact fun x R => CertifiedDecisions.expectedChargeCornerDn_attained G γ cut Phat h
    hrow hh x R

/-- **E-VI-12, the corners are attained at vertices of the box** (VI.12; cut arm by (C2)). At every
state `x` and every rule `R`, some vertex of the box `𝔹_R` attains `Φ^up(x)(R)` and some vertex
attains `Φ^dn(x)(R)`; at every pair of rules `R, S`, some vertex attains `M_up[R, S]` and some
vertex attains `M_dn[R, S]`.

Reading: a vertex is an extreme point of the box, a polytope of probability rows; the empirical row
is a probability row and the radius is nonnegative, so the box is nonempty. Neither an environment
law nor the box event is read. -/
theorem expectedChargeCorner_attained_at_vertices {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (γ : G.ProdFun) (cut : Bool) (Phat : G.ProdFun) (h : V → ℝ)
    (hrow : ∀ R, ConfidenceBox.IsRow (Phat R)) (hh : ∀ R, 0 ≤ h R) :
    (∀ (x : V → ℝ) (R : V),
      (∃ q ∈ (ConfidenceBox.box (Phat R) (h R)).extremePoints ℝ,
        (G.cutIf cut).expectedChargeCornerUp γ Phat h x R =
          ∑ p : G.Production R, q p * (G.cutIf cut).prodChargeFun γ x R p) ∧
      ∃ q ∈ (ConfidenceBox.box (Phat R) (h R)).extremePoints ℝ,
        (G.cutIf cut).expectedChargeCornerDn γ Phat h x R =
          ∑ p : G.Production R, q p * (G.cutIf cut).prodChargeFun γ x R p) ∧
    ∀ R S : V,
      (∃ q ∈ (ConfidenceBox.box (Phat R) (h R)).extremePoints ℝ,
        CornerTransfer.cornerUp G Phat h R S =
          ∑ p : G.Production R, q p * (G.mult R p S : ℝ)) ∧
      ∃ q ∈ (ConfidenceBox.box (Phat R) (h R)).extremePoints ℝ,
        CornerTransfer.cornerDn G Phat h R S =
          ∑ p : G.Production R, q p * (G.mult R p S : ℝ) := by
  exact ⟨fun x R => Dinkelbach.exists_extremePoints_box (hrow R) (hh R)
      fun p => (G.cutIf cut).prodChargeFun γ x R p,
    fun R S => Dinkelbach.exists_extremePoints_box (hrow R) (hh R)
      fun p => (G.mult R p S : ℝ)⟩

/-- **E-VI-12, the vertices are threshold rows** (VI.12; cut arm by (C2)). List the `n_R`
productions of a rule `R`. If the list has nondecreasing charges `γ_x(p)`, then `Φ^dn(x)(R)` is
attained at a row of the box that takes the upper bounds before a position of the list and the lower
bounds after it, and `Φ^up(x)(R)` at a row that takes the lower bounds before a position and the
upper bounds after it. If a production `p` stands first and the others follow by nondecreasing
charge, then its share `𝔪_x[q]_p` is largest over the box at a row of the first kind and smallest at
one of the second.

Reading: the list is a bijection `e` from `Fin (n + 1)` to the productions, so `n + 1 = n_R`; the
bounds are `boxLo = max(P̂ − h, 0)` and `boxHi = min(P̂ + h, 1)`. The entry at the position itself
is what is left of the row sum `1`, so for each production and each kind there are at most `n_R`
rows to compare (`thresholdRows_ncard_le`). The shares are `rowShareAt` at a fixed state `x`, and
their clause asks positive charges there. -/
theorem expectedChargeCorner_attained_at_threshold_rows {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (γ : G.ProdFun) (cut : Bool) (Phat : G.ProdFun) (h : V → ℝ)
    (hrow : ∀ R, ConfidenceBox.IsRow (Phat R)) (hh : ∀ R, 0 ≤ h R) (x : V → ℝ) (R : V) (n : ℕ)
    (e : Fin (n + 1) ≃ G.Production R) :
    ((∀ i j, i ≤ j → (G.cutIf cut).prodChargeFun γ x R (e i) ≤
        (G.cutIf cut).prodChargeFun γ x R (e j)) →
      (∃ j, ∃ q ∈ ConfidenceBox.box (Phat R) (h R),
        (∀ i, i < j → q (e i) = ConfidenceBox.boxHi (Phat R) (h R) (e i)) ∧
        (∀ i, j < i → q (e i) = ConfidenceBox.boxLo (Phat R) (h R) (e i)) ∧
        (G.cutIf cut).expectedChargeCornerDn γ Phat h x R =
          ∑ p : G.Production R, q p * (G.cutIf cut).prodChargeFun γ x R p) ∧
      ∃ j, ∃ q ∈ ConfidenceBox.box (Phat R) (h R),
        (∀ i, i < j → q (e i) = ConfidenceBox.boxLo (Phat R) (h R) (e i)) ∧
        (∀ i, j < i → q (e i) = ConfidenceBox.boxHi (Phat R) (h R) (e i)) ∧
        (G.cutIf cut).expectedChargeCornerUp γ Phat h x R =
          ∑ p : G.Production R, q p * (G.cutIf cut).prodChargeFun γ x R p) ∧
    ((∀ p : G.Production R, 0 < (G.cutIf cut).prodChargeFun γ x R p) →
      (∀ i j, 0 < i → i ≤ j → (G.cutIf cut).prodChargeFun γ x R (e i) ≤
        (G.cutIf cut).prodChargeFun γ x R (e j)) →
      (∃ j, ∃ q ∈ ConfidenceBox.box (Phat R) (h R),
        (∀ i, i < j → q (e i) = ConfidenceBox.boxHi (Phat R) (h R) (e i)) ∧
        (∀ i, j < i → q (e i) = ConfidenceBox.boxLo (Phat R) (h R) (e i)) ∧
        ∀ q' ∈ ConfidenceBox.box (Phat R) (h R), (G.cutIf cut).rowShareAt γ x R q' (e 0) ≤
          (G.cutIf cut).rowShareAt γ x R q (e 0)) ∧
      ∃ j, ∃ q ∈ ConfidenceBox.box (Phat R) (h R),
        (∀ i, i < j → q (e i) = ConfidenceBox.boxLo (Phat R) (h R) (e i)) ∧
        (∀ i, j < i → q (e i) = ConfidenceBox.boxHi (Phat R) (h R) (e i)) ∧
        ∀ q' ∈ ConfidenceBox.box (Phat R) (h R), (G.cutIf cut).rowShareAt γ x R q (e 0) ≤
          (G.cutIf cut).rowShareAt γ x R q' (e 0)) := by
  exact CertifiedDecisions.expectedChargeCorner_threshold G γ cut Phat h hrow hh x R e

/-- **E-VI-12, a list of the `n_R` productions has at most `n_R` threshold rows of each kind**
(VI.12). Along any list of the productions of `R`, at most `n_R` probability rows take the upper
bounds of the box before some position and the lower bounds after it, and at most `n_R` take the
lower bounds before a position and the upper bounds after it. With
`expectedChargeCorner_attained_at_threshold_rows`, a corner, or an extreme share of a production, is
found by comparing at most `n_R` rows.

Reading: the list is a bijection `e` from `Fin (n_R)` to the productions; the count is the
cardinality of a set of rows, which is finite. The box itself is not asked, so the count holds for
the rows of the box too. -/
theorem thresholdRows_ncard_le {V : Type*} [Fintype V] (G : Skeleton V)
    (Phat : G.ProdFun) (h : V → ℝ) (R : V) (e : Fin (G.n R) ≃ G.Production R) :
    ({q : G.Production R → ℝ | ConfidenceBox.IsRow q ∧ ∃ j,
        (∀ i, i < j → q (e i) = ConfidenceBox.boxHi (Phat R) (h R) (e i)) ∧
        ∀ i, j < i → q (e i) = ConfidenceBox.boxLo (Phat R) (h R) (e i)}.Finite ∧
      {q : G.Production R → ℝ | ConfidenceBox.IsRow q ∧ ∃ j,
        (∀ i, i < j → q (e i) = ConfidenceBox.boxHi (Phat R) (h R) (e i)) ∧
        ∀ i, j < i → q (e i) = ConfidenceBox.boxLo (Phat R) (h R) (e i)}.ncard ≤ G.n R) ∧
    {q : G.Production R → ℝ | ConfidenceBox.IsRow q ∧ ∃ j,
        (∀ i, i < j → q (e i) = ConfidenceBox.boxLo (Phat R) (h R) (e i)) ∧
        ∀ i, j < i → q (e i) = ConfidenceBox.boxHi (Phat R) (h R) (e i)}.Finite ∧
      {q : G.Production R → ℝ | ConfidenceBox.IsRow q ∧ ∃ j,
        (∀ i, i < j → q (e i) = ConfidenceBox.boxLo (Phat R) (h R) (e i)) ∧
        ∀ i, j < i → q (e i) = ConfidenceBox.boxHi (Phat R) (h R) (e i)}.ncard ≤ G.n R := by
  exact ⟨Dinkelbach.finite_threshold_rows_ncard_le e _ _,
    Dinkelbach.finite_threshold_rows_ncard_le e _ _⟩

/-- **E-VI-13 (i)** (VI.13(i); cut arm by (C2)). On the box event, at every charge: a vector `u > 0`
with `Φ^up(u) ≤ u` (checked with outward-rounded radii) certifies that `Q^env` is subcritical with
`Γ̄^γ_{Q^env} ≤ u` and `ρ(M_{Q^env}) ≤ 1 − γ_min/max_R u(R)`; `Q^env` then enters as `χ_γ⁻¹(Q^env)`,
enclosed by the share enclosure over the box and the bracket `[(Φ^dn)^k(0), u]`. The matrix arm
`M_up u ≤ g u` certifies `ρ(M_{Q^env}) ≤ g` at every real `g`; at `g < 1` it shows `Q^env`
subcritical.

Reading: the environment `Q^env` is a proper law on `G`; the box event is `RowsInBox P̂ h Q^env`
with empirical rows `P̂` (rows at every rule) and radii `h ≥ 0`. "Outward-rounded radii" are radii
`h' ≥ h`: the certificates are checked at `h'` (exact inequalities, no rounding model). That the law
enters exactly as `χ_γ⁻¹(Q^env)` is I.27; what is stated here is the enclosure of `χ_γ⁻¹(Q^env)`
(VI.12). On the cut arm `Γ̄`, `Φ^up`, `Φ^dn` and the chart's read-off are those of `G_cut`; the
radius is read on `G`. -/
theorem expectedChargeMargin_certificate {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s
    : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (Phat : G.ProdFun) (h h' u : V → ℝ)
    (hrow : ∀ R, ConfidenceBox.IsRow (Phat R)) (hh : ∀ R, 0 ≤ h R)
    (hround : ∀ R, h R ≤ h' R) (hbox : G.RowsInBox Phat h Q) :
    ((G.cutIf cut).IsExpectedChargeMargin γ Phat h' u →
      G.IsSubcriticalLaw Q ∧
      (∀ R, (G.cutIf cut).expectedCharge γ Q R ≤ u R) ∧
      (∀ cmin umax : ℝ, (∀ R (p : G.Production R), cmin ≤ γ R p) → (∀ R, u R ≤ umax) →
        spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) ≤ ENNReal.ofReal (1 - cmin / umax)) ∧
      (∀ (k : ℕ) (R : V) (p : G.Production R),
        (G.cutIf cut).shareEnclosureDn γ Phat h'
            (((G.cutIf cut).expectedChargeCornerDn γ Phat h')^[k] 0) u R p ≤
          (G.cutIf cut).chartInv γ Q R p ∧
        (G.cutIf cut).chartInv γ Q R p ≤
          (G.cutIf cut).shareEnclosureUp γ Phat h'
            (((G.cutIf cut).expectedChargeCornerDn γ Phat h')^[k] 0) u R p)) ∧
    (∀ g : ℝ, (∀ R, 0 < u R) →
      (∀ R, (CornerTransfer.cornerUp G Phat h' *ᵥ u) R ≤ g * u R) →
      spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) ≤ ENNReal.ofReal g) := by
  exact CertifiedDecisions.expectedChargeMargin_certificate G s γ hadm cut Q hQ Phat h h' u
      hrow hh hround
      hbox

open DerivationLaw CriticalPair ConditionedWitness BranchOrHaltReadingsWitness TreeSampleBox in
/-- **E-VI-13 (i), witness: off the box event the margin can certify a supercritical law**
(VI.13(i)). On `S → ⟨S⟩⟨S⟩ | a`, admissible at every positive charge, at the proper strictly
positive law `(3/5, 2/5)`: the mean matrix has spectral radius `6/5`, so the law is not subcritical;
a batch of `N` derivations that are all `a` has probability `(2/5)^N`, and at every large `N` the
empirical row and the telescoped radii carry a margin of the expected charge at the unit charge,
while the law lies outside the batch's box.

Reading: `CriticalPair.branchOrHalt`, the law `ConditionedWitness.importLaw`; the batch is
`haltBatch N`, its probability the product of the derivations'; the radii are `radiusTel` at the
batch's visit count, at every `ntot ≥ 1` and `δ ∈ (0, 1]`; the margin is
`IsExpectedChargeMargin`. -/
theorem witness_branchOrHalt_exists_margin_of_haltBatch :
    (∀ γ : branchOrHalt.ProdFun, branchOrHalt.IsPositiveCharge γ →
      branchOrHalt.IsAdmissibleGrammar () γ) ∧
    branchOrHalt.IsProperLaw importLaw ∧ branchOrHalt.IsPositiveLaw importLaw ∧
    Matrix.realRadius (branchOrHalt.meanMatrix importLaw) = 6 / 5 ∧
    ∀ ntot δ : ℝ, 1 ≤ ntot → 0 < δ → δ ≤ 1 →
      ¬ branchOrHalt.IsSubcriticalLaw importLaw ∧
        (∀ N, ∏ i, (haltBatch N i).prob importLaw = (2 / 5) ^ N) ∧
        ∀ᶠ N in atTop,
          (∃ u, branchOrHalt.IsExpectedChargeMargin branchOrHalt.unitCharge
            (empFreq branchOrHalt (haltBatch N))
            (fun R => ConfidenceBox.radiusTel ntot δ
              (batchVisits branchOrHalt (haltBatch N) R)) u) ∧
          ¬ branchOrHalt.RowsInBox (empFreq branchOrHalt (haltBatch N))
            (fun R => ConfidenceBox.radiusTel ntot δ
              (batchVisits branchOrHalt (haltBatch N) R)) importLaw := by
  exact ⟨fun _ hγ =>
      ⟨fun _ => CountFlow.UsedReaches.refl, branchOrHalt_productive, hγ.isActiveCharge ()⟩,
    isProperLaw_importLaw, isPositiveLaw_importLaw,
    NaturalDomainWitness.supercritical_interior_witness.2.2.1,
    fun _ _ hn hδ hδ1 => exists_margin_of_haltBatch hn hδ hδ1⟩

/-- **E-VI-13 (ii)** (VI.13(ii)). Flag (capped protocol): on the box event, `u ≥ 0`, not zero, and a
rational `g > 1` with `M_dn u ≥ g u` certify `ρ(M_{Q^env}) > 1`; the environment then has no share
vector at any charge (I.27(e)) and fails to terminate with positive probability from every rule `R`
with `u(R) > 0` and from every rule that reaches such a rule through productions of positive
probability. Such an environment is refused.

Reading: "no share vector at any charge" is: no share vector at any positive charge prices to
`Q^env`, on either arm; this is why the environment is refused, and the refusal itself is not a
clause. "Fails to terminate with positive probability" is extinction probability `q_R < 1`
(`extinctionVector`); "reaches through productions of positive probability" is
`CountFlow.UsedReaches` along the productions of positive `Q^env`, which holds of a rule and itself,
so the rules with `u(R) > 0` are among them. The flag vector `u` may vanish: at a rule that
references none the row of `M_dn` is zero and `u` is zero there. `Q^env` need not be strictly
positive. The false-positive clause is `certifiedDecisions_flag_falsePositive_le`. -/
theorem certifiedDecisions_flag_certificate {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (Phat : G.ProdFun) (h u : V → ℝ) (hrow : ∀ R, ConfidenceBox.IsRow (Phat R))
    (hh : ∀ R, 0 ≤ h R) (hbox : G.RowsInBox Phat h Q) (hu : ∀ R, 0 ≤ u R)
    (hu0 : u ≠ 0) (g : ℚ) (hg : 1 < g)
    (hflag : ∀ R, (g : ℝ) * u R ≤ (CornerTransfer.cornerDn G Phat h *ᵥ u) R) :
    1 < spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) ∧
    (∀ (cut : Bool) (γ' m : G.ProdFun), G.IsPositiveCharge γ' → G.IsShareVector m →
      G.drawnChart cut γ' m ≠ Q) ∧
    ∀ R T, CountFlow.UsedReaches G (fun A p => 0 < Q A p) R T → 0 < u T →
      G.extinctionVector Q R < 1 := by
  exact CertifiedDecisions.flag_certificate G s γ hadm Q hQ Phat h u hrow hh hbox
    hu hu0 g hg hflag

/-- **E-VI-13 (ii), false positives** (VI.13(ii)). The flag test has false-positive
probability `≤ δ_conf` uniformly over every environment with `ρ ≤ 1`, at every sample size.

Reading: the data enter as random empirical rows `P̂(ω)` and radii `h(ω) ≥ 0` whose box event
fails with probability at most `δ_conf` (the visit-level box VI.11, which holds uniformly in `Q^env`
and in the number of derivations `N` under either protocol); the flag fires at `ω` when some
`u ≥ 0`, not zero, and rational `g > 1` have `M_dn u ≥ g u`.

Widened: `P` is any measure, of mass one or not; the bound is on its values. -/
theorem certifiedDecisions_flag_falsePositive_le {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (hρ : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Phat : Ω → G.ProdFun) (h : Ω → V → ℝ)
    (hrow : ∀ ω R, ConfidenceBox.IsRow (Phat ω R)) (hh : ∀ ω R, 0 ≤ h ω R)
    (δ : ℝ) (hbox : P {ω | ¬ G.RowsInBox (Phat ω) (h ω) Q} ≤ ENNReal.ofReal δ) :
    P {ω | ∃ (u : V → ℝ) (g : ℚ), (∀ R, 0 ≤ u R) ∧ u ≠ 0 ∧ 1 < g ∧
      ∀ R, (g : ℝ) * u R ≤ (CornerTransfer.cornerDn G (Phat ω) (h ω) *ᵥ u) R} ≤
      ENNReal.ofReal δ := by
  exact CertifiedDecisions.flag_falsePositive_le G s γ hadm Q hQ hρ P Phat h
    hrow hh δ hbox

/-- **E-VI-13 (iii)** (VI.13(iii)). Abstention: the margin and flag arms are exclusive
(when neither fires the layer abstains), and the band closes as the radii shrink, with no rate.

Reading: exclusivity is stated for both margin arms (margin; matrix arm `g < 1`) against the flag
(`u' ≥ 0`, not zero, and `g' > 1`), on a common box. "As `min_R cnt(R) → ∞`" is read as radii
tending to zero at every rule (the radii shrink with the visits, E-VI-13 (iv)), for empirical rows
that may move with the data; the band is `ρ(M_up) − ρ(M_dn)`, and it closes by the continuity of the
spectral radius (`continuous_spectralRadius_real_and_realRadius`). "The layer abstains" names the
third outcome. -/
theorem certifiedDecisions_decision_exclusive_and_band {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) :
    (∀ (Phat : G.ProdFun) (h : V → ℝ), (∀ R, ConfidenceBox.IsRow (Phat R)) →
      (∀ R, 0 ≤ h R) → ∀ (u u' : V → ℝ) (g g' : ℝ),
        (∀ R, 0 ≤ u' R) → u' ≠ 0 → 1 < g' →
        (∀ R, g' * u' R ≤ (CornerTransfer.cornerDn G Phat h *ᵥ u') R) →
        ¬ (G.cutIf cut).IsExpectedChargeMargin γ Phat h u ∧
        ¬ ((∀ R, 0 < u R) ∧ g < 1 ∧ ∀ R, (CornerTransfer.cornerUp G Phat h *ᵥ u) R ≤ g * u R)) ∧
    (∀ (Phat : ℕ → G.ProdFun) (hs : ℕ → V → ℝ),
      (∀ n R, ConfidenceBox.IsRow (Phat n R)) → (∀ n R, 0 ≤ hs n R) →
      (∀ R, Tendsto (fun n => hs n R) atTop (𝓝 0)) →
      Tendsto (fun n => Matrix.realRadius (CornerTransfer.cornerUp G (Phat n) (hs n)) -
          Matrix.realRadius (CornerTransfer.cornerDn G (Phat n) (hs n))) atTop (𝓝 0)) := by
  exact CertifiedDecisions.decision_exclusive_and_band G s γ hadm cut

/-- **E-VI-13 (iv)** (VI.13(iv)). Sizing: the radii shrink as `√(ln cnt(R) / cnt(R))`;
under the capped protocol `Σ_R cnt(R) ≤ N·v_cap`.

Reading: the radius is the telescoped radius `radiusTel n_tot δ v =
√(ln(2 n_tot v(v+1)/δ)/(2v))`; "shrinks as" is two-sided: `C₁√(ln v/v) ≤ rad ≤ C₂√(ln v/v)` for
`v ≥ 2`, at `n_tot ≥ 1`, `δ ∈ (0,1]`. The capped protocol with cap `v_cap` per derivation over `N`
derivations is a trace of length at most `N·v_cap`. -/
theorem certifiedDecisions_radius_sizing {V : Type*} [Fintype V] [DecidableEq V] :
    (∀ ntot δ : ℝ, 1 ≤ ntot → 0 < δ → δ ≤ 1 → ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ v : ℕ, 2 ≤ v →
      C₁ * Real.sqrt (Real.log v / v) ≤ ConfidenceBox.radiusTel ntot δ v ∧
        ConfidenceBox.radiusTel ntot δ v ≤ C₂ * Real.sqrt (Real.log v / v)) ∧
    (∀ (T : CappedSampler.Trace V) (N vcap : ℕ), T.length ≤ N * vcap →
      ∑ R, CappedSampler.visits T R ≤ N * vcap) := by
  exact CertifiedDecisions.radius_sizing

/-! ### Safe moves -/

/-- **Witness skeleton** `R₁ → ⟨R₂⟩⟨R₂⟩ | ε`, `R₂ → ⟨R₁⟩⟨R₁⟩ | ε` on `Fin 2`: production `true`
references the other rule twice, production `false` is terminal. The statements named
`witness_shareMixingGrammar_…` are about it. -/
def shareMixingGrammar : Skeleton (Fin 2) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := cond (show Bool from p) (if S = R then 0 else 2) 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The witness shares `m = (1.98, 0.02; 1.68, 0.32)` on `shareMixingGrammar` (reference production
first at each rule). -/
noncomputable def shareMixingSharesA : shareMixingGrammar.ProdFun :=
  fun R p => cond (show Bool from p) (if R = 0 then 1.98 else 1.68) (if R = 0 then 0.02 else 0.32)

/-- The mirror shares `(1.68, 0.32; 1.98, 0.02)` on `shareMixingGrammar`. -/
noncomputable def shareMixingSharesB : shareMixingGrammar.ProdFun :=
  fun R p => cond (show Bool from p) (if R = 0 then 1.68 else 1.98) (if R = 0 then 0.32 else 0.02)

/-- **E-VI-15 (a)** (VI.15(a); cut arm by clause (C)). At every charge: every convex combination of
share vectors, and every per-rule assembly of share rows from different share vectors, is a share
vector and prices safely, along the whole segment; mixtures of closed share vectors whose union
support is productive price by their mask; joint mixing of `(γ, m)` in (charge cone × simplex) is
safe.

Reading: convex combinations are finite (`Fin n`-indexed weights `t ≥ 0` summing to one; "the whole
segment" is every such weight); an assembly picks, at every rule `R`, the row of one member `a(R)`.
"Prices safely" is `PricesSafely`; "price by their mask" is `PricesByMask`. For the closed mixture
the weights are positive, so its support is the union of the supports (a kept set, the mixture being
a closed share vector), and productivity is read on the priced skeleton. -/
theorem shareMixing_safe {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) :
    (∀ (n : ℕ) (t : Fin n → ℝ) (m : Fin n → G.ProdFun), (∀ i, 0 ≤ t i) → ∑ i, t i = 1 →
      (∀ i, G.IsShareVector (m i)) →
      G.IsShareVector (fun R p => ∑ i, t i * m i R p) ∧
        PricesSafely G cut γ (fun R p => ∑ i, t i * m i R p)) ∧
    (∀ (n : ℕ) (m : Fin n → G.ProdFun) (a : V → Fin n), (∀ i, G.IsShareVector (m i)) →
      G.IsShareVector (fun R p => m (a R) R p) ∧ PricesSafely G cut γ (fun R p => m (a R) R p)) ∧
    (∀ (n : ℕ) (t : Fin n → ℝ) (m : Fin n → G.ProdFun) (ht : ∀ i, 0 < t i)
      (hsum : ∑ i, t i = 1) (hm : ∀ i, G.IsClosedShare (m i)),
      ((G.cutIf cut).maskSub ((G.cutIf cut).supportOf (fun R p => ∑ i, t i * m i R p)
          (G.isClosedShare_convexSum (fun i => (ht i).le) hsum
            hm).2.isKeptSet_supportMask)).Productive →
      PricesByMask G cut γ (fun R p => ∑ i, t i * m i R p)) ∧
    (∀ (γ' m m' : G.ProdFun) (t : ℝ), G.IsPositiveCharge γ' → 0 ≤ t → t ≤ 1 →
      G.IsShareVector m → G.IsShareVector m' →
      PricesSafely G cut (fun R p => t * γ R p + (1 - t) * γ' R p)
        (fun R p => t * m R p + (1 - t) * m' R p)) := by
  exact (Skeleton.shareMixing_safe G s γ hadm cut).imp_right (And.imp_right
    (And.imp_left fun h n t m ht hsum hm hprod => ⟨_, h n t m ht hsum hm hprod⟩))

/-- **E-VI-15 (b)** (VI.15(b)). Meaning: `m_p/n_R = P(p|R)·Γ̄(p)/Γ̄(R)` is the fraction
of `R`'s solved charge carried by `p` (the fractions sum to one); mixing shares mixes
these apportionments exactly.

Reading: `P`, `Γ̄(·)`, `Γ̄` are the drawn rows, solved charges through the productions and from-zero
solve of the priced skeleton at a share vector; "mixes these apportionments exactly" is stated for
two-point mixtures. Mixing output rows instead is unsafe:
`witness_shareMixingGrammar_mixed_outputs_not_chart`. Interpolation, damping, averaging, back-off
and pseudo-shares are mixtures of share vectors (pseudo-shares rule by rule, by the definition of
`pseudoShares`). -/
theorem shareApportionment {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) :
    (∀ m : G.ProdFun, G.IsShareVector m → ∀ R (p : G.Production R),
      m R p / G.n R = G.drawnChart cut γ m R p *
        (G.cutIf cut).prodChargeFun γ ((G.cutIf
            cut).chargedLfp γ m) R p /
          (G.cutIf cut).chargedLfp γ m R) ∧
    (∀ m : G.ProdFun, G.IsShareVector m → ∀ R,
      ∑ p : G.Production R, G.drawnChart cut γ m R p *
        (G.cutIf cut).prodChargeFun γ ((G.cutIf
            cut).chargedLfp γ m) R p /
          (G.cutIf cut).chargedLfp γ m R = 1) ∧
    (∀ (m m' : G.ProdFun) (t : ℝ), G.IsShareVector m → G.IsShareVector m' → 0 ≤ t → t ≤ 1 →
      ∀ R (p : G.Production R),
        G.drawnChart cut γ (fun R p => t * m R p + (1 - t) * m' R p) R p *
            (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).chargedLfp γ
              (fun R p => t * m R p + (1 - t) * m' R p)) R p /
            (G.cutIf cut).chargedLfp γ (fun R p =>
                t * m R p + (1 - t) * m' R p) R =
          t * (G.drawnChart cut γ m R p *
            (G.cutIf cut).prodChargeFun γ ((G.cutIf
                cut).chargedLfp γ m) R p /
              (G.cutIf cut).chargedLfp γ m R) +
          (1 - t) * (G.drawnChart cut γ m' R p *
            (G.cutIf cut).prodChargeFun γ ((G.cutIf
                cut).chargedLfp γ m') R p /
              (G.cutIf cut).chargedLfp γ m' R)) := by
  exact Skeleton.shareApportionment G s γ hadm cut

/-- **E-VI-15 (c)** (VI.15(c), witness: probability moves are unsafe). On
`R₁ → ⟨R₂⟩⟨R₂⟩ | ε, R₂ → ⟨R₁⟩⟨R₁⟩ | ε` at unit charge, the share vectors
`m = (1.98, 0.02; 1.68, 0.32)` and its mirror price to outputs with `ρ = √0.72`; the midpoint of
the two outputs has `ρ = 1.1`, and an output assembled from one row of each has `ρ = 1.8`;
neither is a pricing at any charge; along the share segment `ρ ≤ (15 − √42)/10`, with equality at
the midpoint.

Reading: `ρ` is `Matrix.realRadius` of the mean matrix of the rows; "assembled from one row of each"
is
row `R₁` of the first output with row `R₂` of the mirror; "not a pricing at any charge" is: no
share vector at any positive charge, on either arm, has those drawn rows. -/
theorem witness_shareMixingGrammar_mixed_outputs_not_chart :
    Matrix.realRadius (shareMixingGrammar.meanMatrix
        (shareMixingGrammar.chart shareMixingGrammar.unitCharge shareMixingSharesA)) = Real.sqrt
            0.72 ∧
    Matrix.realRadius (shareMixingGrammar.meanMatrix
        (shareMixingGrammar.chart shareMixingGrammar.unitCharge shareMixingSharesB)) = Real.sqrt
            0.72 ∧
    Matrix.realRadius (shareMixingGrammar.meanMatrix (fun R p =>
        (shareMixingGrammar.chart shareMixingGrammar.unitCharge shareMixingSharesA R p +
          shareMixingGrammar.chart shareMixingGrammar.unitCharge shareMixingSharesB R p) / 2)) = 1.1
              ∧
    Matrix.realRadius (shareMixingGrammar.meanMatrix (fun R p =>
        if R = 0 then shareMixingGrammar.chart shareMixingGrammar.unitCharge shareMixingSharesA R p
        else shareMixingGrammar.chart shareMixingGrammar.unitCharge shareMixingSharesB R p)) = 1.8 ∧
    (∀ (cut : Bool) (γ m : shareMixingGrammar.ProdFun), shareMixingGrammar.IsPositiveCharge γ →
      shareMixingGrammar.IsShareVector m →
      shareMixingGrammar.drawnChart cut γ m ≠ (fun R p =>
        (shareMixingGrammar.chart shareMixingGrammar.unitCharge shareMixingSharesA R p +
          shareMixingGrammar.chart shareMixingGrammar.unitCharge shareMixingSharesB R p) / 2) ∧
      shareMixingGrammar.drawnChart cut γ m ≠ (fun R p =>
        if R = 0 then shareMixingGrammar.chart shareMixingGrammar.unitCharge shareMixingSharesA R p
        else shareMixingGrammar.chart shareMixingGrammar.unitCharge shareMixingSharesB R p)) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      Matrix.realRadius (shareMixingGrammar.meanMatrix (shareMixingGrammar.chart
          shareMixingGrammar.unitCharge
        (fun R p => t * shareMixingSharesA R p + (1 - t) * shareMixingSharesB R p))) ≤
        (15 - Real.sqrt 42) / 10) ∧
    Matrix.realRadius (shareMixingGrammar.meanMatrix (shareMixingGrammar.chart
        shareMixingGrammar.unitCharge
      (fun R p => (1 / 2) * shareMixingSharesA R p + (1 - 1 / 2) * shareMixingSharesB R p))) =
      (15 - Real.sqrt 42) / 10 := by
  exact ShareMixingWitness.mixing_witness

/-- **E-VI-16** (VI.16). Continuity of the spectral
radius: `X ↦ ρ(X)` is continuous on real square matrices — reducible and nonnegative matrices
included.

Reading: the radius is read both in `ℝ≥0∞` (`spectralRadius ℂ` of the complexification) and as the
real `Matrix.realRadius`; "reducible and nonnegative included" is the absence of any hypothesis on
`X`, not a clause. The matrices have at least one row. -/
theorem continuous_spectralRadius_real_and_realRadius {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] :
    Continuous (fun A : Matrix V V ℝ => spectralRadius ℂ (A.map Complex.ofReal)) ∧
    Continuous (fun A : Matrix V V ℝ => Matrix.realRadius A) := by
  exact ⟨Matrix.continuous_spectralRadius_real,
    Matrix.continuous_toReal_spectralRadius_real⟩

/-- The largest out-degree `n_max = max_R n_R` (`0` on an empty rule type). -/
noncomputable abbrev maxOutDegree {V : Type*} [Fintype V] (G : Skeleton V) : ℕ := G.maxDeg

/-- **E-VI-17 (a)** (VI.17(a)). For every closed share vector `m` and `λ_sh ∈ (0,1]`,
the shrink `m^sh = (1−λ_sh)m + λ_sh 𝟙` has `m^sh ≥ λ_sh`, is a strictly positive share vector, and
prices safely at
every charge.

Reading: "from any source" is the quantification over every closed share vector; "at every
charge" is every charge making the skeleton admissible, on either arm. -/
theorem shrinkToward_equalShares_pricesSafely {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V) (s : V)
    (m : G.ProdFun) (hm : G.IsClosedShare m)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    (∀ R (p : G.Production R), lam ≤ G.shrinkToward G.equalShares lam m R p) ∧
    G.IsShareVector (G.shrinkToward G.equalShares lam m) ∧
    ∀ (cut : Bool) (γ : G.ProdFun), G.IsAdmissibleGrammar s γ →
      PricesSafely G cut γ (G.shrinkToward G.equalShares lam m) := by
  exact ShrinkMargins.shrinkToward_equalShares_pricesSafely G s m hm lam hlam0 hlam1

/-- **E-VI-17 (b)** (VI.17(b)). Charge-free margin: at every charge,
`ρ(M_{γ,m^sh}) ≤ 1 − δ_ret(λ_sh/n_max)`, a margin depending on `λ_sh`, `n_max` and `|V|` only.

Reading: `δ_ret` is `retirementMargin V`; `ρ` is read on `G` for the drawn rows (on the cut arm,
the largest component radius, I.22). That no charge-free margin is polynomial in
`1/|V|` is `resetChain_no_polynomial_margin` (the reset chain,
`witness_resetChain_le_spectralRadius_shrinkToward`). -/
theorem spectralRadius_drawnChart_shrinkToward_le_retirement {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V)
    (m : G.ProdFun) (hm : G.IsClosedShare m)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∀ (cut : Bool) (γ : G.ProdFun), G.IsAdmissibleGrammar s γ →
      spectralRadius ℂ ((G.meanMatrix
          (G.drawnChart cut γ (G.shrinkToward G.equalShares lam m))).map Complex.ofReal) ≤
        ENNReal.ofReal (1 - retirementMargin V (lam / maxOutDegree G)) := by
  exact ShrinkMargins.spectralRadius_drawnChart_shrinkToward_le_retirement G s m hm lam hlam0
    hlam1

open ShrinkMargins in
/-- **E-VI-17 (c)** (VI.17(c)). Charge-aware margin: `Γ̄_{γ,m^sh} ≤ bnd_{γ,λ_sh 𝟙}`,
hence `ρ(M_{γ,m^sh}) ≤ 1 − γ_min/max_R bnd_{γ,λ_sh 𝟙}(R)`, and
`γ_min/max bnd_{γ,λ_sh 𝟙} ≥ (γ_min/γ_max)/max bnd_{γ_u,λ_sh 𝟙}`;
explicitly `max bnd_{γ_u,λ_sh 𝟙} ≤ (n_max/λ_sh)·Σ_{j<dpt} (b_max·n_max/λ_sh)^j` (grounded skeletons:
`≤ n_max/λ_sh`). At a cut pricing the margin is taken per component, each with its own least charge
and spread.

Reading: every clause is read on the priced skeleton (for `cut = false`, `G`); `γ_min`, `n_max`,
`b_max` enter as every lower/upper bound (in the comparison with `bnd_{γ_u,λ_sh 𝟙}` as any number
`≥ 0`), `b_max` bounding the number of references `Σ_S c_p(S)` of every production (with a
per-rule-pair multiplicity bound the stated bound fails as soon as a production references two
rules); `max_R` is the real supremum over the finite rule set; `γ_max` is `maxCharge`; `dpt` is
`depthMax`; grounded means every rule has a terminal production. The per-component clause (cut arm)
bounds the component radius of the drawn mean matrix on each component `C` by
`1 − γ_{C,min}/max_{R∈C} bnd^cut(R)`, and the spread per component. "Attained by a unit chain" is
`witness_referenceChain_depthMax_iSup_structuralBound`.
Reading: `equalSharesBound G cut γ lam` is `bnd_{γ,λ_sh 𝟙}` on the priced skeleton, and
`componentMax G f R` is the maximum of `f` over the component of `R`. -/
theorem shrinkToward_equalShares_chargeAwareMargins {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (m : G.ProdFun) (hm : G.IsClosedShare m)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∀ (cut : Bool) (γ : G.ProdFun), G.IsAdmissibleGrammar s γ →
      -- the solved charges lie under the bound
      (∀ R, (G.cutIf cut).chargedLfp γ (G.shrinkToward G.equalShares lam m) R ≤
        equalSharesBound G cut γ lam R) ∧
      -- the margin of the spectral radius
      (∀ cmin Bmax : ℝ, (∀ R (p : G.Production R), cmin ≤ γ R p) →
        (∀ R, equalSharesBound G cut γ lam R ≤ Bmax) →
        spectralRadius ℂ ((G.meanMatrix
            (G.drawnChart cut γ (G.shrinkToward G.equalShares lam m))).map Complex.ofReal) ≤
          ENNReal.ofReal (1 - cmin / Bmax)) ∧
      -- the comparison with the unit charge
      (∀ cmin : ℝ, 0 ≤ cmin →
        cmin / G.maxCharge γ / (⨆ R, equalSharesBound G cut G.unitCharge lam R) ≤
          cmin / ⨆ R, equalSharesBound G cut γ lam R) ∧
      -- the geometric bound at the unit charge
      (∀ nmax bmax : ℕ, (∀ R, G.n R ≤ nmax) →
        (∀ R (p : G.Production R), ∑ S, (G.cutIf cut).mult R p S ≤ bmax) →
        (⨆ R, equalSharesBound G cut G.unitCharge lam R) ≤
          (nmax / lam) * ∑ j ∈ Finset.range (G.cutIf cut).depthMax,
            ((bmax : ℝ) * nmax / lam) ^ j) ∧
      -- the same when every rule has a production with no reference on the priced skeleton
      (∀ nmax : ℕ, (∀ R, G.n R ≤ nmax) →
        (∀ R, ∃ p : G.Production R, ∀ S, (G.cutIf cut).mult R p S = 0) →
        (⨆ R, equalSharesBound G cut G.unitCharge lam R) ≤ nmax / lam) ∧
      -- on the cut arm, component by component: the margin, and the comparison with the unit charge
      (cut = true → ∀ R : V, ∀ cmin : ℝ,
        (∀ T ∈ Condensation.component G R, ∀ p : G.Production T, cmin ≤ γ T p) →
        Matrix.componentRadius (G.meanMatrix
            (G.drawnChart cut γ (G.shrinkToward G.equalShares lam m)))
            (Condensation.component G R) ≤
          1 - cmin / componentMax G (equalSharesBound G cut γ lam) R ∧
        (0 ≤ cmin → ∀ gmax : ℝ,
          (∀ T ∈ Condensation.component G R, ∀ p : G.Production T, γ T p ≤ gmax) →
          cmin / gmax / componentMax G (equalSharesBound G cut G.unitCharge lam) R ≤
            cmin / componentMax G (equalSharesBound G cut γ lam) R)) := by
  exact ShrinkMargins.shrinkToward_equalShares_chargeAwareMargins G s m hm lam hlam0 hlam1

/-- **Witness skeleton** (unit chain) on `Fin d`: every rule has one production; rule `k + 1`
references rule `k` exactly `b` times and rule `0` is terminal. -/
def referenceChain (d b : ℕ) : Skeleton (Fin d) where
  Production _ := Unit
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R _ S := if S.val + 1 = R.val then b else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **E-VI-17 (c), witness** (VI.17(c): "attained by a unit chain"). On the unit chain of
length `d ≥ 1` with `b ≥ 1` references per step (`n_max = 1`, `b_max = b`, `dpt = d`), the bound
`max bnd_{γ_u,λ_sh 𝟙} = (n_max/λ_sh)·Σ_{j<dpt} (b_max·n_max/λ_sh)^j` holds with equality.

Reading: "attained by a unit chain" is read as equality on this family at every `λ_sh > 0`, with
the productive depth of the chain equal to `d`. A shrink has its weight in `(0, 1]`; the equality
needs only `λ_sh > 0`. -/
theorem witness_referenceChain_depthMax_iSup_structuralBound (d b : ℕ) (hd : 0 < d) (hb : 0 < b)
    (lam : ℝ) (hlam0 : 0 < lam) :
    (referenceChain d b).depthMax = d ∧
    (⨆ R, (referenceChain d b).shrinkStructuralBound (referenceChain d b).unitCharge
        (referenceChain d b).equalShares lam R) =
      (1 / lam) * ∑ j ∈ Finset.range d, ((b : ℝ) * 1 / lam) ^ j := by
  exact ShrinkMargins.referenceChain_depthMax_iSup_structuralBound d b hd hb lam hlam0

/-- **Witness skeleton** `R → ⟨A⟩⟨B⟩`, `A → a`, `B → b` on `Fin 3` (`R = 0`, `A = 1`, `B = 2`), one
production per rule. The statement about it is `witness_twoReferences_lt_structuralBound`. -/
def twoReferences : Skeleton (Fin 3) where
  Production _ := Unit
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R _ S := if R = 0 ∧ S ≠ 0 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **E-VI-17 (c), witness: `b_max` counts the references of a production** (VI.17(c)). On
`R → ⟨A⟩⟨B⟩`, `A → a`, `B → b`, where no production references one rule twice and the largest depth
is two, the structural bound at `R` exceeds `(1/λ_sh) Σ_{j<2} (1/λ_sh)^j`, the bound of VI.17(c)
with one in place of `b_max = 2`: the largest number of references to a single rule does not serve.

Reading: unit charge, equal shares scaled by `λ_sh > 0`, and `n_max = 1`; the full skeleton (every
rule is its own component, and on the cut skeleton no rule references another). -/
theorem witness_twoReferences_lt_structuralBound (lam : ℝ) (hlam : 0 < lam) :
    (∀ R S (p : twoReferences.Production R), twoReferences.mult R p S ≤ 1) ∧
    twoReferences.depthMax = 2 ∧
    (1 / lam) * ∑ j ∈ Finset.range twoReferences.depthMax, ((1 : ℝ) * 1 / lam) ^ j <
      twoReferences.shrinkStructuralBound twoReferences.unitCharge twoReferences.equalShares
        lam 0 := by
  exact ShrinkMargins.geomSum_lt_shrinkStructuralBound_twoReferences hlam

/-- **E-VI-17 (d)** (VI.17(d)). After re-solving, the per-instance certificate
`ρ ≤ 1 − min_R d(R)/max_R Γ̄(R)` (I.13(c)) is always available for the shrink.

Reading: `d` is the charge per node and `Γ̄` the from-zero solve of the priced
skeleton at `(γ, m^sh)`; minimum and maximum enter as every lower/upper bound; `ρ` on `G`. -/
theorem spectralRadius_drawnChart_shrinkToward_le_one_sub_div {V : Type*} [Fintype V] [DecidableEq
    V] (G : Skeleton V) (s : V)
    (m : G.ProdFun) (hm : G.IsClosedShare m)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∀ (cut : Bool) (γ : G.ProdFun), G.IsAdmissibleGrammar s γ → ∀ dmin Γmax : ℝ,
      (∀ R, dmin ≤ (G.cutIf cut).chargePerNodeOfOutput γ (G.shrinkToward G.equalShares lam m)
        ((G.cutIf cut).chargedLfp γ (G.shrinkToward G.equalShares lam m)) R) →
      (∀ R, (G.cutIf cut).chargedLfp γ (G.shrinkToward G.equalShares lam
          m) R ≤ Γmax) →
      spectralRadius ℂ ((G.meanMatrix
          (G.drawnChart cut γ (G.shrinkToward G.equalShares lam m))).map Complex.ofReal) ≤
        ENNReal.ofReal (1 - dmin / Γmax) := by
  exact ShrinkMargins.spectralRadius_drawnChart_shrinkToward_le_one_sub_div G s m hm lam hlam0
    hlam1

/-- **E-VI-17 (e)** (VI.17(e)). With `λ_{sh,n} → 0` the shrunk estimators stay
consistent; at
a fixed `λ_sh` they converge to `(1−λ_sh)m_true + λ_sh 𝟙`.

Reading: stated for any estimator sequence, along every sample path on which it converges (which
covers almost-sure consistency); the first clause is stated in probability as well (coordinatewise
`TendstoInMeasure`). `m_true` is any production function and the coefficients are any reals. -/
theorem shrinkToward_equalShares_consistent {V : Type*} [Fintype V] (G : Skeleton V) (mstar :
    G.ProdFun) :
    (∀ (mhat : ℕ → G.ProdFun) (lamSeq : ℕ → ℝ),
      (∀ R (p : G.Production R), Tendsto (fun n => mhat n R p) atTop (𝓝 (mstar R p))) →
      Tendsto lamSeq atTop (𝓝 0) →
      ∀ R (p : G.Production R), Tendsto (fun n => G.shrinkToward G.equalShares (lamSeq n) (mhat n) R
          p)
        atTop (𝓝 (mstar R p))) ∧
    (∀ (mhat : ℕ → G.ProdFun) (lam : ℝ),
      (∀ R (p : G.Production R), Tendsto (fun n => mhat n R p) atTop (𝓝 (mstar R p))) →
      ∀ R (p : G.Production R), Tendsto (fun n => G.shrinkToward G.equalShares lam (mhat n) R p)
        atTop (𝓝 ((1 - lam) * mstar R p + lam))) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (mhat : ℕ → Ω → G.ProdFun)
      (lamSeq : ℕ → ℝ),
      (∀ R (p : G.Production R), TendstoInMeasure P (fun n ω => mhat n ω R p) atTop
        (fun _ => mstar R p)) →
      Tendsto lamSeq atTop (𝓝 0) →
      ∀ R (p : G.Production R), TendstoInMeasure P
        (fun n ω => G.shrinkToward G.equalShares (lamSeq n) (mhat n ω) R p) atTop
        (fun _ => mstar R p)) := by
  exact ShrinkMargins.shrinkToward_equalShares_consistent G mstar

/-- **Witness skeleton** (reset chain) on `Fin k`: rule `i` (written `R_{i+1}`, counting from one)
has production `false` referencing rule `0` once (`R_i → ⟨R_1⟩`) and production `true` referencing
rule `i + 1` once (`R_i → ⟨R_{i+1}⟩`), terminal at the last rule (`R_k → e`). The statements about
it are `witness_resetChain_le_spectralRadius_shrinkToward` and `resetChain_no_polynomial_margin`. -/
def resetChain (k : ℕ) : Skeleton (Fin k) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p then (if R.val + 1 = S.val then 1 else 0) else (if S.val = 0 then 1 else 0)
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **E-VI-17 (b), witness: the reset chain** (VI.17, witness "no charge-free margin polynomial in
`1/|V|`"). On the reset chain `R_i → ⟨R_1⟩ | ⟨R_{i+1}⟩` (`i < k`), `R_k → ⟨R_1⟩ | e`
at the unit charge, the input shares `(2, 0)` on every rule form a closed share vector, the
grammar is admissible from `R_1`, `n_max = 2`, and the shrink `m^sh = (2 − λ_sh, λ_sh)` has
`ρ(M_{γ,m^sh}) ≥ 1 − k(λ_sh/2)^{k/2}` on either arm; (b)'s margin `δ_ret(λ_sh/2)` at `|V| = k` is at
most `k(λ_sh/2)^{k/2}`.

Reading: `ρ` is read as in `spectralRadius_drawnChart_shrinkToward_le_retirement` (`spectralRadius
ℂ` of the complexified mean matrix of the drawn rows on `G`, in `ℝ≥0∞`), so the lower bound is
`ENNReal.ofReal (1 − k(λ_sh/2)^{k/2}) ≤ ρ`; the power `k/2` is the real power. "One component, so
the cut pricing coincides" is the bound on both arms. The shrink is `shrinkToward equalShares λ_sh`
of the input shares, which is `(2 − λ_sh, λ_sh)`.
"Exponentially small too" for (b)'s margin is stated as the bound
`δ_ret(λ_sh/2) ≤ k(λ_sh/2)^{k/2}` with `|V| = k` (`retirementMargin (Fin k)`); the comparison with
every charge-free margin is `resetChain_no_polynomial_margin`. -/
theorem witness_resetChain_le_spectralRadius_shrinkToward (k : ℕ) (hk : 0 < k) (lam : ℝ) (hlam0 : 0
    < lam) (hlam1 : lam ≤ 1) :
    (resetChain k).IsAdmissibleGrammar ⟨0, hk⟩ (resetChain k).unitCharge ∧
    (resetChain k).IsClosedShare (fun _ p => cond (show Bool from p) 0 2) ∧
    maxOutDegree (resetChain k) = 2 ∧
    (∀ cut : Bool, ENNReal.ofReal (1 - k * (lam / 2) ^ ((k : ℝ) / 2)) ≤
      spectralRadius ℂ (((resetChain k).meanMatrix
        ((resetChain k).drawnChart cut (resetChain k).unitCharge
          ((resetChain k).shrinkToward (resetChain k).equalShares lam
            (fun _ p => cond (show Bool from p) 0 2)))).map Complex.ofReal)) ∧
    retirementMargin (Fin k) (lam / 2) ≤ k * (lam / 2) ^ ((k : ℝ) / 2) := by
  exact ResetChainWitness.resetChain_witness k hk lam hlam0 hlam1

/-- **E-VI-17 (b), no charge-free margin polynomial in `1/|V|`** (VI.17, witness). Every
charge-free margin — a function `δ(λ_sh, n_max, |V|)` with `ρ(M_{γ,m^sh}) ≤ 1 − δ(λ_sh, n_max, |V|)`
for every closed share vector `m` of every admissible grammar at every charge, on either arm, as in
(b) — is at most `k(λ_sh/2)^{k/2}` at `n_max = 2`, `|V| = k`; hence no such margin is bounded below
by a polynomial in `1/|V|`: for each `λ_sh ∈ (0,1]` there are no `c > 0` and `d` with
`δ(λ_sh, 2, k) ≥ c/k^d` for every `k ≥ 1`.

Reading: a charge-free margin is a real function `δ` of `λ_sh`, `n_max` (`maxOutDegree`) and `|V|`
(`Fintype.card`) satisfying `spectralRadius_drawnChart_shrinkToward_le_retirement`'s conclusion in
place of `δ_ret(λ_sh/n_max)`, quantified over grammars on rule types in `Type` (the witness lives
there; quantifying over fewer grammars only widens the claim). "Polynomial in `1/|V|`" is read as a
lower bound `c/k^d`, `c > 0`, `d ∈ ℕ`, at each fixed `λ_sh` (and `n_max = 2`, the witness's
out-degree). -/
theorem resetChain_no_polynomial_margin (δ : ℝ → ℕ → ℕ → ℝ)
    (hδ : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
      (m : G.ProdFun), G.IsClosedShare m → ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      ∀ (cut : Bool) (γ : G.ProdFun), G.IsAdmissibleGrammar s γ →
        spectralRadius ℂ ((G.meanMatrix
            (G.drawnChart cut γ (G.shrinkToward G.equalShares lam m))).map Complex.ofReal) ≤
          ENNReal.ofReal (1 - δ lam (maxOutDegree G) (Fintype.card V))) :
    (∀ lam : ℝ, 0 < lam → lam ≤ 1 → ∀ k : ℕ, 0 < k → δ lam 2 k ≤ k * (lam / 2) ^ ((k : ℝ) / 2)) ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      ¬ ∃ (c : ℝ) (d : ℕ), 0 < c ∧ ∀ k : ℕ, 0 < k → c / (k : ℝ) ^ d ≤ δ lam 2 k := by
  exact ResetChainWitness.no_polynomial_margin δ hδ

/-- **E-VI-18** (VI.18; cut arm by clause (C)). Share softmax, at every charge: `σ` maps
`ℝ^{Σ n_R}` onto the open share simplex; `σ(η) = σ(η')` iff `η' − η` is constant on each rule
(the gauge); `η ↦ P_{γ,σ(η)}` is a C¹ surjection onto the strictly positive subcritical laws with
fibres exactly the gauge orbits; every step rule in these coordinates keeps every iterate safe.

Reading: the open share simplex is the set of share vectors; laws are proper, strictly positive,
subcritical assignments on `G` (on the cut arm, I.22); "every step rule keeps every iterate safe"
is: every logit vector prices safely. The real-analytic clause is
`analyticOnNhd_drawnChart_softmaxShare`; the witnesses are
`witness_treeSkeleton_isUnnormalizedShares_supercritical`. -/
theorem softmaxShare_range_gauge_pricesSafely {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) :
    Set.range G.softmaxShare = {m | G.IsShareVector m} ∧
    (∀ η η' : G.ProdFun, G.softmaxShare η = G.softmaxShare η' ↔ G.IsGaugeShift η η') ∧
    ContDiff ℝ 1 (fun η : G.ProdFun => G.drawnChart cut γ (G.softmaxShare η)) ∧
    Set.range (fun η : G.ProdFun => G.drawnChart cut γ (G.softmaxShare η)) =
      {Q | G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ G.IsSubcriticalLaw Q} ∧
    (∀ η η' : G.ProdFun, G.drawnChart cut γ (G.softmaxShare η) =
      G.drawnChart cut γ (G.softmaxShare η') ↔ G.IsGaugeShift η η') ∧
    (∀ η : G.ProdFun, PricesSafely G cut γ (G.softmaxShare η)) := by
  exact ⟨Skeleton.range_softmaxShare G, G.softmaxShare_eq_iff_isGaugeShift,
      Skeleton.contDiff_drawnChart_softmaxShare hadm cut,
      Skeleton.range_drawnChart_softmaxShare G s hadm cut,
      Skeleton.drawnChart_softmaxShare_eq_iff G s hadm cut, fun η =>
      ⟨Skeleton.isNonnegFixedPoint_softmaxShare G s hadm cut η,
      Skeleton.drawnChart_safe hadm cut ⟨G.softmaxShare_pos η,
      G.softmaxShare_isShareNormalized η⟩⟩⟩

/-- **E-VI-18, real-analytic clause** (VI.18). `η ↦ P_{γ,σ(η)}` is real-analytic.

Reading: analytic at every point of the logit space (`AnalyticOnNhd` on `univ`). -/
theorem analyticOnNhd_drawnChart_softmaxShare {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) :
    AnalyticOnNhd ℝ (fun η : G.ProdFun => G.drawnChart cut γ (G.softmaxShare η)) Set.univ := by
  exact Skeleton.analyticOnNhd_drawnChart_softmaxShare hadm cut

/-- **E-VI-18, witnesses** (VI.18). Unnormalised shares can price supercritically
(I.12(c)); the probability softmax reaches the critical rows `(1/2, 1/2)` on `S → ⟨S⟩⟨S⟩ | ε`.

Reading: both on `treeGrammar` at unit charge. The unnormalised shares are positive with no
normalisation, priced by the from-zero solve; the probability softmax row is `σ(η)_p/n_R` (formed
here only as this witness), and "reaches the critical rows" is: some logits
give the rows `(1/2, 1/2)` with spectral radius one. -/
theorem witness_treeSkeleton_isUnnormalizedShares_supercritical :
    (∃ m : treeGrammar.ProdFun, treeGrammar.IsUnnormalizedShares m ∧
      1 < spectralRadius ℂ ((treeGrammar.meanMatrix
        (treeGrammar.chart treeGrammar.unitCharge m)).map Complex.ofReal)) ∧
    (∃ η : treeGrammar.ProdFun,
      (∀ R (p : treeGrammar.Production R), treeGrammar.softmaxShare η R p / treeGrammar.n R = 1 / 2)
          ∧
      spectralRadius ℂ ((treeGrammar.meanMatrix
        (fun R p => treeGrammar.softmaxShare η R p / treeGrammar.n R)).map Complex.ofReal) =
        1) := by
  exact SoftmaxRowWitness.softmaxRow_witnesses

/-! ### Tuning in share coordinates -/

open Classical in
/-- **E-VI-19 (a)** (VI.19(a); cut arm by clause (C)). At every charge and
share
logits `η`: `Σ_q ∂_{m_q}Φ(Γ̄)·∂σ_q/∂η_p = P(p|R)(Γ̄(p) − Γ̄(R))` at the rule `R` of `p` (and zero at
every other rule); each column of `J_res` is `(I − J)⁻¹ 𝟙_R · P(p|R)(Γ̄(p) − Γ̄(R))`;
`∂Γ̄(s)/∂η_p = u_s(R)·P(p|R)·(Γ̄(p) − Γ̄(R))` with the solver visitation `u_s`; the per-rule sum of
the columns is zero (gauge).

Reading: every object is that of the priced skeleton `H = G.cutIf cut` (for `cut = false`,
`G`): the moment map `Γ̄(η) = Γ̄_{γ,σ(η)}`, `J_res = residualJacobian`, `J = solverJacobian`,
`P(p|R)(Γ̄(p) − Γ̄(R)) = logitSource`, `u_s = solverVisitation`; the share differential along
`Dσ(η)·e_p` is `shareDifferential` at `softmaxDifferential`. Decidable equality of productions is
classical. -/
theorem cutIf_residualJacobian_columns {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s :
    V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (η : G.ProdFun) :
    (∀ R (p : G.Production R),
      (G.cutIf cut).shareDifferential γ ((G.cutIf cut).softmaxShare η)
          ((G.cutIf cut).momentMap γ η)
          ((G.cutIf cut).softmaxDifferential η ((G.cutIf cut).prodBasis ⟨R, p⟩)) =
        Pi.single R
          ((G.cutIf cut).logitSource γ ((G.cutIf cut).softmaxShare η) R p)) ∧
    (∀ (S R : V) (p : G.Production R),
      (G.cutIf cut).residualJacobian γ η S ⟨R, p⟩ =
        ((1 - (G.cutIf cut).solverJacobian γ ((G.cutIf cut).softmaxShare η))⁻¹ *ᵥ
          Pi.single R
            ((G.cutIf cut).logitSource γ ((G.cutIf cut).softmaxShare η) R p)) S) ∧
    (∀ R (p : G.Production R),
      (G.cutIf cut).residualJacobian γ η s ⟨R, p⟩ =
        (G.cutIf cut).solverVisitation γ ((G.cutIf cut).softmaxShare η) s R *
          (G.cutIf cut).logitSource γ ((G.cutIf cut).softmaxShare η) R p) ∧
    (∀ S R : V, ∑ p : G.Production R, (G.cutIf cut).residualJacobian γ η S ⟨R, p⟩ = 0) := by
  exact Skeleton.cutIf_residualJacobian_columns hadm cut η

open Classical in
/-- **E-VI-19 (b)** (VI.19(b)). For a real (signed) per-production statistic `f` with
mean vector `φ^f` and conditional mean `y^f_p = f_p + Σ_S c_p(S)φ^f(S)`:
`∂φ^f(s)/∂η_p = v_s(R)P(p|R)(y^f_p − φ^f(R)Γ̄(p)/Γ̄(R)) + Σ_S g_s(S)·∂Γ̄(S)/∂η_p`, with
`g_s(S) = v_s(S)φ^f(S)/Γ̄(S) − Σ_{R′} v_s(R′) Σ_{q∈R′} P(q|R′) y^f_q c_q(S)/Γ̄(q)`; the derivative
is linear in `f`, and at `f = γ` it reduces to (a).

Reading: on the priced skeleton `H`; `φ^f = statMomentMap`, `v_s = meanTreeLawVisitation`,
`P = chart`, `Γ̄(·) = prodChargeFun γ Γ̄`, `y^f = prodChargeFun y φ^f`, `∂φ^f/∂η = statJacobian`,
`∂Γ̄/∂η = residualJacobian`. "Two linear solves" describes the computation, not a clause; "reduces
to (a)" is `statJacobian γ γ = residualJacobian`. On the cut arm the statistic is read on `G_cut`
(clause (C3)). -/
theorem cutIf_statJacobian {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (η : G.ProdFun) :
    (∀ (y : G.ProdFun) (R : V) (p : G.Production R),
      (G.cutIf cut).statJacobian γ y η s ⟨R, p⟩ =
        (G.cutIf cut).meanTreeLawVisitation γ ((G.cutIf cut).softmaxShare η) s R *
          (G.cutIf cut).chart γ ((G.cutIf cut).softmaxShare η) R p *
          ((G.cutIf cut).prodChargeFun y ((G.cutIf cut).statMomentMap
              γ y η) R p -
            (G.cutIf cut).statMomentMap γ y η R *
              (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ η) R p /
              (G.cutIf cut).momentMap γ η R) +
        ∑ S : V,
          ((G.cutIf cut).meanTreeLawVisitation γ ((G.cutIf cut).softmaxShare η) s S *
              (G.cutIf cut).statMomentMap γ y η S /
              (G.cutIf cut).momentMap γ η S -
            ∑ R' : V, (G.cutIf cut).meanTreeLawVisitation γ
                ((G.cutIf cut).softmaxShare η) s R' *
              ∑ q : G.Production R', (G.cutIf cut).chart γ
                  ((G.cutIf cut).softmaxShare η) R' q *
                (G.cutIf cut).prodChargeFun y
                  ((G.cutIf cut).statMomentMap γ y η) R' q *
                ((G.cutIf cut).mult R' q S : ℝ) /
                (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap
                    γ η) R' q) *
          (G.cutIf cut).residualJacobian γ η S ⟨R, p⟩) ∧
    (∀ (y y' : G.ProdFun) (a b : ℝ),
      (G.cutIf cut).statJacobian γ (fun R p => a * y R p + b * y' R p) η =
        a • (G.cutIf cut).statJacobian γ y η +
          b • (G.cutIf cut).statJacobian γ y' η) ∧
    (G.cutIf cut).statJacobian γ γ η = (G.cutIf cut).residualJacobian γ η := by
  exact Skeleton.cutIf_statJacobian hadm cut η

open Classical in
/-- **E-VI-19 (c)** (VI.19(c)). Rank: `rank J_res` equals the number of rules whose
production charges are not all equal; rule-indexed solved-charge targets
identify at most one direction
per rule; `J_res` has full column rank on the gauge quotient iff every rule has `n_R ≤ 2`, with
unequal solved charges through its productions where `n_R = 2`.

Reading: on the priced skeleton; the solved charges through the productions are the production
charges at `Γ̄(η)`; "at most one
direction per rule" is rank `≤ 1` of the column block of each rule; full column rank on the gauge
quotient is `IsQuotientFullRank`. -/
theorem cutIf_residualJacobian_rank {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (η : G.ProdFun) :
    ((G.cutIf cut).residualJacobian γ η).rank =
      (Finset.univ.filter fun R : V => ∃ p q : G.Production R,
        (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ η) R p ≠
          (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ
              η) R q).card ∧
    (∀ R : V, (((G.cutIf cut).residualJacobian γ η).submatrix id
      (Sigma.mk (β := G.Production) R)).rank ≤ 1) ∧
    ((G.cutIf cut).IsQuotientFullRank γ η ↔
      ∀ R : V, G.n R ≤ 2 ∧ (G.n R = 2 → ∃ p q : G.Production R,
        (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ η) R p ≠
          (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ
              η) R q)) := by
  exact Skeleton.cutIf_residualJacobian_rank hadm cut η

open Classical in
/-- **E-VI-20 (a)** (VI.20(a)). `∇_η Obj = J_resᵀ e_η`, one adjoint solve:
`(∇Obj)_p = P(p|R)(Γ̄(p) − Γ̄(R))·((I − Jᵀ)⁻¹ e_η)(R)`.

Reading: on the priced skeleton, at every solved-charge target `Γ̄^tgt` (any real vector) and logits
`η`; `∇Obj` is the library's `objectiveGradient` (partials of `Obj`). "Gauss–Newton `J_resᵀJ_res`"
names the matrix used by `lmStep`, not a clause. The full-Hessian clause is
`cutIf_objectiveHessian`.

Widened: the entries of `Γ̄^tgt` need not be positive. -/
theorem cutIf_objectiveGradient {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (Estar : V → ℝ)
    (η : G.ProdFun) :
    (G.cutIf cut).objectiveGradient γ Estar η =
      ((G.cutIf cut).residualJacobian γ η)ᵀ *ᵥ
        (G.cutIf cut).solvedChargeResidual γ Estar η ∧
    ∀ R (p : G.Production R), (G.cutIf cut).objectiveGradient γ Estar η ⟨R, p⟩ =
      (G.cutIf cut).logitSource γ ((G.cutIf cut).softmaxShare η) R p *
        ((1 - ((G.cutIf cut).solverJacobian γ
            ((G.cutIf cut).softmaxShare η))ᵀ)⁻¹ *ᵥ
          (G.cutIf cut).solvedChargeResidual γ Estar η) R := by
  exact PricedGrammars.Skeleton.cutIf_objectiveGradient hadm cut Estar η

open Classical in
/-- **E-VI-20 (a), full Hessian** (VI.20(a)). `Γ̄` is twice differentiable in the logits
and the full Hessian is `∇²Obj = J_resᵀJ_res + Σ_R e_η(R)·∇²Γ̄(R)`.

Reading: "the second term existing since `Γ̄` is real-analytic" is read as `ContDiff ℝ 2` of the
moment map (what the existence of `∇²Γ̄(R)` needs); analyticity itself is E-VI-18's analytic clause.

Widened: the entries of `Γ̄^tgt` need not be positive. -/
theorem cutIf_objectiveHessian {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (Estar : V → ℝ) :
    ContDiff ℝ 2 ((G.cutIf cut).momentMap γ) ∧
    ∀ η : G.ProdFun, (G.cutIf cut).objectiveHessian γ Estar η =
      ((G.cutIf cut).residualJacobian γ η)ᵀ * (G.cutIf cut).residualJacobian γ η +
        ∑ R : V, (G.cutIf cut).solvedChargeResidual γ Estar η R •
          (G.cutIf cut).momentHessian γ η R := by
  exact PricedGrammars.Skeleton.cutIf_objectiveHessian hadm cut Estar

/-- **E-VI-20 (b)** (VI.20(b)). The Fisher information of the derivation law is
block-diagonal over rules in output coordinates, `F_out = ⊕_R v_s(R)·F_R`; pulled back to shares it
is `DχᵀF_outDχ`.

Reading: the Fisher information of the law in output coordinates is the second moment of the row
gradient (`outputLawFisher`) on row-tangent directions (sums zero at every rule, `IsGaugeFixed`),
where it equals the block-diagonal `outputFisher`; the pullback is the share Fisher information
(`fisherInfo`). "Couples rules through `(I − J)⁻¹` and is not block-diagonal" is witnessed by
`witness_shareMixingGrammar_exists_cross_entry_ne_zero` (not block-diagonal in general; it is
block-diagonal on some skeletons, e.g. a single rule). -/
theorem outputLawFisher_eq_outputFisher_on_gaugeFixed {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m : G.ProdFun)
    (hm : G.IsShareVector m) :
    (∀ Δ Δ' : G.ProdFun, G.IsGaugeFixed Δ → G.IsGaugeFixed Δ' →
      Sigma.uncurry Δ ⬝ᵥ (G.outputLawFisher cut γ m s *ᵥ Sigma.uncurry Δ') =
        Sigma.uncurry Δ ⬝ᵥ (G.outputFisher cut γ m s *ᵥ Sigma.uncurry Δ')) ∧
    G.fisherInfo cut γ m s =
      (G.chartCoordJacobian cut γ m)ᵀ * G.outputFisher cut γ m s *
        G.chartCoordJacobian cut γ m := by
  exact ⟨fun Δ Δ' hΔ hΔ' =>
      PricedGrammars.Skeleton.dotProduct_outputLawFisher_mulVec hadm cut hm hΔ hΔ',
    PricedGrammars.Skeleton.fisherInfo_eq_chartCoordJacobian hadm cut hm⟩

/-- **E-VI-20 (b), witness** (VI.20(b)). The pullback `DχᵀF_outDχ` couples rules: on
`R₁ → ⟨R₂⟩⟨R₂⟩ | ε, R₂ → ⟨R₁⟩⟨R₁⟩ | ε` at unit charge and equal shares, from `R₁`, it has a nonzero
entry between the coordinates of the two rules.

Reading: "is not block-diagonal" is read as the existence of this nonzero cross-rule entry on a
witness; full arm. -/
theorem witness_shareMixingGrammar_exists_cross_entry_ne_zero :
    ∃ a b : shareMixingGrammar.CoordIdx, a.1.1 ≠ b.1.1 ∧
      ((shareMixingGrammar.chartCoordJacobian false shareMixingGrammar.unitCharge
          shareMixingGrammar.equalShares)ᵀ *
          shareMixingGrammar.outputFisher false shareMixingGrammar.unitCharge
              shareMixingGrammar.equalShares 0 *
          shareMixingGrammar.chartCoordJacobian false shareMixingGrammar.unitCharge
            shareMixingGrammar.equalShares) a b ≠ 0 := by
  exact PricedGrammars.CrossRuleFisherWitness.exists_cross_entry_ne_zero

open Classical in
/-- **E-VI-21** (VI.21; cut arm by (C)).
Levenberg–Marquardt with damping bounded along the run, `0 < μ₀ ≤ damp t η ≤ μ₁`, and Armijo
search on `Obj` from any `η₀`, at every
charge, `Γ̄^tgt` finite: `Obj(η_t)` decreases monotonically; exactly one holds — (I) `η_t` is
bounded
modulo the gauge, every limit point is stationary, and where `J_res` has full row rank there the
residual is zero; (II) `η_t` is unbounded modulo the gauge, and along a subsequence `σ(η_t)`
converges to a closed share vector with productive support, the moment image converging and the
gradient's components along the vanishing shares tending to zero. Every iterate is safe.

Reading: the iteration is the library's `lmArmijoIter` on the priced skeleton, with a damping rule
`damp t η ≥ μ₀`, Armijo constant `c ∈ (0,1)` and backtracking ratio `β ∈ (0,1)`; "stationary" is a
zero `objectiveGradient`; full row rank is `rank J_res = |V|`; "productive support" is
`IsGatedClosedShare` on the priced skeleton; "exactly one" is `Xor`. The witnesses are
`witness_treeSkeleton_range_momentMap_unitCharge` (the achievable moment range) and
`cutIf_exists_damp_stall_not_xor` (the upper damping bound cannot be dropped).

Widened: the entries of `Γ̄^tgt` need not be positive. -/
theorem cutIf_lmArmijoIter_descent_xor_safe {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (Estar : V → ℝ)
    (damp : ℕ → G.ProdFun → ℝ) (μ₀ : ℝ) (hμ₀ : 0 < μ₀)
    (hdamp : ∀ t η, μ₀ ≤ damp t η) (μ₁ : ℝ) (hdamp₁ : ∀ t η, damp t η ≤ μ₁) (c β : ℝ)
    (hc0 : 0 < c) (hc1 : c < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (η₀ : G.ProdFun) :
    Antitone (fun t => (G.cutIf cut).solvedChargeObjective γ Estar
      ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀ t)) ∧
    Xor
      ((G.cutIf cut).IsBoundedModGauge
          ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀) ∧
        ∀ ηl : G.ProdFun,
          MapClusterPt ηl atTop ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀) →
          (G.cutIf cut).objectiveGradient γ Estar ηl = 0 ∧
          (((G.cutIf cut).residualJacobian γ ηl).rank = Fintype.card V →
            (G.cutIf cut).solvedChargeResidual γ Estar ηl = 0))
      (¬ (G.cutIf cut).IsBoundedModGauge
          ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ mbar : G.ProdFun,
          (G.cutIf cut).IsGatedClosedShare mbar ∧
          (∀ R (p : G.Production R), Tendsto (fun k => (G.cutIf cut).softmaxShare
            ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀ (φ k)) R p) atTop
              (𝓝 (mbar R p))) ∧
          (∃ Γl : V → ℝ, ∀ R, Tendsto (fun k => (G.cutIf cut).momentMap γ
            ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀ (φ k)) R) atTop
              (𝓝 (Γl R))) ∧
          ∀ R (p : G.Production R), mbar R p = 0 →
            Tendsto (fun k => (G.cutIf cut).objectiveGradient γ Estar
              ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀ (φ k)) ⟨R, p⟩) atTop
              (𝓝 0)) ∧
    ∀ t, PricesSafely G cut γ
      ((G.cutIf cut).softmaxShare
        ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀ t)) := by
  exact PricedGrammars.Skeleton.cutIf_lmArmijoIter_descent_xor_safe
    hadm cut Estar hμ₀ hdamp hdamp₁ hc0 hc1 hβ0 hβ1 η₀

/-- **E-VI-21, witness** (VI.21). On `A → ⟨A⟩⟨A⟩ | ε` at unit charge the achievable range of
`Γ̄(A)` over all share logits is `(1, ∞)`.

Reading: `treeGrammar` is `A → ε | ⟨A⟩⟨A⟩` (the same skeleton, productions in the other order);
the achievable range is the image of the moment map at `A`. -/
theorem witness_treeSkeleton_range_momentMap_unitCharge :
    Set.range (fun η : treeGrammar.ProdFun => treeGrammar.momentMap treeGrammar.unitCharge η ()) =
      Set.Ioi 1 := by
  exact BranchingDivergence.range_momentMap_unitCharge

open Classical in
/-- **E-VI-21, damping witness** (VI.21, "the upper bound is needed"). At every admissible
grammar, either arm, every real target vector, every positive floor `μ₀`, every Armijo
constant and
every backtracking ratio in `[0,1]`, from any start where the objective gradient does not vanish:
some damping rule `≥ μ₀` leaves the run bounded modulo the gauge with a non-stationary limit point,
and neither (I) nor (II) of `cutIf_lmArmijoIter_descent_xor_safe` holds. Without the upper damping
bound the dichotomy is false.

Reading: the two arms are those of `cutIf_lmArmijoIter_descent_xor_safe` verbatim; "neither holds"
is `¬ Xor` of the same two. The rule exhibited grows without bound, which is what makes the steps
summable. -/
theorem cutIf_exists_damp_stall_not_xor {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s
    : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (Estar : V → ℝ) (μ₀ : ℝ)
    (hμ₀ : 0 < μ₀) (c β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (η₀ : G.ProdFun)
    (hη₀ : (G.cutIf cut).objectiveGradient γ Estar η₀ ≠ 0) :
    ∃ damp : ℕ → G.ProdFun → ℝ, (∀ t η, μ₀ ≤ damp t η) ∧
      (G.cutIf cut).IsBoundedModGauge
          ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀) ∧
      (∃ ηl : G.ProdFun, MapClusterPt ηl atTop
            ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀) ∧
          (G.cutIf cut).objectiveGradient γ Estar ηl ≠ 0) ∧
    ¬ Xor
      ((G.cutIf cut).IsBoundedModGauge
          ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀) ∧
        ∀ ηl : G.ProdFun,
          MapClusterPt ηl atTop ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀) →
          (G.cutIf cut).objectiveGradient γ Estar ηl = 0 ∧
          (((G.cutIf cut).residualJacobian γ ηl).rank = Fintype.card V →
            (G.cutIf cut).solvedChargeResidual γ Estar ηl = 0))
      (¬ (G.cutIf cut).IsBoundedModGauge
          ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ mbar : G.ProdFun,
          (G.cutIf cut).IsGatedClosedShare mbar ∧
          (∀ R (p : G.Production R), Tendsto (fun k => (G.cutIf cut).softmaxShare
            ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀ (φ k)) R p) atTop
              (𝓝 (mbar R p))) ∧
          (∃ Γl : V → ℝ, ∀ R, Tendsto (fun k => (G.cutIf cut).momentMap γ
            ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀ (φ k)) R) atTop
              (𝓝 (Γl R))) ∧
          ∀ R (p : G.Production R), mbar R p = 0 →
            Tendsto (fun k => (G.cutIf cut).objectiveGradient γ Estar
              ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀ (φ k)) ⟨R, p⟩) atTop
              (𝓝 0)) := by
  exact PricedGrammars.Skeleton.cutIf_exists_damp_stall_not_xor
    hadm cut Estar hμ₀ c hβ0 hβ1 hη₀

open Classical in
/-- **E-VI-22 (a)** (VI.22(a); cut arm by (C)). Let
`Γ̄^tgt = Γ̄(η_true)` with `J_res` of full column rank on the gauge quotient, `σ_J > 0`. The
undamped
Newton or Gauss–Newton step with gain `α ∈ (0,1]` contracts the linearised error with factor
`ϱ_c = 1 − α` (independent of `ρ`, invariant under affine changes of coordinates preserving the
gauge); with damping `μ`, `ϱ_c = 1 − ασ_J²/(σ_J² + μ)`. A first-order step inherits `cond(∇²Obj)`.

Reading: the linearised iteration is the library's `noisyIterate` about `η_true` with zero noise, on
gauge-fixed errors; at zero residual Newton and Gauss–Newton linearise to the same map. Undamped:
the error is exactly `(1 − α)^t δ₀` at every real `α`, a factor that reads no `ρ`; and in the
coordinates of any affine map `A`, gauge-preserving or not, the error about `A(η_true)` is
`(1 − α)^t` times its first value. Damped (`μ > 0`): the flat Euclidean norm contracts by at most
`1 − ασ_J²/(σ_J² + μ)` per round. First-order step `δ ↦ δ − h·J_resᵀJ_res δ` (the Hessian at the
solution): for every step size `h`, of either sign, some gauge-fixed direction contracts by no more
than `(κ − 1)/(κ + 1)`, `κ` the condition number of `J_resᵀJ_res` on the gauge quotient (ratio of
the largest to the least squared gain).

Widened: the skeleton and the charge are any; admissibility is not assumed. -/
theorem cutIf_linearized_rates {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (γ : G.ProdFun) (cut : Bool) (ηtrue : G.ProdFun)
    (hrank : (G.cutIf cut).IsQuotientFullRank γ ηtrue)
    (hσ : 0 < (G.cutIf cut).quotientMinGain γ ηtrue) :
    (∀ α : ℝ, ∀ δ₀ : G.ProdFun, G.IsGaugeFixed δ₀ → ∀ t : ℕ,
      (G.cutIf cut).noisyIterate γ ηtrue 0 α δ₀ (fun _ => 0) t = (1 - α) ^ t • δ₀ ∧
        ∀ A : G.ProdFun →ᵃ[ℝ] G.ProdFun,
          A (fun R p => ηtrue R p +
              (G.cutIf cut).noisyIterate γ ηtrue 0 α δ₀ (fun _ => 0) t R p) - A ηtrue =
            (1 - α) ^ t • (A (ηtrue + δ₀) - A ηtrue)) ∧
    (∀ α μ : ℝ, 0 < α → α ≤ 1 → 0 < μ → ∀ δ₀ : G.ProdFun, G.IsGaugeFixed δ₀ → ∀ t : ℕ,
      Sigma.uncurry ((G.cutIf cut).noisyIterate γ ηtrue μ α δ₀ (fun _ => 0) (t + 1)) ⬝ᵥ
          Sigma.uncurry ((G.cutIf cut).noisyIterate γ ηtrue μ α δ₀ (fun _ => 0) (t + 1)) ≤
        (1 - α * (G.cutIf cut).quotientMinGain γ ηtrue ^ 2 /
            ((G.cutIf cut).quotientMinGain γ ηtrue ^ 2 + μ)) ^ 2 *
          (Sigma.uncurry ((G.cutIf cut).noisyIterate γ ηtrue μ α δ₀ (fun _ => 0) t) ⬝ᵥ
            Sigma.uncurry ((G.cutIf cut).noisyIterate γ ηtrue μ α δ₀ (fun _ => 0) t))) ∧
    (∀ h : ℝ, ∃ δ : (Σ R : V, (G.cutIf cut).Production R) → ℝ, δ ≠ 0 ∧
      (G.cutIf cut).IsGaugeFixed (Sigma.curry δ) ∧
      ((sSup ((G.cutIf cut).quotientGainSet
            ((G.cutIf cut).residualJacobian γ ηtrue)) /
          sInf ((G.cutIf cut).quotientGainSet
            ((G.cutIf cut).residualJacobian γ ηtrue)) - 1) /
        (sSup ((G.cutIf cut).quotientGainSet
            ((G.cutIf cut).residualJacobian γ ηtrue)) /
          sInf ((G.cutIf cut).quotientGainSet
            ((G.cutIf cut).residualJacobian γ ηtrue)) + 1)) ^ 2 * (δ ⬝ᵥ δ) ≤
        (δ - h • (((G.cutIf cut).residualJacobian γ ηtrue)ᵀ *
            (G.cutIf cut).residualJacobian γ ηtrue) *ᵥ δ) ⬝ᵥ
          (δ - h • (((G.cutIf cut).residualJacobian γ ηtrue)ᵀ *
            (G.cutIf cut).residualJacobian γ ηtrue) *ᵥ δ)) := by
  exact Skeleton.cutIf_linearized_rates G γ cut ηtrue hrank hσ

open Classical in
/-- **E-VI-22 (b)** (VI.22(b)). If each evaluation of `Γ̄` carried a mean-zero error of covariance
`Σ/n` (independent across rounds or not), the linearised iterates would settle at
`‖η_t − η_true‖ = O_p(√(tr Σ/(nσ_J²)))` within `O(log(1/radius)/log(1/ϱ_c))` rounds.

Reading: the linearised iterate is `noisyIterate` about `η_true` driven by the given errors `ξ n t`
(square integrable, centred, covariance `Σ/n` with `tr Σ > 0`; no independence is assumed), from a
gauge-fixed start, with damping `μ ≥ 0` and gain `α ∈ (0,1]`; the norm is the flat Euclidean norm.
`O_p(r_n)` is: for every tolerance `ε` a constant `K` with `P(‖δ_t‖ ≥ K·r_n) ≤ ε` for all `n`;
"within `O(log(1/radius)/log(1/ϱ_c))` rounds" is read as every round `t` at which the noiseless
contraction has reached the radius, `ϱ_c^t‖δ₀‖ ≤ r_n` (that is, `t ≥ log(‖δ₀‖/r_n)/log(1/ϱ_c)`). The
program evaluates `Γ̄` exactly; nothing here draws from an iterate.

Widened: the errors need not be mutually independent in `t`.

Widened: `P` is any measure, of mass one or not; the bound is on its values.

Widened: the skeleton and the charge are any; admissibility is not assumed. -/
theorem cutIf_noisyIterate_boundedInProbability {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (γ : G.ProdFun) (cut : Bool) (ηtrue : G.ProdFun)
    (hrank : (G.cutIf cut).IsQuotientFullRank γ ηtrue)
    (hσ : 0 < (G.cutIf cut).quotientMinGain γ ηtrue) (μ α : ℝ) (hμ : 0 ≤ μ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (δ₀ : G.ProdFun) (hδ₀ : G.IsGaugeFixed δ₀)
    (Sig : Matrix V V ℝ) (hSig : 0 < Sig.trace)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℕ → ℕ → Ω → V → ℝ)
    (hmem : ∀ n t R, MemLp (fun ω => ξ n t ω R) 2 P)
    (hmean : ∀ n t R, ∫ ω, ξ n t ω R ∂P = 0)
    (hcov : ∀ n t R S, covariance (fun ω => ξ n t ω R) (fun ω => ξ n t ω S) P = Sig R S / n) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ n t : ℕ, 0 < n →
      (1 - α * (G.cutIf cut).quotientMinGain γ ηtrue ^ 2 /
          ((G.cutIf cut).quotientMinGain γ ηtrue ^ 2 + μ)) ^ t *
          ‖WithLp.toLp 2 (Sigma.uncurry δ₀)‖ ≤
        Real.sqrt (Sig.trace / (n * (G.cutIf cut).quotientMinGain γ ηtrue ^ 2)) →
      P {ω | K * Real.sqrt (Sig.trace / (n * (G.cutIf cut).quotientMinGain γ ηtrue ^ 2)) ≤
          ‖WithLp.toLp 2 (Sigma.uncurry
            ((G.cutIf cut).noisyIterate γ ηtrue μ α δ₀ (fun t => ξ n t ω) t))‖} ≤
        ENNReal.ofReal ε := by
  exact Skeleton.cutIf_noisyIterate_boundedInProbability G γ cut ηtrue
    hrank hσ μ α hμ hα0 hα1 δ₀ hδ₀ Sig hSig P ξ hmem hmean hcov

open Classical in
/-- **E-VI-22 (c)** (VI.22(c)). Nonlinear local convergence: there is a gauge-invariant
neighbourhood of the orbit of `η_true` from which the undamped Gauss–Newton iteration (gain one)
converges to that orbit quadratically, Levenberg–Marquardt with `μ_t = O(‖e_{η_t}‖)` superlinearly,
and the gain-`α` iteration linearly with factor `1 − α`; every iterate is safe.

Reading: `Γ̄^tgt = Γ̄(η_true)`; iterations are the library's `lmIter` with damping `0` (gain one, or
gain `α ∈ (0,1]`) or a damping rule `0 ≤ μ_t ≤ K‖e_{η_t}‖`; the distance to the orbit is
`Metric.infDist` to the gauge orbit (sup norm on logits). Quadratic: distance → 0 and
`d_{t+1} ≤ C d_t²`; superlinear: `d_{t+1} ≤ e_t d_t` with `e_t → 0`; linear with factor `1 − α`:
eventually `d_{t+1} ≤ (1 − α + ε) d_t` for every `ε > 0`. The neighbourhood is an open,
gauge-invariant set containing `η_true`, chosen after `K` and `α`. "Every iterate is safe" is stated
for every iterate of every damping rule and gain. Full column rank of `J_res` at `η_true` on the
gauge quotient is assumed (`hrank`); convergence without it is not treated here (at constant rank it
is E-VI-28 (b)).

Widened: that the least gain on the gauge quotient is positive is not a separate hypothesis. -/
theorem cutIf_lmIter_localConvergence {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s :
    V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (ηtrue : G.ProdFun)
    (hrank : (G.cutIf cut).IsQuotientFullRank γ ηtrue)
    (α K : ℝ) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hK : 0 ≤ K) :
    ∃ U : Set G.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧
      (∀ η c, η ∈ U → (G.cutIf cut).gaugeShift η c ∈ U) ∧
      ∀ η₀ ∈ U,
        (Tendsto (fun t => Metric.infDist ((G.cutIf cut).lmIter γ
            ((G.cutIf cut).momentMap γ ηtrue) (fun _ _ => 0) 1 η₀ t)
            {η | (G.cutIf cut).IsGaugeShift ηtrue η}) atTop (𝓝 0) ∧
          ∃ C : ℝ, ∀ t, Metric.infDist ((G.cutIf cut).lmIter γ
              ((G.cutIf cut).momentMap γ ηtrue) (fun _ _ => 0) 1 η₀ (t + 1))
              {η | (G.cutIf cut).IsGaugeShift ηtrue η} ≤
            C * Metric.infDist ((G.cutIf cut).lmIter γ
              ((G.cutIf cut).momentMap γ ηtrue) (fun _ _ => 0) 1 η₀ t)
              {η | (G.cutIf cut).IsGaugeShift ηtrue η} ^ 2) ∧
        (∀ damp : ℕ → G.ProdFun → ℝ, (∀ t η, 0 ≤ damp t η ∧
            damp t η ≤ K * ‖(G.cutIf cut).solvedChargeResidual γ
              ((G.cutIf cut).momentMap γ ηtrue) η‖) →
          Tendsto (fun t => Metric.infDist ((G.cutIf cut).lmIter γ
              ((G.cutIf cut).momentMap γ ηtrue) damp 1 η₀ t)
              {η | (G.cutIf cut).IsGaugeShift ηtrue η}) atTop (𝓝 0) ∧
          ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ t, Metric.infDist ((G.cutIf cut).lmIter γ
              ((G.cutIf cut).momentMap γ ηtrue) damp 1 η₀ (t + 1))
              {η | (G.cutIf cut).IsGaugeShift ηtrue η} ≤
            e t * Metric.infDist ((G.cutIf cut).lmIter γ
              ((G.cutIf cut).momentMap γ ηtrue) damp 1 η₀ t)
              {η | (G.cutIf cut).IsGaugeShift ηtrue η}) ∧
        (Tendsto (fun t => Metric.infDist ((G.cutIf cut).lmIter γ
            ((G.cutIf cut).momentMap γ ηtrue) (fun _ _ => 0) α η₀ t)
            {η | (G.cutIf cut).IsGaugeShift ηtrue η}) atTop (𝓝 0) ∧
          ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, Metric.infDist ((G.cutIf cut).lmIter γ
              ((G.cutIf cut).momentMap γ ηtrue) (fun _ _ => 0) α η₀ (t + 1))
              {η | (G.cutIf cut).IsGaugeShift ηtrue η} ≤
            (1 - α + ε) * Metric.infDist ((G.cutIf cut).lmIter γ
              ((G.cutIf cut).momentMap γ ηtrue) (fun _ _ => 0) α η₀ t)
              {η | (G.cutIf cut).IsGaugeShift ηtrue η}) ∧
        ∀ (damp : ℕ → G.ProdFun → ℝ) (α' : ℝ) (t : ℕ), PricesSafely G cut γ
          ((G.cutIf cut).softmaxShare ((G.cutIf cut).lmIter γ
            ((G.cutIf cut).momentMap γ ηtrue) damp α' η₀ t)) := by
  exact Skeleton.cutIf_lmIter_localConvergence G s γ hadm cut ηtrue hrank α K hα0 hα1 hK

/-- **Witness skeleton** `A → ⟨A⟩⟨B⟩ | ε, B → ⟨A⟩ | ε` on `Fin 2`: at rule `0` the production `true`
references both rules once, at rule `1` it references rule `0` once; `false` is terminal at both.
The statement about it is `witness_criticalGraph_hessianCond_not_function_of_radius`. -/
def criticalGraph : Skeleton (Fin 2) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p then (if R = 0 then 1 else if S = 0 then 1 else 0) else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

open Classical in
/-- **E-VI-23** (VI.23). The conditioning of share
coordinates near criticality is not a function of `ρ`: on `A → ⟨A⟩⟨B⟩ | ε, B → ⟨A⟩ | ε` at unit
charge there are two curves of share vectors approaching a critical face along which `ρ → 1` and the
behaviour separates — along one, `cond(∇²Obj)` stays bounded while `‖(I − M)⁻¹‖` diverges; along the
other, `cond(∇²Obj)·(1 − ρ)⁴ → ¼`.

Reading: the curves are sequences of share logits (`softmaxShare` is onto the share vectors, so
this is no restriction); `ρ` is `Matrix.realRadius` of the mean matrix of the drawn rows;
`cond(∇²Obj)` is
`hessianCond`, the ratio of the largest to the least squared gain of `J_res` on the gauge quotient
(at a zero residual `∇²Obj = J_resᵀJ_res`). `‖(I − M)⁻¹‖` is read as the sum of the absolute
entries: on a fixed finite index all norms are equivalent, so divergence does not depend on the
choice, and `‖(I−M)⁻¹‖² → ∞` iff `‖(I−M)⁻¹‖ → ∞`. The first curve holds the second eigenvalue of `M`
at `−1/3`: `M` is a nonnegative `2×2` matrix, so its eigenvalues are real, `Matrix.realRadius M`
(the spectral radius) is its Perron root `ρ`, and the other eigenvalue is `trace M − ρ`, so this is
stated as `trace M − Matrix.realRadius M = −1/3` at every `k`. Full arm. The `(¼ + o(1))` is stated
as the limit of `cond·(1 − ρ)⁴`. JUNK VALUE: `hessianCond` reads `0` at a `J_res` of deficient rank,
so on the first curve the bound alone does not say that the rank is full. -/
theorem witness_criticalGraph_hessianCond_not_function_of_radius :
    (∃ η : ℕ → criticalGraph.ProdFun,
      (∀ k, (criticalGraph.meanMatrix (criticalGraph.chart criticalGraph.unitCharge
          (criticalGraph.softmaxShare (η k)))).trace - Matrix.realRadius (criticalGraph.meanMatrix
          (criticalGraph.chart criticalGraph.unitCharge (criticalGraph.softmaxShare (η k)))) =
          -1 / 3) ∧
      Tendsto (fun k => Matrix.realRadius (criticalGraph.meanMatrix
          (criticalGraph.chart criticalGraph.unitCharge
            (criticalGraph.softmaxShare (η k))))) atTop (𝓝 1) ∧
      (∃ K : ℝ, ∀ k, hessianCond criticalGraph false criticalGraph.unitCharge (η k) ≤ K) ∧
      Tendsto (fun k => ∑ R, ∑ S, |((1 : Matrix (Fin 2) (Fin 2) ℝ) -
          criticalGraph.meanMatrix (criticalGraph.chart criticalGraph.unitCharge
            (criticalGraph.softmaxShare (η k))))⁻¹ R S|) atTop atTop) ∧
    (∃ η : ℕ → criticalGraph.ProdFun,
      Tendsto (fun k => Matrix.realRadius (criticalGraph.meanMatrix
          (criticalGraph.chart criticalGraph.unitCharge
            (criticalGraph.softmaxShare (η k))))) atTop (𝓝 1) ∧
      Tendsto (fun k => hessianCond criticalGraph false criticalGraph.unitCharge (η k) *
          (1 - Matrix.realRadius (criticalGraph.meanMatrix
            (criticalGraph.chart criticalGraph.unitCharge
              (criticalGraph.softmaxShare (η k))))) ^ 4) atTop (𝓝 (1 / 4))) := by
  exact CriticalConditioning.criticalConditioning_witness

open Classical in
/-- **E-VI-23′, the three factors on grounded all-binary skeletons** (VI.23′).
On a grounded all-binary skeleton (every rule has two productions, one of them, `t(R)`,
referencing no rule), at every charge and every logit vector `η`, `J_res` on the gauge quotient is
`(I − J)⁻¹ diag(β)` with `β_R = P(t(R)|R)(Γ̄(R) − γ(t(R)))`, so
`κ_res/(s_P s_{Γ̄}) ≤ cond(J_res) ≤ κ_res s_P s_{Γ̄}`, `κ_res` the condition number of `(I − J)⁻¹`
and
`s_P`, `s_{Γ̄}` the spreads (largest over smallest) of `P(t(R)|R)` and of `|Γ̄(R) − γ(t(R))|` over
the rules, when every `β_R ≠ 0`.

Reading: "grounded all-binary" is two maps `t r : ∀ R, G.Production R` with `t R ≠ r R`, every
production
`t R` or `r R`, and `t R` referencing no rule. Every object is read on the priced skeleton
`H = G.cutIf cut` (for `cut = false`, `G`): `P = H.chart γ m` at `m = σ(η)`,
`Γ̄ = H.momentMap γ η`, `J = H.solverJacobian γ m`, `J_res = H.residualJacobian γ η`. "On the gauge
quotient" is read through the coordinate `r(R)` of each rule (the column of `t(R)` is its
negative): the column of `J_res` at `r(R)` is the `R`-th column of `(I − J)⁻¹ diag(β)`. The
condition numbers enter squared: `cond(J_res)²` is `hessianCond` (as in
`witness_criticalGraph_hessianCond_not_function_of_radius`) and `κ_res²` is
`Matrix.GaussNewton.condSq ((1 − J)⁻¹)`; the spreads enter as every pair of lower and upper bounds
`a ≤ P(t(R)|R) ≤ A`, `b ≤ |Γ̄(R) − γ(t(R))| ≤ B` (so `s_P ≤ A/a`, `s_{Γ̄} ≤ B/b`, with equality
at the extrema), which implies, and at the extrema is, the clause's form; `a, b > 0` give every
`β_R ≠ 0`, the clause's condition for the bound. The cut arm is included
(the cut skeleton of a grounded all-binary skeleton is one). -/
theorem cutIf_residualJacobian_factors {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s :
    V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (η : G.ProdFun)
    (t r : ∀ R, G.Production R) (htr : ∀ R, t R ≠ r R) (hbin : ∀ R (q : G.Production R), q = t R ∨ q
        = r R)
    (hterm : ∀ R S, G.mult R (t R) S = 0) :
    (∀ S R, (G.cutIf cut).residualJacobian γ η S ⟨R, r R⟩ =
      ((1 - (G.cutIf cut).solverJacobian γ ((G.cutIf cut).softmaxShare η))⁻¹ *
        Matrix.diagonal (fun R' => (G.cutIf cut).chart γ
            ((G.cutIf cut).softmaxShare η) R' (t R') *
          ((G.cutIf cut).momentMap γ η R' - γ R' (t R')))) S R) ∧
    ∀ a A b B : ℝ, 0 < a → 0 < b →
      (∀ R, a ≤ (G.cutIf cut).chart γ ((G.cutIf cut).softmaxShare η) R (t R) ∧
        (G.cutIf cut).chart γ ((G.cutIf cut).softmaxShare η) R (t R) ≤ A) →
      (∀ R, b ≤ |(G.cutIf cut).momentMap γ η R - γ R (t R)| ∧
        |(G.cutIf cut).momentMap γ η R - γ R (t R)| ≤ B) →
      hessianCond G cut γ η ≤ Matrix.GaussNewton.condSq
          ((1 - (G.cutIf cut).solverJacobian γ
            ((G.cutIf cut).softmaxShare η))⁻¹) * (A * B / (a * b)) ^ 2 ∧
        Matrix.GaussNewton.condSq ((1 - (G.cutIf cut).solverJacobian γ
            ((G.cutIf cut).softmaxShare η))⁻¹) * (a * b / (A * B)) ^ 2 ≤
          hessianCond G cut γ η := by
  exact Skeleton.cutIf_residualJacobian_factors hadm cut η t r htr hbin hterm

/-- **Witness skeleton** `S → ⟨A⟩⟨B⟩ | ε, A → ⟨A⟩ | ε, B → ⟨B⟩ | ε` on `Fin 3` (`S = 0`, `A = 1`,
`B = 2`): production `true` is `⟨A⟩⟨B⟩` at `S` and the self-reference at `A` and at `B`; `false` is
terminal at every rule. On it `s_{Γ̄}` diverges alone
(`witness_spreadSolvedChargeGraph_tendsto_hessianCond`). -/
def spreadSolvedChargeGraph : Skeleton (Fin 3) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p then (if R = 0 then (if S = 0 then 0 else 1) else (if S = R then 1 else 0))
    else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **Witness skeleton** `S → ⟨A⟩ | ε, A → ⟨B⟩ | ε, B → ⟨B⟩ | ε` on `Fin 3` (`S = 0`, `A = 1`,
`B = 2`): production `true` references the next rule once (`B` itself at `B`); `false` is terminal
at every rule. On it `s_P` diverges alone (`witness_spreadPGraph_tendsto_hessianCond`). -/
def spreadPGraph : Skeleton (Fin 3) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p then (if S.val = min (R.val + 1) 2 then 1 else 0) else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **Witness skeleton** `A → ⟨B⟩ | ε, B → ⟨A⟩ | ε` on `Fin 2`: production `true` references the
other rule once, `false` is terminal. On it `κ_res` diverges alone
(`witness_resolventGraph_tendsto_hessianCond`). -/
def resolventGraph : Skeleton (Fin 2) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p then (if S = R then 0 else 1) else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **Witness skeleton** `A → ⟨A⟩⟨B⟩ | ε, B → ⟨B⟩ | ε` on `Fin 2` (`A = 0`, `B = 1`): production
`true` references both rules once at `A` and `B` once at `B`; `false` is terminal. On it two factors
cancel (`witness_cancelGraph_hessianCond_bounded`). -/
def cancelGraph : Skeleton (Fin 2) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p then (if R = 0 then 1 else (if S = 1 then 1 else 0)) else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **E-VI-23′, witness: `s_{Γ̄}` diverges alone** (VI.23′). On
`S → ⟨A⟩⟨B⟩|ε, A → ⟨A⟩|ε, B → ⟨B⟩|ε` at the unit charge, every output
`(1/2, 1/2), (1/2, 1/2), (ε, 1 − ε)` (`ε ∈ (0, 1)`) is the pricing output of some share vector;
along every sequence of such share vectors with `ε → 0`, the spread `s_{Γ̄}` of `|Γ̄(R) − γ(t(R))|`
diverges while the spread `s_P` of `P(t(R)|R)` and `κ_res` stay bounded, and `cond(J_res)`
diverges.

Reading: rows are listed reference production first (`true`), terminal second (`false`, the `t(R)`
of every rule). Share vectors are reached through logits (`softmaxShare` is onto the share vectors);
`Γ̄ = momentMap`, `P = chart`, `J = solverJacobian` at the unit charge on the full arm. `s_{Γ̄} → ∞`
is the ratio at `A` over `B` tending to `∞`; a bounded spread is a uniform bound on every ratio
between two rules; `κ_res` bounded is `condSq ((1 − J)⁻¹)` bounded; `cond(J_res) → ∞` is
`hessianCond → ∞` (it is stated, although it follows from the bounds by the three factors). No
particular curve is chosen: the statement quantifies over every sequence of share vectors with these
outputs and `ε → 0`. -/
theorem witness_spreadSolvedChargeGraph_tendsto_hessianCond :
    (∀ e : ℝ, 0 < e → e < 1 → ∃ η : spreadSolvedChargeGraph.ProdFun,
      spreadSolvedChargeGraph.chart spreadSolvedChargeGraph.unitCharge
          (spreadSolvedChargeGraph.softmaxShare η) =
        fun R p => if (show Bool from p) then (if R = 2 then e else 1 / 2)
          else (if R = 2 then 1 - e else 1 / 2)) ∧
    ∀ (η : ℕ → spreadSolvedChargeGraph.ProdFun) (e : ℕ → ℝ), (∀ n, 0 < e n ∧ e n < 1) →
      Tendsto e atTop (𝓝 0) →
      (∀ n, spreadSolvedChargeGraph.chart spreadSolvedChargeGraph.unitCharge
          (spreadSolvedChargeGraph.softmaxShare (η n)) =
        fun R p => if (show Bool from p) then (if R = 2 then e n else 1 / 2)
          else (if R = 2 then 1 - e n else 1 / 2)) →
      Tendsto (fun n => |spreadSolvedChargeGraph.momentMap spreadSolvedChargeGraph.unitCharge (η n)
          1 - 1| /
          |spreadSolvedChargeGraph.momentMap spreadSolvedChargeGraph.unitCharge (η n) 2 - 1|) atTop
              atTop ∧
      (∃ K : ℝ, ∀ n R R', spreadSolvedChargeGraph.chart spreadSolvedChargeGraph.unitCharge
          (spreadSolvedChargeGraph.softmaxShare (η n)) R false /
        spreadSolvedChargeGraph.chart spreadSolvedChargeGraph.unitCharge
          (spreadSolvedChargeGraph.softmaxShare (η n)) R' false ≤ K) ∧
      (∃ K : ℝ, ∀ n, Matrix.GaussNewton.condSq ((1 - spreadSolvedChargeGraph.solverJacobian
          spreadSolvedChargeGraph.unitCharge (spreadSolvedChargeGraph.softmaxShare (η n)))⁻¹) ≤ K) ∧
      Tendsto (fun n => hessianCond spreadSolvedChargeGraph false spreadSolvedChargeGraph.unitCharge
          (η n))
        atTop atTop := by
  exact FactorWitness.SpreadSolvedCharge.spreadSolvedCharge_witness

/-- **E-VI-23′, witness: `s_P` diverges alone** (VI.23′). On
`S → ⟨A⟩|ε, A → ⟨B⟩|ε, B → ⟨B⟩|ε` at the unit charge, every output
`(1/2, 1/2), (1 − ε, ε), (1/2, 1/2)` (`ε ∈ (0, 1)`) is the pricing output of some share vector;
along every sequence of such share vectors with `ε → 0`, the spread `s_P` of `P(t(R)|R)` diverges
while the spread `s_{Γ̄}` of `|Γ̄(R) − γ(t(R))|` and `κ_res` stay bounded, and `cond(J_res)`
diverges.

Reading: as in `witness_spreadSolvedChargeGraph_tendsto_hessianCond`; `s_P → ∞` is the ratio of
`P(t|S)` over `P(t|A)` tending to `∞`. -/
theorem witness_spreadPGraph_tendsto_hessianCond :
    (∀ e : ℝ, 0 < e → e < 1 → ∃ η : spreadPGraph.ProdFun,
      spreadPGraph.chart spreadPGraph.unitCharge (spreadPGraph.softmaxShare η) =
        fun R p => if (show Bool from p) then (if R = 1 then 1 - e else 1 / 2)
          else (if R = 1 then e else 1 / 2)) ∧
    ∀ (η : ℕ → spreadPGraph.ProdFun) (e : ℕ → ℝ), (∀ n, 0 < e n ∧ e n < 1) →
      Tendsto e atTop (𝓝 0) →
      (∀ n, spreadPGraph.chart spreadPGraph.unitCharge
          (spreadPGraph.softmaxShare (η n)) =
        fun R p => if (show Bool from p) then (if R = 1 then 1 - e n else 1 / 2)
          else (if R = 1 then e n else 1 / 2)) →
      Tendsto (fun n => spreadPGraph.chart spreadPGraph.unitCharge
          (spreadPGraph.softmaxShare (η n)) 0 false /
        spreadPGraph.chart spreadPGraph.unitCharge
          (spreadPGraph.softmaxShare (η n)) 1 false) atTop atTop ∧
      (∃ K : ℝ, ∀ n R R', |spreadPGraph.momentMap spreadPGraph.unitCharge (η n) R - 1| /
          |spreadPGraph.momentMap spreadPGraph.unitCharge (η n) R' - 1| ≤ K) ∧
      (∃ K : ℝ, ∀ n, Matrix.GaussNewton.condSq ((1 - spreadPGraph.solverJacobian
          spreadPGraph.unitCharge (spreadPGraph.softmaxShare (η n)))⁻¹) ≤ K) ∧
      Tendsto (fun n => hessianCond spreadPGraph false spreadPGraph.unitCharge (η n))
        atTop atTop := by
  exact FactorWitness.SpreadP.spreadP_witness

/-- **E-VI-23′, witness: `κ_res` diverges alone** (VI.23′). On `A → ⟨B⟩|ε, B → ⟨A⟩|ε` at
the unit charge, every output `(1 − ε, ε)` at both rules (`ε ∈ (0, 1)`) is the pricing output of
some share vector; along every sequence of such share vectors with `ε → 0`, `κ_res` diverges while
the spreads `s_P` and `s_{Γ̄}` stay bounded, and `cond(J_res)` diverges.

Reading: as in `witness_spreadSolvedChargeGraph_tendsto_hessianCond` (reference production first,
terminal second); `κ_res → ∞` is `condSq ((1 − J)⁻¹) → ∞`. -/
theorem witness_resolventGraph_tendsto_hessianCond :
    (∀ e : ℝ, 0 < e → e < 1 → ∃ η : resolventGraph.ProdFun,
      resolventGraph.chart resolventGraph.unitCharge (resolventGraph.softmaxShare η) =
        fun _ p => if (show Bool from p) then 1 - e else e) ∧
    ∀ (η : ℕ → resolventGraph.ProdFun) (e : ℕ → ℝ), (∀ n, 0 < e n ∧ e n < 1) →
      Tendsto e atTop (𝓝 0) →
      (∀ n, resolventGraph.chart resolventGraph.unitCharge
          (resolventGraph.softmaxShare (η n)) =
        fun _ p => if (show Bool from p) then 1 - e n else e n) →
      Tendsto (fun n => Matrix.GaussNewton.condSq ((1 - resolventGraph.solverJacobian
          resolventGraph.unitCharge (resolventGraph.softmaxShare (η n)))⁻¹))
        atTop atTop ∧
      (∃ K : ℝ, ∀ n R R', resolventGraph.chart resolventGraph.unitCharge
          (resolventGraph.softmaxShare (η n)) R false /
        resolventGraph.chart resolventGraph.unitCharge
          (resolventGraph.softmaxShare (η n)) R' false ≤ K) ∧
      (∃ K : ℝ, ∀ n R R',
        |resolventGraph.momentMap resolventGraph.unitCharge (η n) R - 1| /
          |resolventGraph.momentMap resolventGraph.unitCharge (η n) R' - 1| ≤ K) ∧
      Tendsto (fun n => hessianCond resolventGraph false resolventGraph.unitCharge (η n))
        atTop atTop := by
  exact FactorWitness.Resolvent.resolvent_witness

/-- **E-VI-23′, witness: two factors cancel** (VI.23′). On `A → ⟨A⟩⟨B⟩|ε, B → ⟨B⟩|ε` at the
unit charge there is a sequence of share vectors along which `B`'s terminal output tends to `0`,
the terminal-output spread `s_P` and `κ_res` diverge together, and `cond(J_res)` stays bounded.

Reading: as in `witness_spreadSolvedChargeGraph_tendsto_hessianCond`; `s_P → ∞` is the ratio of
`P(t|A)` over `P(t|B)` tending to `∞`; `cond(J_res)` bounded is `hessianCond` bounded. JUNK VALUE:
`hessianCond` reads `0` at a `J_res` of deficient rank, so the bound alone does not say that the
rank is full along the sequence. The statement asks for one such sequence; it does not fix `A`'s
row. -/
theorem witness_cancelGraph_hessianCond_bounded :
    ∃ η : ℕ → cancelGraph.ProdFun,
      Tendsto (fun n => cancelGraph.chart cancelGraph.unitCharge
          (cancelGraph.softmaxShare (η n)) 1 false) atTop (𝓝 0) ∧
      Tendsto (fun n => cancelGraph.chart cancelGraph.unitCharge
          (cancelGraph.softmaxShare (η n)) 0 false /
        cancelGraph.chart cancelGraph.unitCharge
          (cancelGraph.softmaxShare (η n)) 1 false) atTop atTop ∧
      Tendsto (fun n => Matrix.GaussNewton.condSq ((1 - cancelGraph.solverJacobian
          cancelGraph.unitCharge (cancelGraph.softmaxShare (η n)))⁻¹))
        atTop atTop ∧
      ∃ K : ℝ, ∀ n,
        hessianCond cancelGraph false cancelGraph.unitCharge (η n) ≤ K := by
  exact FactorWitness.Cancel.cancel_witness

/-! ### Targets in expected counts, tempered shares, shrinking toward a base -/

/-- **E-VI-24 (a), (b), (c), (f)** (VI.24; cut arm VI.24(f)). Let `N > 0` be an expected-count
target at a charge `γ`. (a) Feasibility is a flow check: some priced grammar at `γ` has expected
production uses `N` per derivation from `s` iff `N` conserves flow with root mass `𝟙_s`. (b) Then
the share vector is unique: `m^N = 𝔪_{Γ̄_N}[N]` with `Γ̄_N` the solution of the count system of `N`,
`m^N_p = n_R N(p) γ_{Γ̄_N}(p)/(N(R)Γ̄_N(R))`, and `Γ̄_{γ,m^N} = Γ̄_N`. (c) For `N ≥ 0` conserving
flow and anchored, the support is productive, the grammar is the mask's, and rules with `N(R) = 0`
take `m⁰`.

Reading: "some priced grammar at `γ`" is a share vector at `γ` on the priced skeleton; expected uses
are lower integrals of `useCount` under the law at `(γ, m)` on `G` (the flow check is on `G`, clause
(f)); `Γ̄_N` is the library's `countSystemSolution` and `m^N` the library's `countSystemShares` of
the priced skeleton (for `N > 0` every rule has `N(R) > 0`, so `m⁰` does not enter (b)). In (c) "the
grammar is the mask's" is: the closed share vector `m^N` prices by its mask and its law has expected
uses `N`. Partial targets are `countTarget_linearConstraints`, frequency targets
`frequencyTarget_attainment`. -/
theorem countTarget_closedForm {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) :
    (∀ N : G.ProdFun, G.IsCountTarget N →
      ((∃ m : G.ProdFun, G.IsShareVector m ∧ ∀ R (p : G.Production R),
          ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ m s = ENNReal.ofReal (N R p)) ↔
        G.ConservesFlow N (Pi.single s 1))) ∧
    (∀ N : G.ProdFun, G.IsCountTarget N → G.ConservesFlow N (Pi.single s 1) →
      (∀ m : G.ProdFun, G.IsShareVector m → (∀ R (p : G.Production R),
          ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ m s = ENNReal.ofReal (N R p)) →
        m = (G.cutIf cut).countSystemShares γ m0 N) ∧
      G.IsShareVector ((G.cutIf cut).countSystemShares γ m0 N) ∧
      (∀ R (p : G.Production R), ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞)
          ∂G.shareLaw cut γ ((G.cutIf cut).countSystemShares γ m0 N) s =
        ENNReal.ofReal (N R p)) ∧
      (∀ R (p : G.Production R), (G.cutIf cut).countSystemShares γ m0 N R p =
        G.n R * N R p * (G.cutIf cut).prodChargeFun γ
            ((G.cutIf cut).countSystemSolution γ N) R p /
          (G.ruleMass N R * (G.cutIf cut).countSystemSolution γ N R)) ∧
      (G.cutIf cut).chargedLfp γ ((G.cutIf cut).countSystemShares γ m0 N) =
        (G.cutIf cut).countSystemSolution γ N) ∧
    (∀ N : G.ProdFun, G.ConservesFlow N (Pi.single s 1) → G.IsAnchored N (Pi.single s 1) →
      (G.cutIf cut).IsGatedClosedShare ((G.cutIf cut).countSystemShares γ m0 N) ∧
      PricesByMask G cut γ ((G.cutIf cut).countSystemShares γ m0 N) ∧
      (∀ R (p : G.Production R), ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞)
          ∂G.shareLaw cut γ ((G.cutIf cut).countSystemShares γ m0 N) s =
        ENNReal.ofReal (N R p)) ∧
      (∀ R, G.ruleMass N R = 0 → ∀ p : G.Production R,
        (G.cutIf cut).countSystemShares γ m0 N R p = m0 R p)) := by
  exact (Skeleton.countTarget_closedForm s γ hadm cut m0 hm0).imp_right (And.imp_right
    fun h N hflow hanc => match h N hflow hanc with
      | ⟨h1, h2, h3, h4⟩ => ⟨h1, ⟨_, h2⟩, h3, h4⟩)

/-- **E-VI-24 (d)** (VI.24(d)). Partial targets (values fixed on some productions, or
linear constraints): the attainable grammars are the images under (b) of the positive solutions of
the flow equations with the constraints — a linear feasibility problem.

Reading: the constraints are a finite family of linear inequalities `Σ_{R,p} a_i(p) N(p) ≤ b_i`
(equalities, in particular fixed values, are pairs of inequalities); "attainable grammars" is the
set of share vectors at `γ` whose expected uses satisfy the constraints; an infeasible target is one
with no such share vector. -/
theorem countTarget_linearConstraints {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s :
    V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (k : ℕ) (a : Fin k → G.ProdFun) (b : Fin k → ℝ) :
    {m : G.ProdFun | G.IsShareVector m ∧ ∃ N : G.ProdFun,
        (∀ R (p : G.Production R), ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ m s =
          ENNReal.ofReal (N R p)) ∧
        ∀ i, ∑ R, ∑ p : G.Production R, a i R p * N R p ≤ b i} =
      (fun N => (G.cutIf cut).countSystemShares γ m0 N) ''
        {N : G.ProdFun | G.IsCountTarget N ∧ G.ConservesFlow N (Pi.single s 1) ∧
          ∀ i, ∑ R, ∑ p : G.Production R, a i R p * N R p ≤ b i} := by
  exact Skeleton.countTarget_linearConstraints s γ hadm cut m0 hm0 k a b

/-- **E-VI-24 (e)** (VI.24(e)). Frequency targets (`f(R) = Σ_{p∈R} f(p)`): `f` is
attained
at some finite expected size iff `f(R) = Σ_q f(q)c_q(R)` at every `R ≠ s` and
`a_f = f(s) − Σ_q f(q)c_q(s) > 0`; then the expected size is `1/a_f` and `N = f/a_f`. Targets with
`a_f = 0` are attained by no admissible grammar, and approached only as size diverges.

Reading: `f` attained by a share vector `m` at `γ` means finite expected size `𝔼|τ|` and expected
uses `f·𝔼|τ|` (the expected share of nodes applying each production is `f`); "approached" is
convergence of these ratios `𝔼 uses/𝔼|τ|` to `f` along a sequence of share vectors; The case
`a_f = 0` is the singular point of Boltzmann tuning. Neither the flow balance nor finite expected
size is asked beside attainment or `a_f = 0`: a share vector whose uses are `f·𝔼|τ|` has finite
expected size, `a_f > 0` and the balance. -/
theorem frequencyTarget_attainment {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (f : G.ProdFun)
    (hf : G.IsFrequencyTarget f) :
    ((∃ m : G.ProdFun, G.IsShareVector m ∧
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂G.shareLaw cut γ m s < ⊤ ∧
        ∀ R (p : G.Production R), ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ m s =
          ENNReal.ofReal (f R p) * ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂G.shareLaw cut γ m s) ↔
      (∀ R, R ≠ s → G.ruleMass f R = G.countInflow f R) ∧ 0 < G.frequencyRootMass f s) ∧
    (∀ m : G.ProdFun, G.IsShareVector m →
        (∀ R (p : G.Production R), ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ m s =
          ENNReal.ofReal (f R p) * ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂G.shareLaw cut γ m s) →
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂G.shareLaw cut γ m s =
            ENNReal.ofReal (1 / G.frequencyRootMass f s) ∧
          ∀ R (p : G.Production R), ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ m s =
            ENNReal.ofReal (G.frequencyTargetCounts f s R p)) ∧
    (G.frequencyRootMass f s = 0 →
      (∀ m : G.ProdFun, G.IsShareVector m →
        ¬ (∀ R (p : G.Production R), ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ m s =
            ENNReal.ofReal (f R p) * ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
              ∂G.shareLaw cut γ m s)) ∧
      ∀ mseq : ℕ → G.ProdFun, (∀ k, G.IsShareVector (mseq k)) →
        (∀ R (p : G.Production R), Tendsto (fun k =>
            (∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ (mseq k) s).toReal /
              (∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂G.shareLaw cut γ (mseq k) s).toReal)
            atTop (𝓝 (f R p))) →
        Tendsto (fun k => ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
          ∂G.shareLaw cut γ (mseq k) s) atTop (𝓝 ⊤)) := by
  exact Skeleton.frequencyTarget_attainment s γ hadm cut f hf

/-- **E-VI-25 (a), (b)** (VI.25(a), (b); cut arm by clause (C)). For a share vector `m⁰`, any
production function `m` and a charge `γ`: `m^T` is a strictly positive share vector for every
`T > 0`, safe at every temperature, and `T ↦ P_{γ,m^T}` is C¹ on `(0, ∞)`; `m^T → m⁰` as `T → ∞`
(equal shares at `m⁰ = 𝟙`).

Reading: `m^T` is the library's `temperedShares m⁰ T m`; the law is the drawn rows. The
real-analytic clause of (a) is `analyticOnNhd_drawnChart_temperedShares`; "equal shares at `m⁰ = 𝟙`"
is the instance `m⁰ = 𝟙` of (b).

Widened: `m` need not be a share vector.

Kept, though the proof does not read it: `0 < T`. A temperature is positive; at zero there are no
tempered shares. -/
theorem temperedShares_safe {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) :
    (∀ T : ℝ, 0 < T → G.IsShareVector (G.temperedShares m0 T m) ∧
      PricesSafely G cut γ (G.temperedShares m0 T m)) ∧
    ContDiffOn ℝ 1 (fun T : ℝ => G.drawnChart cut γ (G.temperedShares m0 T m)) (Set.Ioi 0) ∧
    (∀ R (p : G.Production R), Tendsto (fun T => G.temperedShares m0 T m R p) atTop (𝓝 (m0 R p)))
        := by
  exact Skeleton.temperedShares_safe hadm cut hm0

/-- **E-VI-25 (a), real-analytic clause** (VI.25(a)). `T ↦ P_{γ,m^T}` is
real-analytic on
`(0, ∞)`.

Reading: `AnalyticOnNhd` on `Set.Ioi 0`.

Widened: `m` and `m⁰` need not be share vectors. -/
theorem analyticOnNhd_drawnChart_temperedShares {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m m0 : G.ProdFun) :
    AnalyticOnNhd ℝ (fun T : ℝ => G.drawnChart cut γ (G.temperedShares m0 T m)) (Set.Ioi 0) := by
  exact Skeleton.analyticOnNhd_drawnChart_temperedShares hadm cut m m0

open Classical in
/-- **E-VI-25 (c)** (VI.25(c)). As `T → 0`, `m^T` converges to the closed share vector supported on
`argmax_{p∈R} m_p/m⁰_p`; if that support is productive the pricing converges to its mask's
(I.24(b)), otherwise the solved charges diverge (I.24(c)) — a face only in the limit.

Reading: `T → 0` is `T → 0⁺`; the limit is some closed share vector with exactly the argmax support
(its values on the argmax are not named by the clause); productivity is read on the priced skeleton;
"the pricing converges to its mask's" is convergence of the drawn rows to the re-priced output of
the limit; "the solved charges diverge" is `max_R Γ̄_{γ,m^T}(R) → ∞`; "a face only in the limit" is
E-VI-25 (a) at each `T > 0`. -/
theorem temperedShares_zero_limit {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m m0 : G.ProdFun)
    (hm : G.IsShareVector m) (hm0 : G.IsShareVector m0) :
    ∃ mbar : G.ProdFun, ∃ hmbar : G.IsClosedShare mbar,
      (∀ R, G.supportMask mbar R =
        Finset.univ.filter fun p : G.Production R => ∀ q : G.Production R, m R q / m0 R q ≤ m R p
            / m0 R p) ∧
      (∀ R (p : G.Production R),
        Tendsto (fun T => G.temperedShares m0 T m R p) (𝓝[>] 0) (𝓝 (mbar R p))) ∧
      (((G.cutIf cut).maskSub
          ((G.cutIf cut).supportOf mbar hmbar.2.isKeptSet_supportMask)).Productive →
        ∀ R (p : G.Production R), Tendsto (fun T => G.drawnChart cut γ (G.temperedShares m0 T m) R
            p)
          (𝓝[>] 0) (𝓝 ((G.cutIf cut).repricedOutput γ mbar R p))) ∧
      (¬ ((G.cutIf cut).maskSub
          ((G.cutIf cut).supportOf mbar hmbar.2.isKeptSet_supportMask)).Productive →
        Tendsto (fun T => ⨆ R,
            (G.cutIf cut).chargedLfp γ (G.temperedShares m0 T m) R)
          (𝓝[>] 0) atTop) := by
  exact Skeleton.temperedShares_zero_limit hadm cut hm hm0

/-- **E-VI-25 (d)** (VI.25(d)). At `m⁰ = 𝟙` and a lexical rule with equal token charges,
`P(t|L) ∝ m_t`, so share tempering is exactly row tempering there; elsewhere it is not.

Reading: a lexical rule `L` has only referenceless productions, with one common charge `u > 0`;
`P(t|L) ∝ m_t` is `P(t|L) = m_t/n_L`; row tempering of a row `P` is `P^{1/T}/Σ P^{1/T}` (real
power); "elsewhere it is not" is read as a witness on `treeGrammar` at unit charge (not in
general), not as a claim at every other rule.

Kept, though the proof does not read it: `0 < T`. A temperature is positive; at zero there are no
tempered shares. -/
theorem temperedShares_eq_rowTemper_of_referenceless {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m : G.ProdFun)
    (hm : G.IsShareVector m) (L : V) (hL : ∀ (p : G.Production L) (S : V), G.mult L p S = 0) (u : ℝ)
    (hu : ∀ p : G.Production L, γ L p = u) :
    (∀ p : G.Production L, G.drawnChart cut γ m L p = m L p / G.n L) ∧
    (∀ T : ℝ, 0 < T → ∀ p : G.Production L,
      G.drawnChart cut γ (G.temperedShares G.equalShares T m) L p =
        G.drawnChart cut γ m L p ^ (1 / T) / ∑ q : G.Production L, G.drawnChart cut γ m L q ^ (1
            / T)) ∧
    (∃ (m' : treeGrammar.ProdFun) (T : ℝ), treeGrammar.IsShareVector m' ∧ 0 < T ∧
      ∃ p : treeGrammar.Production (), treeGrammar.chart treeGrammar.unitCharge
          (treeGrammar.temperedShares treeGrammar.equalShares T m') () p ≠
        treeGrammar.chart treeGrammar.unitCharge m' () p ^ (1 / T) /
          ∑ q : treeGrammar.Production (),
            treeGrammar.chart treeGrammar.unitCharge m' () q ^ (1 / T)) := by
  exact ⟨(temperedShares_referenceless hadm cut hm hL hu).1,
    (temperedShares_referenceless hadm cut hm hL hu).2, treeSkeleton_temper_ne_rowTemper⟩

/-- **E-VI-25 (e)** (VI.25(e)). Chart dependence: the family is read in the chart of the
charge in force; proportional charges give the same tempered laws (I.18).

Reading: the tempered law of `Q`, `Q⁰` (any production functions, the proper, strictly positive,
subcritical laws among them) at charge `γ` and any real `T` is the drawn rows at `(γ, m^T)` with
`m = χ_γ⁻¹(Q)`, `m⁰ = χ_γ⁻¹(Q⁰)` (the chart's read-off on the priced skeleton). At charges that are
not proportional the same law has different shares (I.21(b)).

Widened: `γ` need not be admissible, `Q` and `Q⁰` need not be proper, strictly positive or
subcritical, and `T` need not be positive. -/
theorem drawnChart_temperedShares_chartInv_smul {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (γ : G.ProdFun) (cut : Bool) (Q Q0 : G.ProdFun) (lam T : ℝ) (hlam : 0 < lam) :
    G.drawnChart cut (fun R p => lam * γ R p)
        (G.temperedShares ((G.cutIf cut).chartInv (fun R p => lam * γ R p) Q0) T
          ((G.cutIf cut).chartInv (fun R p => lam * γ R p) Q)) =
      G.drawnChart cut γ
        (G.temperedShares ((G.cutIf cut).chartInv γ Q0) T
          ((G.cutIf cut).chartInv γ Q)) := by
  exact Skeleton.drawnChart_temperedShares_chartInv_smul cut Q Q0 hlam T

/-- **E-VI-25 (d), any base** (VI.25(d)). At a lexical rule `L` with token charges `u`
and any base `m⁰`: `P(t|L) ∝ m_t/u(t)` and `P⁰(t|L) ∝ m⁰_t/u(t)`, so
`P^T(t|L) ∝ P⁰(t|L)·(P(t|L)/P⁰(t|L))^{1/T}` — share tempering is row tempering about the base's
output row, at every base and every token charge; the tempering about the uniform row is the case
`P⁰` uniform.

Reading: a lexical rule `L` has only referenceless productions; the token charges are the charges
`γ L t` of its productions (positive by admissibility), not assumed equal; `P`, `P⁰`, `P^T` are the
drawn rows at `m`, `m⁰`, `m^T = temperedShares m⁰ T m`; `∝` is stated normalised over `L`; "the case
`P⁰` uniform" is the third clause (`P⁰(t|L) = 1/n_L` gives `P^T = P^{1/T}/Σ P^{1/T}`), of which
`temperedShares_eq_rowTemper_of_referenceless` (`m⁰ = 𝟙`, equal token charges) is an instance. That
share tempering is not row tempering at every rule is the witness in
`temperedShares_eq_rowTemper_of_referenceless`, not restated. -/
theorem temperedShares_referenceless_base {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m m0 : G.ProdFun)
    (hm : G.IsShareVector m) (hm0 : G.IsShareVector m0) (L : V)
    (hL : ∀ (p : G.Production L) (S : V), G.mult L p S = 0) :
    (∀ p : G.Production L,
      G.drawnChart cut γ m L p = m L p / γ L p / ∑ q : G.Production L, m L q / γ L q) ∧
    (∀ p : G.Production L,
      G.drawnChart cut γ m0 L p = m0 L p / γ L p / ∑ q : G.Production L, m0 L q / γ L q) ∧
    (∀ T : ℝ, 0 < T → ∀ p : G.Production L,
      G.drawnChart cut γ (G.temperedShares m0 T m) L p =
        G.drawnChart cut γ m0 L p *
            (G.drawnChart cut γ m L p / G.drawnChart cut γ m0 L p) ^ (1 / T) /
          ∑ q : G.Production L, G.drawnChart cut γ m0 L q *
            (G.drawnChart cut γ m L q / G.drawnChart cut γ m0 L q) ^ (1 / T)) ∧
    ((∀ p : G.Production L, G.drawnChart cut γ m0 L p = 1 / G.n L) →
      ∀ T : ℝ, 0 < T → ∀ p : G.Production L,
        G.drawnChart cut γ (G.temperedShares m0 T m) L p =
          G.drawnChart cut γ m L p ^ (1 / T) /
            ∑ q : G.Production L, G.drawnChart cut γ m L q ^ (1 / T)) := by
  exact Skeleton.temperedShares_referenceless_base G s γ hadm cut m m0 hm hm0 L hL

/-- **E-VI-26 (a), (b), (c)** (VI.26(a)–(c); cut arm by (C)). Let `m⁰` be the
shares of a base grammar on the same skeleton and charge. For every closed share vector `m` and
`λ_sh ∈ (0,1]`, `m^sh = (1−λ_sh)m + λ_sh m⁰`: (a) `m^sh ≥ λ_sh m⁰ > 0`, safe at every charge; (b)
`ρ(M_{γ,m^sh}) ≤ 1 − δ_ret(λ_sh m^wit_{m⁰})` at every charge — a margin depending on `λ_sh`, the
base and the
skeleton only; (c) `Γ̄_{γ,m^sh} ≤ bnd_{γ,λ_sh m⁰}` and
`ρ(M_{γ,m^sh}) ≤ 1 − γ_min/max_R bnd_{γ,λ_sh m⁰}(R)`.

Reading: the base shares are a share vector (a base given as an external law enters through its
chart's read-off, which is one, I.27); `m^sh` is `shrinkToward m⁰ λ_sh m`, `δ_ret(λ_sh m^wit_{m⁰})`
is `adaptMargin` (`δ_ret` is the retirement margin of VI.17(b), and `m^wit_{m⁰}` the witness share
of the base: the largest, over the choices of one depth-lowering production per rule, of the least
`m⁰_p/n_R` chosen), `bnd_{γ,λ_sh m⁰}` is `shrinkStructuralBound`; `γ_min` and `max_R` enter as every
lower/upper bound; `ρ` on `G`. Clause (d) is `spectralRadius_le_retirementMargin_of_adaptMargin`;
like tempering, the shrink depends on the charge at which the base is read (VI.25(e)). Interpolating
output rows toward a base instead is unsafe: `witness_shareMixingGrammar_mixed_outputs_not_chart`.
-/
theorem shrinkToward_base_margins {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (m0 : G.ProdFun) (hm0 : G.IsShareVector m0)
    (m : G.ProdFun) (hm : G.IsClosedShare m) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ((∀ R (p : G.Production R), lam * m0 R p ≤ G.shrinkToward m0 lam m R p ∧ 0 < lam * m0 R p) ∧
      G.IsShareVector (G.shrinkToward m0 lam m) ∧
      ∀ (cut : Bool) (γ : G.ProdFun), G.IsAdmissibleGrammar s γ →
        PricesSafely G cut γ (G.shrinkToward m0 lam m)) ∧
    (∀ (cut : Bool) (γ : G.ProdFun), G.IsAdmissibleGrammar s γ →
      spectralRadius ℂ ((G.meanMatrix
          (G.drawnChart cut γ (G.shrinkToward m0 lam m))).map Complex.ofReal) ≤
        ENNReal.ofReal (1 - G.adaptMargin m0 lam)) ∧
    (∀ (cut : Bool) (γ : G.ProdFun), G.IsAdmissibleGrammar s γ →
      (∀ R, (G.cutIf cut).chargedLfp γ (G.shrinkToward m0 lam m) R ≤
        (G.cutIf cut).shrinkStructuralBound γ m0 lam R) ∧
      ∀ cmin Bmax : ℝ, (∀ R (p : G.Production R), cmin ≤ γ R p) →
        (∀ R, (G.cutIf cut).shrinkStructuralBound γ m0 lam R ≤ Bmax) →
        spectralRadius ℂ ((G.meanMatrix
            (G.drawnChart cut γ (G.shrinkToward m0 lam m))).map Complex.ofReal) ≤
          ENNReal.ofReal (1 - cmin / Bmax)) := by
  exact ShrinkMargins.shrinkToward_base_margins G s m0 hm0 m hm lam hlam0 hlam1

/-- **E-VI-26 (d)** (VI.26(d)). At `m⁰ = 𝟙` the shrink toward a base implies the charge-free bound
of the shrink toward equal shares: the margin `δ_ret(λ_sh m^wit_𝟙)` of VI.26(b) dominates VI.17(b)'s
`δ_ret(λ_sh/n_max)`, so the VI.26(b) bound at equal shares implies the VI.17(b) bound; VI.26(c) at
`m⁰ = 𝟙` is VI.17(c)'s first two clauses, by definition.

Reading: stated as an implication, not an identity (VI.26(b) at `m⁰ = 𝟙` is the margin
`δ_ret(λ_sh m^wit_𝟙)`, generally larger than VI.17(b)'s `δ_ret(λ_sh/n_max)`).

Widened: `m` need not be a closed share vector. -/
theorem spectralRadius_le_retirementMargin_of_adaptMargin {V : Type*} [Fintype V] [DecidableEq V] (G
    : Skeleton V) (s : V)
    (hG : G.Productive) (m : G.ProdFun)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    retirementMargin V (lam / maxOutDegree G) ≤ G.adaptMargin G.equalShares lam ∧
    ∀ (cut : Bool) (γ : G.ProdFun), G.IsAdmissibleGrammar s γ →
      spectralRadius ℂ ((G.meanMatrix
          (G.drawnChart cut γ (G.shrinkToward G.equalShares lam m))).map Complex.ofReal) ≤
          ENNReal.ofReal (1 - G.adaptMargin G.equalShares lam) →
        spectralRadius ℂ ((G.meanMatrix
            (G.drawnChart cut γ (G.shrinkToward G.equalShares lam m))).map Complex.ofReal) ≤
          ENNReal.ofReal (1 - retirementMargin V (lam / maxOutDegree G)) := by
  exact ⟨ShrinkMargins.retirementMargin_le_adaptMargin_equalShares G hG hlam0.le hlam1,
    ShrinkMargins.spectralRadius_le_retirement_of_le_adaptMargin G s m lam hlam0 hlam1⟩

/-! ### VI.27, VI.28 — gradients in emphasis coordinates; convergence without full column rank -/

section EmphasisCoordinates

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- **The chart differential in emphasis coordinates** `D_hχ` at a charge `γ`, an emphasis `h` and
shares `m`, on the priced skeleton of the arm: entry `(a, b)` is the derivative at `h` of the drawn
row entry at `a` under the re-charge `γ·e^{h'}` (the library `Recharge.rechargedCharge`), along the
coordinate direction of `b`, the shares held fixed. An emphasis is a real function `h` on the
productions that multiplies the charge by `e^h`. This is `chartCoordJacobian` with the emphasis in
place of the shares. JUNK VALUES: those of Mathlib's `fderiv`. -/
noncomputable def emphasisChartJacobian (G : Skeleton V) (cut : Bool) (γ h m : G.ProdFun) :
    Matrix (Σ R : V, G.Production R) (Σ R : V, G.Production R) ℝ :=
  Matrix.of fun a b =>
    fderiv ℝ (fun h' => G.drawnChart cut (Recharge.rechargedCharge γ h') m) h
      (G.prodBasis b) a.1 a.2

open Classical in
/-- **The score in emphasis coordinates**: coordinate `a` is the derivative at `h` of the
log-likelihood of the derivation `τ` under the drawn rows at `(γ·e^{h'}, m)` (the library
`shareLogLik`), along the coordinate direction of `a`. This is `score` with the emphasis in place of
the shares. JUNK VALUES: those of Mathlib's `fderiv`. -/
noncomputable def emphasisScore (G : Skeleton V) (cut : Bool) (γ h m : G.ProdFun) {R : V}
    (τ : G.Derivation R) : (Σ R : V, G.Production R) → ℝ :=
  fun a => fderiv ℝ (fun h' => G.shareLogLik cut (Recharge.rechargedCharge γ h') m τ) h
    (G.prodBasis a)

/-- **The Fisher information in emphasis coordinates** from `s`: the second moment of the emphasis
score under the derivation law at `(γ·e^h, m)` (the library `shareLaw`). This is `fisherInfo` with
the emphasis in place of the shares. JUNK VALUES: those of Mathlib's Bochner integral and of
`shareLaw`. -/
noncomputable def emphasisFisher (G : Skeleton V) (cut : Bool) (γ h m : G.ProdFun) (s : V) :
    Matrix (Σ R : V, G.Production R) (Σ R : V, G.Production R) ℝ :=
  Matrix.of fun a b => ∫ τ, emphasisScore G cut γ h m τ a * emphasisScore G cut γ h m τ b
    ∂G.shareLaw cut (Recharge.rechargedCharge γ h) m s

end EmphasisCoordinates

open Classical in
/-- **E-VI-27 (a)** (VI.27(a); cut arm by clause (C)). At a
positive charge `γ`, an emphasis `h` and shares `m` (the law `P = χ_{γe^h}(m)`), write
`γ̃ = γ·e^h`. For every statistic `f` that does not depend on `h`, with `y^f`, `φ^f`, `v_s` and
`g_s` as in VI.19(b) (at `γ̃`, `m`) and `∂Γ̄/∂h` the derivative of the solve in the emphasis:
`∂φ^f(s)/∂h_p = −v_s(R)P(p|R)y^f_pγ̃(p)/Γ̄(p) + Σ_S g_s(S)·∂Γ̄(S)/∂h_p` for `p ∈ R`, with
`g_s(S) = v_s(S)φ^f(S)/Γ̄(S) − Σ_{R′} v_s(R′) Σ_{q∈R′} P(q|R′) y^f_q c_q(S)/Γ̄(q)`.

Reading: every object is that of the priced skeleton `H = G.cutIf cut`, exactly as in
E-VI-19 (b): `γ̃ = Recharge.rechargedCharge γ h`, `P = chart γ̃ m`,
`Γ̄ = chargedLfp γ̃ m`, `Γ̄(·) = prodChargeFun γ̃ Γ̄`, `φ^f = expectedCharge y P`,
`y^f = prodChargeFun y φ^f`,
`v_s = meanTreeLawVisitation γ̃ m s`, `c = mult`; `∂/∂h_p` is Mathlib's `fderiv` in the emphasis
along the coordinate direction `prodBasis ⟨R, p⟩`, the shares held fixed. `∂Γ̄/∂h` is stated
directly as the derivative of the re-charged solve `h ↦ chargedLfp (γ·e^h) m`;
`Book.ChapterIII.emphasis_sensitivity` supplies its closed form `((I −
J)⁻¹)_{S,R}·Γ̄(R)P(p|R)γ̃(p)/Γ̄(p)`, which is not part of this clause. "Two
linear solves, as in shares" describes the computation, not a clause. `m` is a share vector
(strictly positive); `h` and `y` are arbitrary real production functions. On the cut arm the
statistic is read on `G_cut` (the reading of E-VI-19 (b)). Decidable equality of productions is
classical. -/
theorem cutIf_fderiv_expectedCharge_emphasisChart {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (h m : G.ProdFun)
    (hm : G.IsShareVector m) :
    ∀ (y : G.ProdFun) (R : V) (p : G.Production R),
      fderiv ℝ (fun h' => (G.cutIf cut).expectedCharge y
          ((G.cutIf cut).chart (Recharge.rechargedCharge γ h') m)) h
          ((G.cutIf cut).prodBasis ⟨R, p⟩) s =
        -((G.cutIf cut).meanTreeLawVisitation (Recharge.rechargedCharge γ h) m s R *
            (G.cutIf cut).chart (Recharge.rechargedCharge γ h) m R p *
            (G.cutIf cut).prodChargeFun y ((G.cutIf cut).expectedCharge y
              ((G.cutIf cut).chart (Recharge.rechargedCharge γ h) m)) R p *
            Recharge.rechargedCharge γ h R p /
            (G.cutIf cut).prodChargeFun (Recharge.rechargedCharge γ h)
              ((G.cutIf cut).chargedLfp (Recharge.rechargedCharge γ h) m) R p) +
        ∑ S : V,
          ((G.cutIf cut).meanTreeLawVisitation (Recharge.rechargedCharge γ h) m s S *
              (G.cutIf cut).expectedCharge y
                ((G.cutIf cut).chart (Recharge.rechargedCharge γ h) m) S /
              (G.cutIf cut).chargedLfp (Recharge.rechargedCharge γ h) m S -
            ∑ R' : V, (G.cutIf cut).meanTreeLawVisitation (Recharge.rechargedCharge γ h) m s R' *
              ∑ q : G.Production R', (G.cutIf cut).chart (Recharge.rechargedCharge γ h) m
                  R' q *
                (G.cutIf cut).prodChargeFun y ((G.cutIf
                    cut).expectedCharge y
                  ((G.cutIf cut).chart (Recharge.rechargedCharge γ h) m)) R' q *
                ((G.cutIf cut).mult R' q S : ℝ) /
                (G.cutIf cut).prodChargeFun (Recharge.rechargedCharge γ h)
                  ((G.cutIf cut).chargedLfp (Recharge.rechargedCharge γ
                      h) m) R' q) *
          fderiv ℝ (fun h' =>
              (G.cutIf cut).chargedLfp (Recharge.rechargedCharge γ h') m)
            h ((G.cutIf cut).prodBasis ⟨R, p⟩) S := by
  exact EmphasisGradient.cutIf_fderiv_expectedCharge_emphasisChart hadm cut h m hm

open Classical in
/-- **E-VI-27 (b)** (VI.27(b); cut arm by clause (C)).
`∂H(s)/∂h_p` is (a) at `f_p := −ln P(p|R)`: the emphasis gradient of the entropy of the
derivation law is the right-hand side of (a) with the surprisal of the current rows as the
statistic (the variation of `f` itself contributes nothing, the rows summing to one).

Reading: `H(s)` is the library `derivationEntropy` of the rows `chart (γ·e^h) m` of the priced
skeleton from `s` — on the cut arm the law of `G_cut`, since (a) reads every object on `G_cut`
(E-VI-19 (b)'s reading), so that "(a) at `f`" is meaningful; `y` is the surprisal frozen at the
current `h` (hypothesis `hy`) and substituted into (a)'s right-hand side, every other object as in
E-VI-27 (a). -/
theorem cutIf_fderiv_derivationEntropy_emphasisChart {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (h m : G.ProdFun)
    (hm : G.IsShareVector m) :
    ∀ y : G.ProdFun, (∀ (R' : V) (q : G.Production R'),
        y R' q = -Real.log ((G.cutIf cut).chart (Recharge.rechargedCharge γ h) m R' q)) →
      ∀ (R : V) (p : G.Production R),
        fderiv ℝ (fun h' => (G.cutIf cut).derivationEntropy
            ((G.cutIf cut).chart (Recharge.rechargedCharge γ h') m) s) h
            ((G.cutIf cut).prodBasis ⟨R, p⟩) =
          -((G.cutIf cut).meanTreeLawVisitation (Recharge.rechargedCharge γ h) m s R *
              (G.cutIf cut).chart (Recharge.rechargedCharge γ h) m R p *
              (G.cutIf cut).prodChargeFun y ((G.cutIf cut).expectedCharge y
                ((G.cutIf cut).chart (Recharge.rechargedCharge γ h) m)) R p *
              Recharge.rechargedCharge γ h R p /
              (G.cutIf cut).prodChargeFun (Recharge.rechargedCharge γ h)
                ((G.cutIf cut).chargedLfp (Recharge.rechargedCharge γ
                    h) m) R p) +
          ∑ S : V,
            ((G.cutIf cut).meanTreeLawVisitation (Recharge.rechargedCharge γ h) m s S *
                (G.cutIf cut).expectedCharge y
                  ((G.cutIf cut).chart (Recharge.rechargedCharge γ h) m) S /
                (G.cutIf cut).chargedLfp (Recharge.rechargedCharge γ h) m S -
              ∑ R' : V, (G.cutIf cut).meanTreeLawVisitation (Recharge.rechargedCharge γ h) m s
                  R' *
                ∑ q : G.Production R', (G.cutIf cut).chart (Recharge.rechargedCharge γ h)
                    m
                    R' q *
                  (G.cutIf cut).prodChargeFun y ((G.cutIf
                      cut).expectedCharge y
                    ((G.cutIf cut).chart (Recharge.rechargedCharge γ h) m)) R' q *
                  ((G.cutIf cut).mult R' q S : ℝ) /
                  (G.cutIf cut).prodChargeFun (Recharge.rechargedCharge γ h)
                    ((G.cutIf cut).chargedLfp (Recharge.rechargedCharge γ
                        h) m) R' q) *
            fderiv ℝ (fun h' => (G.cutIf cut).chargedLfp
                (Recharge.rechargedCharge γ h') m) h
              ((G.cutIf cut).prodBasis ⟨R, p⟩) S := by
  exact EmphasisGradient.cutIf_fderiv_derivationEntropy_emphasisChart hadm cut h m hm

open Classical in
/-- **E-VI-27 (c)** (VI.27(c); cut arm by clause (C)). The
Fisher information of the derivation law in emphasis coordinates is `D_hχᵀF_outD_hχ` (as in
VI.20(b)); its kernel is exactly `{γ^m_dir/γ̃ : dir ∈ ℝ^V}`, with
`γ^m_dir(p) = m_p dir(R)/(n_R P(p|R)) − Σ_S c_p(S) dir(S)` (the tangent of the cone of charges
pricing the
law at the shares `m`, read in emphasis coordinates), of dimension the number of rules reachable
from `s`; its rank is `Σ_R (n_R − 1)` over the reachable rules — the emphasis and the shares see
the same law directions.

Reading: the law is `shareLaw cut γ̃ m s`, `γ̃ = γ·e^h`, and `F_out = outputFisher cut γ̃ m s`, as
in E-VI-20 (b); the Fisher information in emphasis coordinates is `emphasisFisher` (the second
moment of `emphasisScore`, the derivative in `h` of the log-likelihood of the drawn rows at
`γ·e^h`), `D_hχ = emphasisChartJacobian`, both defined in this file from library objects, in flat
production coordinates (an emphasis is unconstrained: no simplex chart). `P` is the drawn rows
`drawnChart cut γ̃ m` and `c` the references of the priced skeleton (on the cut arm the cone of
charges pricing the law on `G_cut`). The kernel is the null set of `F *ᵥ ·`; its dimension is
`finrank` of the kernel of `toLin' F`; the rank is `Matrix.rank`; "the emphasis and the shares see
the same law directions" is read as equal column spaces of `D_hχ` and of the share-coordinate chart
differential `chartCoordJacobian` at `(γ̃, m)`. Reachability is on `G` (every rule, under
preconditioning). The emphasis is a second tuning coordinate: it moves the charge, never a
probability. -/
theorem emphasisFisher_eq_transpose_mul_and_rank {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (h m : G.ProdFun)
    (hm : G.IsShareVector m) :
    emphasisFisher G cut γ h m s =
        (emphasisChartJacobian G cut γ h m)ᵀ *
            G.outputFisher cut (Recharge.rechargedCharge γ h) m s *
          emphasisChartJacobian G cut γ h m ∧
    {v : (Σ R : V, G.Production R) → ℝ | emphasisFisher G cut γ h m s *ᵥ v = 0} =
      Set.range (fun E : V → ℝ => Sigma.uncurry fun R p =>
        (m R p * E R / ((G.n R : ℝ) * G.drawnChart cut (Recharge.rechargedCharge γ h) m R p) -
            ∑ S : V, ((G.cutIf cut).mult R p S : ℝ) * E S) /
          Recharge.rechargedCharge γ h R p) ∧
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (emphasisFisher G cut γ h m s))) =
      (Finset.univ.filter fun R : V => G.Reach s R).card ∧
    (emphasisFisher G cut γ h m s).rank =
      ∑ R ∈ Finset.univ.filter (fun R : V => G.Reach s R), (G.n R - 1) ∧
    LinearMap.range (Matrix.toLin' (emphasisChartJacobian G cut γ h m)) =
      LinearMap.range (Matrix.toLin'
        (G.chartCoordJacobian cut (Recharge.rechargedCharge γ h) m)) := by
  exact ⟨EmphasisFisher.emphasisFisher_eq_transpose_mul hadm cut h m hm,
      EmphasisFisher.setOf_emphasisFisher_mulVec_eq_zero hadm cut h m hm,
      EmphasisFisher.finrank_ker_emphasisFisher hadm cut h m hm, EmphasisFisher.rank_emphasisFisher
      hadm cut h m hm, EmphasisFisher.range_fderiv_drawnChart_eq_range_chartCoordJacobian hadm cut h
      m hm⟩

open Classical in
open scoped ContDiff in
/-- **E-VI-28 (a)** (VI.28(a); cut arm by clause (C)). Let
`Γ̄^tgt = Γ̄(η_true)` and suppose every rule with `n_R ≥ 2` reachable from `s` is of one of two
kinds:
its productions all carry one charge and one multiset of references, or two of its productions have
different solved charges through them at `η_true`. Then `J_res` has constant rank `r` (the number of
rules of the second kind) on a gauge-invariant neighbourhood of `η_true`, which is VI.28(d), and the
solution set `{η : Γ̄(η) = Γ̄^tgt}` is there a submanifold of the gauge quotient of dimension
`Σ_R (n_R − 1) − r`, the solution fiber.

Reading: on the priced skeleton `H = G.cutIf cut` (production charges
`prodChargeFun γ (momentMap γ η_true)`, references `mult` of `H`, the arm's charge `γ`); `r`
and `d` are named numbers fixed by `hr`, `hd`. The gauge quotient is modelled by the gauge-fixed
slice
(`IsGaugeFixed`: entries summing to zero at every rule — one representative per gauge orbit, a
linear copy of the quotient). "A submanifold of dimension `d`" is read as: inside the
neighbourhood `U`, the slice of the solution set is the image of a smooth (`C^∞`) embedding of
`ℝ^d` (`EuclideanSpace ℝ (Fin d)`; smooth, injective derivative everywhere, topological
embedding); `U` is chosen together with the parametrisation. Reachability is on `G` (every rule,
under preconditioning).

Widened: the rank-deficient case `0 < d` is not assumed. -/
theorem cutIf_fiber_chart {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (ηtrue : G.ProdFun)
    (hkind : ∀ R : V, G.Reach s R → 2 ≤ G.n R →
      (∀ p q : G.Production R, γ R p = γ R q ∧
        ∀ S : V, (G.cutIf cut).mult R p S = (G.cutIf cut).mult R q S) ∨
      ∃ p q : G.Production R,
        (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ ηtrue) R p ≠
          (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ ηtrue) R q)
    (r d : ℕ)
    (hr : r = (Finset.univ.filter fun R : V => G.Reach s R ∧ 2 ≤ G.n R ∧ ∃ p q : G.Production R,
      (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ ηtrue) R p ≠
        (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ
            ηtrue) R q).card)
    (hd : d = (∑ R : V, (G.n R - 1)) - r) :
    ∃ U : Set G.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧
      (∀ η c, η ∈ U → (G.cutIf cut).gaugeShift η c ∈ U) ∧
      (∀ η ∈ U, ((G.cutIf cut).residualJacobian γ η).rank = r) ∧
      ∃ ψ : EuclideanSpace ℝ (Fin d) → G.ProdFun,
        ContDiff ℝ ∞ ψ ∧ (∀ x, Function.Injective (fderiv ℝ ψ x)) ∧ Topology.IsEmbedding ψ ∧
        Set.range ψ = {η | η ∈ U ∧ G.IsGaugeFixed η ∧
          (G.cutIf cut).momentMap γ η = (G.cutIf cut).momentMap γ ηtrue} := by
  exact Skeleton.cutIf_fiber_chart G s γ hadm cut ηtrue hkind r d hr hd

open Classical in
/-- **E-VI-28 (b), Levenberg–Marquardt clause** (VI.28(b); cut arm by clause (C)).
Under the hypothesis of E-VI-28 (a), with `Γ̄^tgt = Γ̄(η_true)`: from every start in a (smaller)
neighbourhood of `η_true`, Levenberg–Marquardt with `μ_t = O(‖e_{η_t}‖)` converges superlinearly to
a point of the solution fiber; every iterate is safe.

Reading: the iteration is the library `lmIter` (gain one) on the priced skeleton, with a damping
rule `0 ≤ μ_t ≤ K‖e_{η_t}‖` that is positive wherever the residual is nonzero — Levenberg–Marquardt
proper: at `μ = 0` the step is the Gauss–Newton step, whose minimum-norm form is stated below, and
the library normal-equation solve with `J_resᵀJ_res + Π` is singular exactly when `J_res` is
rank-deficient on the gauge quotient. The neighbourhood is open, contains `η_true` and is chosen
after `K`. "Converges superlinearly to a point of the fiber": some `η_lim` with `Γ̄(η_lim) = Γ̄^tgt`
such that the distance `d_t` of the iterates to its gauge orbit (`Metric.infDist`, sup norm on
logits) tends to zero with `d_{t+1} ≤ e_t·d_t`, `e_t → 0` (convergence in the gauge quotient).
"Every iterate is safe" is stated for every iterate of every damping rule and gain, as in
E-VI-22 (c). The Gauss–Newton (minimum-norm) and gain-`α` clauses of VI.28(b) are
`cutIf_minNormGaussNewtonIter_rankDeficient` and `cutIf_minNormGaussNewtonIter_gain_rankDeficient`
(after E-VI-28 (c)).

Widened: the rank-deficient case, a fiber of positive dimension, is not assumed. -/
theorem cutIf_lmIter_rankDeficient {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (ηtrue : G.ProdFun)
    (hkind : ∀ R : V, G.Reach s R → 2 ≤ G.n R →
      (∀ p q : G.Production R, γ R p = γ R q ∧
        ∀ S : V, (G.cutIf cut).mult R p S = (G.cutIf cut).mult R q S) ∨
      ∃ p q : G.Production R,
        (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ ηtrue) R p ≠
          (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ ηtrue) R q)
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ U : Set G.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧
      ∀ η₀ ∈ U,
        (∀ damp : ℕ → G.ProdFun → ℝ, (∀ t η, 0 ≤ damp t η ∧
            damp t η ≤ K * ‖(G.cutIf cut).solvedChargeResidual γ
              ((G.cutIf cut).momentMap γ ηtrue) η‖ ∧
            ((G.cutIf cut).solvedChargeResidual γ ((G.cutIf cut).momentMap
                γ ηtrue) η ≠
              0 → 0 < damp t η)) →
          ∃ ηlim : G.ProdFun,
            (G.cutIf cut).momentMap γ ηlim = (G.cutIf cut).momentMap γ ηtrue ∧
            Tendsto (fun t => Metric.infDist ((G.cutIf cut).lmIter γ
                ((G.cutIf cut).momentMap γ ηtrue) damp 1 η₀ t)
                {η | (G.cutIf cut).IsGaugeShift ηlim η}) atTop (𝓝 0) ∧
            ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ t, Metric.infDist ((G.cutIf cut).lmIter γ
                ((G.cutIf cut).momentMap γ ηtrue) damp 1 η₀ (t + 1))
                {η | (G.cutIf cut).IsGaugeShift ηlim η} ≤
              e t * Metric.infDist ((G.cutIf cut).lmIter γ
                ((G.cutIf cut).momentMap γ ηtrue) damp 1 η₀ t)
                {η | (G.cutIf cut).IsGaugeShift ηlim η}) ∧
        ∀ (damp : ℕ → G.ProdFun → ℝ) (α' : ℝ) (t : ℕ), PricesSafely G cut γ
          ((G.cutIf cut).softmaxShare ((G.cutIf cut).lmIter γ
            ((G.cutIf cut).momentMap γ ηtrue) damp α' η₀ t)) := by
  exact Skeleton.cutIf_lmIter_rankDeficient G s γ hadm cut ηtrue hkind K hK

open Classical in
/-- **E-VI-28 (c)** (VI.28(c); cut arm by clause (C)). The limit depends on the start:
the fiber is the set of share vectors the target cannot tell apart, and the method returns one of
them, not a preferred one.

Reading: stated for the `lmIter` iteration at gain one with any damping rule (no bound or positivity
on it is assumed, nor the kind hypothesis of E-VI-28 (a)), with the convergence notion of E-VI-28
(b); the minimum-norm versions are `cutIf_minNormGaussNewtonIter_limit_depends_on_start`. "The limit
depends on the start" is read as: in every neighbourhood of `η_true` there are two starts whose runs
converge to points of the fiber with different shares (not gauge-related,
`softmaxShare_eq_iff_isGaugeShift`). Stated where the fiber has positive dimension, `0 < d`, the
case without full column rank. The two starts found are points of the fiber itself, where the
residual is zero and the run stands still, which is why any damping rule is allowed; from starts off
the fiber the convergence is E-VI-28 (b). At `d = 0` (a case the kind hypothesis of E-VI-28 (a)
admits) the fiber is locally one gauge orbit and the limit cannot depend on the start.

Widened: the kind hypothesis of E-VI-28 (a) and the condition on the damping rule
(`0 ≤ μ_t ≤ K‖e_{η_t}‖`, positive off the fiber) are not assumed. -/
theorem cutIf_lmIter_limit_depends_on_start {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (ηtrue : G.ProdFun)
    (r d : ℕ)
    (hr : r = (Finset.univ.filter fun R : V => G.Reach s R ∧ 2 ≤ G.n R ∧ ∃ p q : G.Production R,
      (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ ηtrue) R p ≠
        (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ
            ηtrue) R q).card)
    (hd : d = (∑ R : V, (G.n R - 1)) - r) (hdpos : 0 < d) :
    ∀ damp : ℕ → G.ProdFun → ℝ,
      ∀ N ∈ 𝓝 ηtrue, ∃ η₀ ∈ N, ∃ η₀' ∈ N, ∃ ηlim ηlim' : G.ProdFun,
        (G.cutIf cut).momentMap γ ηlim = (G.cutIf cut).momentMap γ ηtrue ∧
        (G.cutIf cut).momentMap γ ηlim' = (G.cutIf cut).momentMap γ ηtrue ∧
        Tendsto (fun t => Metric.infDist ((G.cutIf cut).lmIter γ
            ((G.cutIf cut).momentMap γ ηtrue) damp 1 η₀ t)
            {η | (G.cutIf cut).IsGaugeShift ηlim η}) atTop (𝓝 0) ∧
        Tendsto (fun t => Metric.infDist ((G.cutIf cut).lmIter γ
            ((G.cutIf cut).momentMap γ ηtrue) damp 1 η₀' t)
            {η | (G.cutIf cut).IsGaugeShift ηlim' η}) atTop (𝓝 0) ∧
        (G.cutIf cut).softmaxShare ηlim ≠ (G.cutIf cut).softmaxShare ηlim' := by
  exact Skeleton.cutIf_lmIter_limit_depends_on_start G s γ hadm cut ηtrue r d hr hd hdpos

/-! ### VI.28 (b), (c) — the minimum-norm Gauss–Newton iteration (gain one and gain `α`) -/

open Classical in
/-- **E-VI-28 (b), minimum-norm Gauss–Newton clause** (VI.28(b); cut arm by clause (C)). Under the
hypothesis of E-VI-28 (a), with `Γ̄^tgt = Γ̄(η_true)`: from
every
start in a (smaller) neighbourhood of `η_true`, the Gauss–Newton iteration with the minimum-norm
step `η⁺ = η − J_res⁺e_η` converges quadratically to a point of the solution fiber (a consistent
zero-residual problem of constant rank); every iterate is safe.

Reading: the iteration is the library `minNormGaussNewtonIter` at gain one on the priced skeleton
`H = G.cutIf cut`, target `momentMap γ η_true`; `J_res⁺` is the library Moore–Penrose
pseudo-inverse of `residualJacobian` for the flat dot products on logits and on rules
(`MoorePenrose.matrixPseudoInverse`). The hypothesis binder is `hkind` of E-VI-28 (a); the
rank deficiency `0 < d` is not assumed, so the full-rank case is covered too; the iteration has no
damping, so E-VI-28 (b)'s damping bound `K` does not appear. The
neighbourhood is open and contains `η_true`. "Converges quadratically to a point of the fiber":
some `η_lim` with `Γ̄(η_lim) = Γ̄^tgt` such that the distance `d_t` of the iterates to its gauge
orbit
(`Metric.infDist`, sup norm on logits) tends to zero with `d_{t+1} ≤ C·d_t²` (convergence in the
gauge quotient; `C` chosen after the start), the reading of E-VI-22 (c) with the orbit of the limit
in place of the orbit of `η_true`. "Every iterate is safe" is stated for every iterate of the
minimum-norm iteration at every gain, as in E-VI-22 (c) and E-VI-28 (b).

Widened: the rank-deficient case, a fiber of positive dimension, is not assumed. -/
theorem cutIf_minNormGaussNewtonIter_rankDeficient {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (ηtrue : G.ProdFun)
    (hkind : ∀ R : V, G.Reach s R → 2 ≤ G.n R →
      (∀ p q : G.Production R, γ R p = γ R q ∧
        ∀ S : V, (G.cutIf cut).mult R p S = (G.cutIf cut).mult R q S) ∨
      ∃ p q : G.Production R,
        (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ ηtrue) R p ≠
          (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ ηtrue)
            R q) :
    ∃ U : Set G.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧
      ∀ η₀ ∈ U,
        (∃ ηlim : G.ProdFun,
          (G.cutIf cut).momentMap γ ηlim = (G.cutIf cut).momentMap γ ηtrue ∧
          Tendsto (fun t => Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter γ
              ((G.cutIf cut).momentMap γ ηtrue) 1 η₀ t)
              {η | (G.cutIf cut).IsGaugeShift ηlim η}) atTop (𝓝 0) ∧
          ∃ C : ℝ, ∀ t, Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter γ
              ((G.cutIf cut).momentMap γ ηtrue) 1 η₀ (t + 1))
              {η | (G.cutIf cut).IsGaugeShift ηlim η} ≤
            C * Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter γ
              ((G.cutIf cut).momentMap γ ηtrue) 1 η₀ t)
              {η | (G.cutIf cut).IsGaugeShift ηlim η} ^ 2) ∧
        ∀ (α' : ℝ) (t : ℕ), PricesSafely G cut γ
          ((G.cutIf cut).softmaxShare ((G.cutIf cut).minNormGaussNewtonIter γ
            ((G.cutIf cut).momentMap γ ηtrue) α' η₀ t)) := by
  exact Skeleton.cutIf_minNormGaussNewtonIter_rankDeficient G s γ hadm cut ηtrue hkind

open Classical in
/-- **E-VI-28 (b), gain-`α` clause** (VI.28(b); cut arm by clause (C)). Under the hypothesis of
E-VI-28 (a), with `Γ̄^tgt = Γ̄(η_true)` and a gain
`α ∈ (0, 1]`: from every start in a (smaller) neighbourhood of `η_true`, the gain-`α` iteration
`η⁺ = η − α·J_res⁺e_η` converges linearly with factor `1 − α` to a point of the solution fiber.

Reading: the iteration is the library `minNormGaussNewtonIter` at gain `α` (the minimum-norm step of
E-VI-28 (b)'s Gauss–Newton clause, scaled by the gain; the clause's gain-`α` iteration of the
rank-deficient case), on the priced skeleton, target `momentMap γ η_true`. The hypothesis binder is
`hkind` of E-VI-28 (a); the rank deficiency `0 < d` is not assumed; no damping bound. The
neighbourhood is open, contains `η_true` and is chosen after `α`. "Converges linearly with factor
`1 − α` to a point of the fiber": some `η_lim` with `Γ̄(η_lim) = Γ̄^tgt` such that the distance
`d_t` of the iterates to its gauge orbit (`Metric.infDist`, sup norm on logits) tends to zero and,
for every `ε > 0`, eventually `d_{t+1} ≤ (1 − α + ε)·d_t` — the reading of E-VI-22 (c) with the
orbit of the limit in place of the orbit of `η_true`. Safety of these iterates is the every-gain
safety clause of `cutIf_minNormGaussNewtonIter_rankDeficient`.

Widened: the rank-deficient case, a fiber of positive dimension, is not assumed. -/
theorem cutIf_minNormGaussNewtonIter_gain_rankDeficient {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (ηtrue : G.ProdFun)
    (hkind : ∀ R : V, G.Reach s R → 2 ≤ G.n R →
      (∀ p q : G.Production R, γ R p = γ R q ∧
        ∀ S : V, (G.cutIf cut).mult R p S = (G.cutIf cut).mult R q S) ∨
      ∃ p q : G.Production R,
        (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ ηtrue) R p ≠
          (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ ηtrue) R q)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ U : Set G.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧
      ∀ η₀ ∈ U, ∃ ηlim : G.ProdFun,
        (G.cutIf cut).momentMap γ ηlim = (G.cutIf cut).momentMap γ ηtrue ∧
        Tendsto (fun t => Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter γ
            ((G.cutIf cut).momentMap γ ηtrue) α η₀ t)
            {η | (G.cutIf cut).IsGaugeShift ηlim η}) atTop (𝓝 0) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter
            γ ((G.cutIf cut).momentMap γ ηtrue) α η₀ (t + 1))
            {η | (G.cutIf cut).IsGaugeShift ηlim η} ≤
          (1 - α + ε) * Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter γ
            ((G.cutIf cut).momentMap γ ηtrue) α η₀ t)
            {η | (G.cutIf cut).IsGaugeShift ηlim η} := by
  exact Skeleton.cutIf_minNormGaussNewtonIter_gain_rankDeficient G s γ hadm cut ηtrue hkind α hα0
    hα1

open Classical in
/-- **E-VI-28 (c), minimum-norm iteration** (VI.28(c); cut arm by clause (C)). The limit
depends on the start: the fiber is the set of share vectors the target cannot tell apart, and the
minimum-norm Gauss–Newton iteration (at every gain, gain one and the gain-`α` iteration among them)
returns one of them, not a preferred one.

Reading: stated for the library `minNormGaussNewtonIter` at every real gain `α` (gain one is the
Gauss–Newton clause of E-VI-28 (b), `α < 1` its gain-`α` clause), with the convergence notion of
those clauses (distance to the gauge orbit of a fiber point). "The limit depends on the start" is
read as in E-VI-28 (c): in every neighbourhood of `η_true` there are two starts whose runs converge
to points of the fiber with different shares (not gauge-related,
`softmaxShare_eq_iff_isGaugeShift`); as there, the two starts are points of the fiber itself, where
the run stands still, and from starts off the fiber the convergence is E-VI-28 (b). Hypothesis
binders: `r`, `d` fixed by `hr`, `hd`, and `0 < d` (the kind hypothesis of E-VI-28 (a) is not
assumed; the fiber has positive dimension; at `d = 0` it is locally one gauge orbit and the limit
cannot depend on the start). "The fiber is the set of share vectors the target cannot tell apart" is
the definition of the fiber (`Γ̄(η) = Γ̄^tgt`), not a separate claim.

Widened: the kind hypothesis of E-VI-28 (a) and `α ∈ (0, 1]` are not assumed. -/
theorem cutIf_minNormGaussNewtonIter_limit_depends_on_start {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (ηtrue : G.ProdFun)
    (r d : ℕ)
    (hr : r = (Finset.univ.filter fun R : V => G.Reach s R ∧ 2 ≤ G.n R ∧ ∃ p q : G.Production R,
      (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ ηtrue) R p ≠
        (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ
            ηtrue) R q).card)
    (hd : d = (∑ R : V, (G.n R - 1)) - r) (hdpos : 0 < d) (α : ℝ) :
    ∀ N ∈ 𝓝 ηtrue, ∃ η₀ ∈ N, ∃ η₀' ∈ N, ∃ ηlim ηlim' : G.ProdFun,
      (G.cutIf cut).momentMap γ ηlim = (G.cutIf cut).momentMap γ ηtrue ∧
      (G.cutIf cut).momentMap γ ηlim' = (G.cutIf cut).momentMap γ ηtrue ∧
      Tendsto (fun t => Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter γ
          ((G.cutIf cut).momentMap γ ηtrue) α η₀ t)
          {η | (G.cutIf cut).IsGaugeShift ηlim η}) atTop (𝓝 0) ∧
      Tendsto (fun t => Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter γ
          ((G.cutIf cut).momentMap γ ηtrue) α η₀' t)
          {η | (G.cutIf cut).IsGaugeShift ηlim' η}) atTop (𝓝 0) ∧
      (G.cutIf cut).softmaxShare ηlim ≠ (G.cutIf cut).softmaxShare ηlim' := by
  exact Skeleton.cutIf_minNormGaussNewtonIter_limit_depends_on_start G s γ hadm cut ηtrue r d hr hd
    hdpos α

/-! ### VI.28 under the constant-rank hypothesis -/

open Classical in
open scoped ContDiff in
/-- **E-VI-28 (a), constant-rank hypothesis** (VI.28(a); cut arm by clause (C)). Let `Γ̄^tgt =
Γ̄(η_true)` and suppose `J_res` has constant rank `r` on a
gauge-invariant neighbourhood of `η_true`. Then the solution set `{η : Γ̄(η) = Γ̄^tgt}` is there a
submanifold of the gauge quotient of dimension `Σ_R (n_R − 1) − r`, the solution fiber.

Reading: the mirror of `cutIf_fiber_chart` with its kind hypothesis replaced by the constant-rank
hypothesis of VI.28 (`hrank`: an open, gauge-invariant `U ∋ η_true` on which the rank of the
residual Jacobian of the priced skeleton `H = G.cutIf cut` is `r`); `r` is the rank, `d` is fixed by
`hd`. The conclusion is that of `cutIf_fiber_chart`: an open gauge-invariant `U` with rank `r` on it
(the hypothesis again, on a possibly smaller set) and a smooth embedding `ψ` of `ℝ^d` onto the
gauge-fixed slice of the solution set in `U`. The gauge quotient is the gauge-fixed slice
(`IsGaugeFixed`), as in `cutIf_fiber_chart`. The kind hypothesis of E-VI-28 (a) is sufficient for
`hrank`: that is the rank clause of `cutIf_fiber_chart`.

Widened: the rank-deficient case `0 < d` is not assumed. -/
theorem cutIf_fiber_chart_of_rank {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (ηtrue : G.ProdFun)
    (r d : ℕ)
    (hrank : ∃ U : Set G.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧
      (∀ η c, η ∈ U → (G.cutIf cut).gaugeShift η c ∈ U) ∧
      ∀ η ∈ U, ((G.cutIf cut).residualJacobian γ η).rank = r)
    (hd : d = (∑ R : V, (G.n R - 1)) - r) :
    ∃ U : Set G.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧
      (∀ η c, η ∈ U → (G.cutIf cut).gaugeShift η c ∈ U) ∧
      (∀ η ∈ U, ((G.cutIf cut).residualJacobian γ η).rank = r) ∧
      ∃ ψ : EuclideanSpace ℝ (Fin d) → G.ProdFun,
        ContDiff ℝ ∞ ψ ∧ (∀ x, Function.Injective (fderiv ℝ ψ x)) ∧ Topology.IsEmbedding ψ ∧
        Set.range ψ = {η | η ∈ U ∧ G.IsGaugeFixed η ∧
          (G.cutIf cut).momentMap γ η = (G.cutIf cut).momentMap γ ηtrue} := by
  exact Skeleton.cutIf_fiber_chart_of_rank G s γ hadm cut ηtrue r d hrank hd

open Classical in
/-- **E-VI-28 (b), Levenberg–Marquardt clause, constant-rank hypothesis** (VI.28(b); cut arm by
clause (C)). Under the hypothesis of VI.28 (`J_res` of constant rank `r` on a neighbourhood of
`η_true`), with `Γ̄^tgt = Γ̄(η_true)`: from every start in a (smaller) neighbourhood of `η_true`,
Levenberg–Marquardt with `μ_t = O(‖e_{η_t}‖)` converges superlinearly to a point of the solution
fiber; every iterate is safe.

Reading: the mirror of `cutIf_lmIter_rankDeficient` with its kind hypothesis replaced by `hrank`,
the rank `r` at every point of an open set around `η_true`; unlike in `cutIf_fiber_chart_of_rank`
that set need not be gauge-invariant, since the chart describes an invariant set and the iterations
do not. The rank `r` is a free binder read only through `hrank` (the theorem it mirrors has no `r`).
Damping rule, neighbourhood, convergence notion and safety clause are those of
`cutIf_lmIter_rankDeficient`.

Widened: the rank-deficient case, a fiber of positive dimension, is not assumed; the neighbourhood
of constant rank need not be gauge-invariant. -/
theorem cutIf_lmIter_rankDeficient_of_rank {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (ηtrue : G.ProdFun)
    (r : ℕ)
    (hrank : ∃ U : Set G.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧
      ∀ η ∈ U, ((G.cutIf cut).residualJacobian γ η).rank = r)
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ U : Set G.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧
      ∀ η₀ ∈ U,
        (∀ damp : ℕ → G.ProdFun → ℝ, (∀ t η, 0 ≤ damp t η ∧
            damp t η ≤ K * ‖(G.cutIf cut).solvedChargeResidual γ
              ((G.cutIf cut).momentMap γ ηtrue) η‖ ∧
            ((G.cutIf cut).solvedChargeResidual γ ((G.cutIf cut).momentMap
                γ ηtrue) η ≠
              0 → 0 < damp t η)) →
          ∃ ηlim : G.ProdFun,
            (G.cutIf cut).momentMap γ ηlim = (G.cutIf cut).momentMap γ ηtrue ∧
            Tendsto (fun t => Metric.infDist ((G.cutIf cut).lmIter γ
                ((G.cutIf cut).momentMap γ ηtrue) damp 1 η₀ t)
                {η | (G.cutIf cut).IsGaugeShift ηlim η}) atTop (𝓝 0) ∧
            ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ t, Metric.infDist ((G.cutIf cut).lmIter γ
                ((G.cutIf cut).momentMap γ ηtrue) damp 1 η₀ (t + 1))
                {η | (G.cutIf cut).IsGaugeShift ηlim η} ≤
              e t * Metric.infDist ((G.cutIf cut).lmIter γ
                ((G.cutIf cut).momentMap γ ηtrue) damp 1 η₀ t)
                {η | (G.cutIf cut).IsGaugeShift ηlim η}) ∧
        ∀ (damp : ℕ → G.ProdFun → ℝ) (α' : ℝ) (t : ℕ), PricesSafely G cut γ
          ((G.cutIf cut).softmaxShare ((G.cutIf cut).lmIter γ
            ((G.cutIf cut).momentMap γ ηtrue) damp α' η₀ t)) := by
  exact Skeleton.cutIf_lmIter_rankDeficient_of_rank G s γ hadm cut ηtrue r hrank K hK

open Classical in
/-- **E-VI-28 (c), by the rank at the target** (VI.28(c); cut arm by clause (C)). The limit depends
on the start: the fiber is the set of share vectors the target cannot tell apart, and the method
returns one of them, not a preferred one.

Reading: the mirror of `cutIf_lmIter_limit_depends_on_start` with the definition of `r` as a count
of rules (`hr`) replaced by the rank of `J_res` at `η_true` (`hrank`); the constant-rank hypothesis
of VI.28 gives it; `d` is fixed by `hd` and `0 < d` is assumed, as in the theorem it mirrors (at
`d = 0` the fiber is locally one gauge orbit and the limit cannot depend on the start). Iteration
(`lmIter` at gain one, any damping rule) and convergence notion are those of
`cutIf_lmIter_limit_depends_on_start`; the minimum-norm version is
`cutIf_minNormGaussNewtonIter_limit_depends_on_start_of_rank`.

Widened: no bound or positivity on the damping rule is read, as in
`cutIf_lmIter_limit_depends_on_start`; the rank is `r` at `η_true` alone, not on a neighbourhood:
the two starts lie on the fiber, where the runs are constant. -/
theorem cutIf_lmIter_limit_depends_on_start_of_rank {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (ηtrue : G.ProdFun)
    (r d : ℕ)
    (hrank : ((G.cutIf cut).residualJacobian γ ηtrue).rank = r)
    (hd : d = (∑ R : V, (G.n R - 1)) - r) (hdpos : 0 < d) :
    ∀ damp : ℕ → G.ProdFun → ℝ,
      ∀ N ∈ 𝓝 ηtrue, ∃ η₀ ∈ N, ∃ η₀' ∈ N, ∃ ηlim ηlim' : G.ProdFun,
        (G.cutIf cut).momentMap γ ηlim = (G.cutIf cut).momentMap γ ηtrue ∧
        (G.cutIf cut).momentMap γ ηlim' = (G.cutIf cut).momentMap γ ηtrue ∧
        Tendsto (fun t => Metric.infDist ((G.cutIf cut).lmIter γ
            ((G.cutIf cut).momentMap γ ηtrue) damp 1 η₀ t)
            {η | (G.cutIf cut).IsGaugeShift ηlim η}) atTop (𝓝 0) ∧
        Tendsto (fun t => Metric.infDist ((G.cutIf cut).lmIter γ
            ((G.cutIf cut).momentMap γ ηtrue) damp 1 η₀' t)
            {η | (G.cutIf cut).IsGaugeShift ηlim' η}) atTop (𝓝 0) ∧
        (G.cutIf cut).softmaxShare ηlim ≠ (G.cutIf cut).softmaxShare ηlim' := by
  exact Skeleton.cutIf_lmIter_limit_depends_on_start_of_rank G s γ hadm cut ηtrue r d hrank hd
    hdpos

open Classical in
/-- **E-VI-28 (b), minimum-norm Gauss–Newton clause, constant-rank hypothesis** (VI.28(b); cut arm
by clause (C)). Under the hypothesis of VI.28 (`J_res` of constant rank `r` on a neighbourhood of
`η_true`), with `Γ̄^tgt = Γ̄(η_true)`: from every start in a (smaller) neighbourhood of `η_true`,
the Gauss–Newton iteration with the minimum-norm step `η⁺ = η − J_res⁺e_η` converges quadratically
to a point of the solution fiber (a consistent zero-residual problem of constant rank); every
iterate is safe.

Reading: the mirror of `cutIf_minNormGaussNewtonIter_rankDeficient` with its kind hypothesis
replaced by `hrank`, the rank `r` at every point of an open set around `η_true`; unlike in
`cutIf_fiber_chart_of_rank` that set need not be gauge-invariant, since the chart describes an
invariant set and the iterations do not. The rank `r` is a free binder read only through `hrank`
(the theorem it mirrors has no `r`). Iteration (`minNormGaussNewtonIter` at gain one),
neighbourhood, convergence notion (`d_{t+1} ≤ C·d_t²` for the distance to the gauge orbit of a fiber
point) and the every-gain safety clause are those of the theorem it mirrors.

Widened: the rank-deficient case, a fiber of positive dimension, is not assumed; the neighbourhood
of constant rank need not be gauge-invariant. -/
theorem cutIf_minNormGaussNewtonIter_rankDeficient_of_rank {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (ηtrue : G.ProdFun)
    (r : ℕ)
    (hrank : ∃ U : Set G.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧
      ∀ η ∈ U, ((G.cutIf cut).residualJacobian γ η).rank = r) :
    ∃ U : Set G.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧
      ∀ η₀ ∈ U,
        (∃ ηlim : G.ProdFun,
          (G.cutIf cut).momentMap γ ηlim = (G.cutIf cut).momentMap γ ηtrue ∧
          Tendsto (fun t => Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter γ
              ((G.cutIf cut).momentMap γ ηtrue) 1 η₀ t)
              {η | (G.cutIf cut).IsGaugeShift ηlim η}) atTop (𝓝 0) ∧
          ∃ C : ℝ, ∀ t, Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter γ
              ((G.cutIf cut).momentMap γ ηtrue) 1 η₀ (t + 1))
              {η | (G.cutIf cut).IsGaugeShift ηlim η} ≤
            C * Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter γ
              ((G.cutIf cut).momentMap γ ηtrue) 1 η₀ t)
              {η | (G.cutIf cut).IsGaugeShift ηlim η} ^ 2) ∧
        ∀ (α' : ℝ) (t : ℕ), PricesSafely G cut γ
          ((G.cutIf cut).softmaxShare ((G.cutIf cut).minNormGaussNewtonIter γ
            ((G.cutIf cut).momentMap γ ηtrue) α' η₀ t)) := by
  exact Skeleton.cutIf_minNormGaussNewtonIter_rankDeficient_of_rank G s γ hadm cut ηtrue r hrank

open Classical in
/-- **E-VI-28 (b), gain-`α` clause, constant-rank hypothesis** (VI.28(b); cut arm by clause (C)).
Under the hypothesis of VI.28 (`J_res` of constant rank `r` on a neighbourhood of `η_true`), with
`Γ̄^tgt = Γ̄(η_true)` and a gain `α ∈ (0, 1]`: from every start in a (smaller) neighbourhood of
`η_true`, the gain-`α` iteration `η⁺ = η − α·J_res⁺e_η` converges linearly with factor `1 − α` to a
point of the solution fiber.

Reading: the mirror of `cutIf_minNormGaussNewtonIter_gain_rankDeficient` with its kind hypothesis
replaced by `hrank`, the rank `r` at every point of an open set around `η_true`; unlike in
`cutIf_fiber_chart_of_rank` that set need not be gauge-invariant, since the chart describes an
invariant set and the iterations do not. The rank `r` is a free binder read only through `hrank`
(the theorem it mirrors has no `r`). Iteration, neighbourhood and convergence notion (eventually
`d_{t+1} ≤ (1 − α + ε)·d_t` for every `ε > 0`) are those of the theorem it mirrors; safety of these
iterates is the every-gain safety clause of `cutIf_minNormGaussNewtonIter_rankDeficient_of_rank`.

Widened: the rank-deficient case, a fiber of positive dimension, is not assumed; the neighbourhood
of constant rank need not be gauge-invariant. -/
theorem cutIf_minNormGaussNewtonIter_gain_rankDeficient_of_rank {V : Type*} [Fintype V] [DecidableEq
    V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (ηtrue : G.ProdFun)
    (r : ℕ)
    (hrank : ∃ U : Set G.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧
      ∀ η ∈ U, ((G.cutIf cut).residualJacobian γ η).rank = r)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ U : Set G.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧
      ∀ η₀ ∈ U, ∃ ηlim : G.ProdFun,
        (G.cutIf cut).momentMap γ ηlim = (G.cutIf cut).momentMap γ ηtrue ∧
        Tendsto (fun t => Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter γ
            ((G.cutIf cut).momentMap γ ηtrue) α η₀ t)
            {η | (G.cutIf cut).IsGaugeShift ηlim η}) atTop (𝓝 0) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter
            γ ((G.cutIf cut).momentMap γ ηtrue) α η₀ (t + 1))
            {η | (G.cutIf cut).IsGaugeShift ηlim η} ≤
          (1 - α + ε) * Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter γ
            ((G.cutIf cut).momentMap γ ηtrue) α η₀ t)
            {η | (G.cutIf cut).IsGaugeShift ηlim η} := by
  exact Skeleton.cutIf_minNormGaussNewtonIter_gain_rankDeficient_of_rank G s γ hadm cut ηtrue r
    hrank α hα0 hα1

open Classical in
/-- **E-VI-28 (c), minimum-norm iteration, by the rank at the target** (VI.28(c); cut arm by clause
(C)). The limit depends on the start: the fiber is the set of share vectors the target cannot tell
apart, and the minimum-norm Gauss–Newton iteration (at every gain) returns one of them, not a
preferred one.

Reading: the mirror of `cutIf_minNormGaussNewtonIter_limit_depends_on_start` with the definition of
`r` as a count of rules (`hr`) replaced by the rank of `J_res` at `η_true` (`hrank`); the
constant-rank hypothesis of VI.28 gives it; `d` is fixed by `hd` and `0 < d` is assumed, as in the
theorem it mirrors. Iteration (`minNormGaussNewtonIter` at every real gain `α`) and convergence
notion are those of the theorem it mirrors.

Widened: `α ∈ (0, 1]` is not assumed, as in `cutIf_minNormGaussNewtonIter_limit_depends_on_start`;
the rank is `r` at `η_true` alone, not on a neighbourhood: the two starts lie on the fiber, where
the runs are constant. -/
theorem cutIf_minNormGaussNewtonIter_limit_depends_on_start_of_rank {V : Type*} [Fintype V]
    [DecidableEq V] (G : Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (ηtrue : G.ProdFun)
    (r d : ℕ)
    (hrank : ((G.cutIf cut).residualJacobian γ ηtrue).rank = r)
    (hd : d = (∑ R : V, (G.n R - 1)) - r) (hdpos : 0 < d) (α : ℝ) :
    ∀ N ∈ 𝓝 ηtrue, ∃ η₀ ∈ N, ∃ η₀' ∈ N, ∃ ηlim ηlim' : G.ProdFun,
      (G.cutIf cut).momentMap γ ηlim = (G.cutIf cut).momentMap γ ηtrue ∧
      (G.cutIf cut).momentMap γ ηlim' = (G.cutIf cut).momentMap γ ηtrue ∧
      Tendsto (fun t => Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter γ
          ((G.cutIf cut).momentMap γ ηtrue) α η₀ t)
          {η | (G.cutIf cut).IsGaugeShift ηlim η}) atTop (𝓝 0) ∧
      Tendsto (fun t => Metric.infDist ((G.cutIf cut).minNormGaussNewtonIter γ
          ((G.cutIf cut).momentMap γ ηtrue) α η₀' t)
          {η | (G.cutIf cut).IsGaugeShift ηlim' η}) atTop (𝓝 0) ∧
      (G.cutIf cut).softmaxShare ηlim ≠ (G.cutIf cut).softmaxShare ηlim' := by
  exact Skeleton.cutIf_minNormGaussNewtonIter_limit_depends_on_start_of_rank G s γ hadm cut
    ηtrue r d hrank hd hdpos α

/-- **Witness skeleton** `R → ⟨A⟩ | ⟨B⟩, A → a, B → b` on `Fin 3` (`R = 0`, `A = 1`, `B = 2`): rule
`R` has two productions, `0` referencing `A` once and `1` referencing `B` once; `A` and `B` have one
terminal production each. The statement about it is
`witness_constantRankGrammar_equalCharges_rank_zero`. -/
def constantRankGrammar : Skeleton (Fin 3) where
  Production R := Fin (![2, 1, 1] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S := if (R = 0 ∧ p.val = 0 ∧ S = 1) ∨ (R = 0 ∧ p.val = 1 ∧ S = 2) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

open Classical in
/-- **E-VI-28 (e), witness: the hypothesis is wider than the condition** (VI.28(e)). On
`R → ⟨A⟩ | ⟨B⟩, A → a, B → b` at one charge (the unit charge), start `R`: the grammar is admissible;
on the grammar itself `R` is not of the first kind of E-VI-28 (a) (its two productions reference
different rules); on either arm, at every share vector, the two productions of `R` have equal solved
charges through them and the residual Jacobian has rank zero. So the kind hypothesis of E-VI-28 (a)
fails at `R` (it is of neither kind) while the constant-rank hypothesis of VI.28 holds everywhere
(rank `0`), and the theorems whose names end in `_of_rank`, from `cutIf_fiber_chart_of_rank` to
`cutIf_minNormGaussNewtonIter_limit_depends_on_start_of_rank`, apply.

Reading: "not of the first kind" is the negation of its reference half,
`∃ p q, ∃ S, mult R p S ≠ mult R q S`, read on the grammar itself — which is the priced skeleton of
the full arm (`cutIf false = G` by definition). On the cut arm the kind condition is read on the cut
skeleton, where `R`'s references to `A`, `B` leave its component and are deleted, so there `R` is of
the first kind: that the kind hypothesis fails is a statement about the full arm, while the equal
production charges of `R`'s productions and the rank zero are stated on both arms. The productions
of `R` are quantified (`∀ p q`), not named. -/
theorem witness_constantRankGrammar_equalCharges_rank_zero :
    constantRankGrammar.IsAdmissibleGrammar 0 constantRankGrammar.unitCharge ∧
    (∃ p q : constantRankGrammar.Production 0, ∃ S : Fin 3,
      constantRankGrammar.mult 0 p S ≠ constantRankGrammar.mult 0 q S) ∧
    ∀ (cut : Bool) (η : constantRankGrammar.ProdFun),
      (∀ p q : constantRankGrammar.Production 0,
        (constantRankGrammar.cutIf cut).prodChargeFun constantRankGrammar.unitCharge
            ((constantRankGrammar.cutIf cut).momentMap constantRankGrammar.unitCharge η) 0 p =
          (constantRankGrammar.cutIf cut).prodChargeFun constantRankGrammar.unitCharge
            ((constantRankGrammar.cutIf cut).momentMap constantRankGrammar.unitCharge η) 0 q) ∧
      ((constantRankGrammar.cutIf cut).residualJacobian constantRankGrammar.unitCharge
        η).rank = 0 := by
  exact ConstantRankWitness.equalCharges_rank_zero

/-! E-VI-28 is stated where `J_res` has constant rank near `η_true`, which its kind hypothesis
gives. Whether its second-order iterations converge locally where the rank is not constant near
`η_true` is OPEN. The rank can fail to be constant there only if some reachable rule with
`n_R ≥ 2` has equal solved charges through all its productions at `η_true` without being of the
first kind of E-VI-28 (a). -/

/-! ### VI.29 — targets as solved charges: the interval check -/

section IntervalCheck

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The interval check at one rule** of a solved-charge target `Γ̄^tgt` on the priced skeleton:
`Γ̄^tgt(R)` lies strictly between the least and the largest value `γ_{Γ̄^tgt}(p)` over the
productions of `R` (some `γ_{Γ̄^tgt}(p)` below `Γ̄^tgt(R)` and some above), or every `γ_{Γ̄^tgt}(p)`
of `R` equals
`Γ̄^tgt(R)`. Here `γ_{Γ̄^tgt} = prodChargeFun γ E`, the production charge a production carries at
the
target. -/
def RuleIntervalCheck (G : Skeleton V) (cut : Bool) (γ : G.ProdFun) (E : V → ℝ) (R : V) :
    Prop :=
  ((∃ p : G.Production R, (G.cutIf cut).prodChargeFun γ E R p < E R) ∧
      ∃ p : G.Production R, E R < (G.cutIf cut).prodChargeFun γ E R p) ∨
    ∀ p : G.Production R, (G.cutIf cut).prodChargeFun γ E R p = E R

/-- **The interval check** of a solved-charge target `Γ̄^tgt`: `RuleIntervalCheck` at every rule.
-/
def PassesIntervalCheck (G : Skeleton V) (cut : Bool) (γ : G.ProdFun) (E : V → ℝ) : Prop :=
  ∀ R, RuleIntervalCheck G cut γ E R

end IntervalCheck

/-- **E-VI-29 (a), the fiber** (VI.29(a); cut arm by clause (C)). Let `G` be admissible
with start `s` at the charge `γ`, and let `Γ̄^tgt` be a target assigning a positive solved
charge to every rule, `γ_{Γ̄^tgt}(p) = γ(p) + Σ_S c_p(S)·Γ̄^tgt(S)`. A share vector `m` prices to
solved
charges `Γ̄ = Γ̄^tgt` exactly when at every rule `Σ_{p∈R} m_p/γ_{Γ̄^tgt}(p) = n_R/Γ̄^tgt(R)`;
`Γ̄^tgt` is then a fixed
point of `Φ_{γ,m}`.

Reading: `Γ̄_{γ,m}` is the from-zero solve `chargedLfp` of the priced skeleton (`G`
itself for `cut = false`, the cut skeleton on the cut arm, standing clause (C3): there `Γ̄^tgt`
targets the
piece solved charges `Γ̄^cut` and `γ_{Γ̄^tgt}` reads the in-component references). `γ_{Γ̄^tgt}` is
`prodChargeFun γ E`.
The solved charges through the productions and the pricing output at the target are
`targetFiber_output`. -/
theorem cutIf_chargedLfp_eq_iff_sum_div_prodChargeFun_eq {V : Type*} [Fintype V] [DecidableEq V] (G
    : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (E : V → ℝ)
    (hE : ∀ R, 0 < E R) :
    ∀ m : G.ProdFun, G.IsShareVector m →
      ((G.cutIf cut).chargedLfp γ m = E ↔
        ∀ R, ∑ p : G.Production R, m R p / (G.cutIf cut).prodChargeFun γ E R p =
          (G.n R : ℝ) / E R) ∧
      ((G.cutIf cut).chargedLfp γ m = E →
        (G.cutIf cut).IsNonnegFixedPoint γ m E) := by
  exact fun _ hm => ⟨Skeleton.chargedLfp_eq_iff_sum_div_prodChargeFun_eq
      (G.cutIf_productive cut
      hadm.productive) hadm.charge_pos hm hE,
      Skeleton.cutIf_isNonnegFixedPoint_of_chargedLfp_eq G s hadm cut
      hm⟩

/-- **E-VI-29 (a), solved charges through the productions and pricing output on the fiber**
(VI.29(a); cut arm by clause (C)). If shares `m`, a share vector or not, price to `Γ̄ = Γ̄^tgt`,
then the solved charge through every production is `γ_{Γ̄^tgt}(p)` and the pricing output is
`P(p|R) = m_p·Γ̄^tgt(R)/(n_R·γ_{Γ̄^tgt}(p))`.

Reading: the solved charges through the productions at the solution are
`prodChargeFun γ (chargedLfp γ m)`; the pricing
output is the drawn rows `drawnChart cut γ m` (the chart of the priced skeleton read on the
productions of `G`). -/
theorem targetFiber_output {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (γ : G.ProdFun) (cut : Bool) (E : V → ℝ) :
    ∀ m : G.ProdFun, (G.cutIf cut).chargedLfp γ m = E →
      (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).chargedLfp γ m) =
          (G.cutIf cut).prodChargeFun γ E ∧
        ∀ R (p : G.Production R), G.drawnChart cut γ m R p =
          m R p * E R / ((G.n R : ℝ) * (G.cutIf cut).prodChargeFun γ E R p) := by
  exact Skeleton.targetFiber_output G γ cut E

/-- **E-VI-29 (b), the check** (VI.29(b); cut arm by clause (C)). A share vector
pricing to `Γ̄ = Γ̄^tgt` exists exactly when at every rule `Γ̄^tgt(R)` lies strictly between the
least and
the largest `γ_{Γ̄^tgt}(p)` over `p ∈ R`, or equals their common value when all `γ_{Γ̄^tgt}(p)` of
the rule
agree; in particular a rule with one production forces `Γ̄^tgt(R) = γ_{Γ̄^tgt}(p)`.

Reading: the check is `PassesIntervalCheck` (per rule `RuleIntervalCheck`; "strictly between the
least and the largest" is "some `γ_{Γ̄^tgt}(p)` below `Γ̄^tgt(R)` and some above"). The share
vectors are the open simplex (positive, summing to `n_R` per rule: `IsShareVector`). The attainable
set is the slice of each rule's share simplex by its hyperplane
(`cutIf_chargedLfp_eq_iff_sum_div_prodChargeFun_eq`), a product of relatively open polytopes, and
the theorem says when it is not empty. The check needs no solve: it makes one comparison per
production. Equal shares are `chargedLfp_equalShares_eq_iff_sum_div_prodChargeFun`; the member
closest to a base law is E-VI-31 (b) at the conditions of `countConditions_solvedCharge_targets`. -/
theorem exists_chargedLfp_eq_iff_passesIntervalCheck {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (E : V → ℝ)
    (hE : ∀ R, 0 < E R) :
    ((∃ m : G.ProdFun, G.IsShareVector m ∧ (G.cutIf cut).chargedLfp γ m = E) ↔
      PassesIntervalCheck G cut γ E) ∧
    ∀ R, G.n R = 1 →
      (∃ m : G.ProdFun, G.IsShareVector m ∧ (G.cutIf cut).chargedLfp γ m = E) →
      ∀ p : G.Production R, (G.cutIf cut).prodChargeFun γ E R p = E R := by
  exact ⟨Skeleton.exists_isShareVector_chargedLfp_eq_iff
      (G.cutIf_productive cut
      hadm.productive) hadm.charge_pos hE, fun R hR hex p =>
      Skeleton.prodChargeFun_eq_of_n_eq_one G s hadm cut hE R hR hex p⟩

/-- **E-VI-29 (b), equal shares** (VI.29(b); cut arm by clause (C)). Equal shares lie
on the fiber of a target `Γ̄^tgt` (the hyperplane `Σ_{p∈R} 1/γ_{Γ̄^tgt}(p) = n_R/Γ̄^tgt(R)` at every
rule) exactly
when `Γ̄^tgt` is the equal-share pricing's own solved charges `Γ̄_{γ,𝟙}`.

Reading: equal shares are `equalShares` (`m ≡ 1`); membership in the attainable set is read through
the hyperplanes of `cutIf_chargedLfp_eq_iff_sum_div_prodChargeFun_eq`, so the statement is not a
tautology. -/
theorem chargedLfp_equalShares_eq_iff_sum_div_prodChargeFun {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (E : V → ℝ)
    (hE : ∀ R, 0 < E R) :
    (∀ R, ∑ p : G.Production R, G.equalShares R p / (G.cutIf cut).prodChargeFun γ E R p
        =
        (G.n R : ℝ) / E R) ↔
      (G.cutIf cut).chargedLfp γ G.equalShares = E := by
  exact (Skeleton.chargedLfp_eq_iff_sum_div_prodChargeFun_eq
      (G.cutIf_productive cut
      hadm.productive) hadm.charge_pos Skeleton.isShareVector_equalShares hE).symm

/-- **E-VI-29 (c), what a target can ask** (VI.29(c); cut arm by clause (C)). Every
target `Γ̄^tgt` passing the check is the solved charges of a safe pricing; a target failing the
check at a rule `R` is unattainable at every share vector, and at `R` the hyperplane of every
share vector misses `Γ̄^tgt`.

Reading: "the solved charges of a safe pricing (I.13)" is a share vector `m` with
`Γ̄_{γ,m} = Γ̄^tgt` at which the priced skeleton `PricesSafely`. "The refusal names the rule and its
interval" is stated as: at a rule `R` that fails the check (`¬ RuleIntervalCheck`), every share
vector fails the hyperplane at `R` and `Γ̄ = Γ̄^tgt`. Targets in expected counts are VI.24's
(`countTarget_closedForm`); the reading of a target here as one count equality per rule is
`countConditions_solvedCharge_targets`. Targets of expected sizes are
`lintegral_nodeCount_shareLaw_eq_iff_unitCharge`. -/
theorem exists_safe_chargedLfp_eq_of_passesIntervalCheck {V : Type*} [Fintype V] [DecidableEq V] (G
    : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (E : V → ℝ)
    (hE : ∀ R, 0 < E R) :
    (PassesIntervalCheck G cut γ E →
      ∃ m : G.ProdFun, G.IsShareVector m ∧ (G.cutIf cut).chargedLfp γ m = E ∧
        PricesSafely G cut γ m) ∧
    ∀ R, ¬ RuleIntervalCheck G cut γ E R → ∀ m : G.ProdFun, G.IsShareVector m →
      ∑ p : G.Production R, m R p / (G.cutIf cut).prodChargeFun γ E R p ≠ (G.n R : ℝ)
          / E R ∧
        (G.cutIf cut).chargedLfp γ m ≠ E := by
  exact ⟨Skeleton.exists_isShareVector_chargedLfp_eq_safe G s hadm cut hE, fun R hR _
      hm => ⟨Skeleton.sum_div_prodChargeFun_ne_of_not_check G s hadm cut hE R hR hm,
      Skeleton.chargedLfp_ne_of_not_check G s hadm cut hE R hR hm⟩⟩

/-- **E-VI-29 (c), targets of expected sizes** (VI.29(c); cut arm by clause (C)). A
target `Γ̄^tgt` of expected sizes per rule is the case `γ ≡ 1` (the expected size is the expected
charge at the unit charge), followed by the chart at the charge in force: a share
vector `m` at `γ` has expected size `Γ̄^tgt(R)` from every rule `R` exactly when its law is the
unit-charge pricing of a share vector `m₁` with `Γ̄_{γ_u,m₁} = Γ̄^tgt`; such an `m` exists exactly
when `Γ̄^tgt` passes the interval check at the unit charge.

Reading: the expected size from `R` is the lower integral of `nodeCount` under the law at
`(γ, m)` from `R` (`shareLaw`, drawn on `G`); the size is counted on `G` on both arms, so the
unit-charge pricing, its solved charges and its check are read on `G` itself (`cut = false`)
while `m` lives on the arm in force. "Followed by the chart at the charge in force" is the
equality of the drawn rows at `(γ, m)` with the unit-charge chart at `m₁`. -/
theorem lintegral_nodeCount_shareLaw_eq_iff_unitCharge {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (E : V → ℝ)
    (hE : ∀ R, 0 < E R) :
    (∀ m : G.ProdFun, G.IsShareVector m →
      ((∀ R, ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂G.shareLaw cut γ m R =
          ENNReal.ofReal (E R)) ↔
        ∃ m₁ : G.ProdFun, G.IsShareVector m₁ ∧ G.chargedLfp G.unitCharge m₁ = E ∧
          G.drawnChart cut γ m = G.chart G.unitCharge m₁)) ∧
    ((∃ m : G.ProdFun, G.IsShareVector m ∧ ∀ R,
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂G.shareLaw cut γ m R =
          ENNReal.ofReal (E R)) ↔
      PassesIntervalCheck G false G.unitCharge E) := by
  exact ⟨fun _ hm => Skeleton.lintegral_nodeCount_shareLaw_eq_iff G s hadm cut hE hm,
      Skeleton.exists_lintegral_nodeCount_shareLaw_eq_iff G s hadm cut hE⟩

/-- **Witness skeleton** `R → a | b` on one rule: two terminal productions, `false` is `a` and
`true` is `b`. The statement about it is `witness_intervalCheckGrammar_exists_chargedLfp_eq_iff`. -/
def intervalCheckGrammar : Skeleton Unit where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ _ := 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **E-VI-29, witness** (VI.29). On `R → a | b` at charges `γ(a) = 1`, `γ(b) = 3`
the interval is `(1, 3)`: a positive target `Γ̄^tgt(R) = e` is attained by some share vector exactly
when `1 < e < 3`; `Γ̄^tgt(R) = 2` is attained exactly at `m = (1/2, 3/2)`; `Γ̄^tgt(R) = 3` is
attained by
no share vector (it would need `m_a = 0`).

Reading: `intervalCheckGrammar` with `a = false`, `b = true`; the charge and the shares are written
as literals (`a` first). The skeleton has no references, so both arms price it alike and the clause
is stated for each. -/
theorem witness_intervalCheckGrammar_exists_chargedLfp_eq_iff :
    ∀ cut : Bool,
      (∀ e : ℝ, 0 < e →
        ((∃ m : intervalCheckGrammar.ProdFun, intervalCheckGrammar.IsShareVector m ∧
            (intervalCheckGrammar.cutIf cut).chargedLfp
              (fun _ p => cond (show Bool from p) 3 1) m = fun _ => e) ↔
          1 < e ∧ e < 3)) ∧
      {m : intervalCheckGrammar.ProdFun | intervalCheckGrammar.IsShareVector m ∧
          (intervalCheckGrammar.cutIf cut).chargedLfp
            (fun _ p => cond (show Bool from p) 3 1) m = fun _ => 2} =
        {fun _ p => cond (show Bool from p) (3 / 2) (1 / 2)} ∧
      ¬ ∃ m : intervalCheckGrammar.ProdFun, intervalCheckGrammar.IsShareVector m ∧
          (intervalCheckGrammar.cutIf cut).chargedLfp
            (fun _ p => cond (show Bool from p) 3 1) m = fun _ => 3 := by
  exact fun cut => ⟨fun e he => IntervalCheckWitness.exists_chargedLfp_eq_iff cut e he,
      IntervalCheckWitness.setOf_chargedLfp_eq_two cut,
      IntervalCheckWitness.not_exists_chargedLfp_eq_three cut⟩

/-! ### VI.30 — a prior read as counts: the MAP estimate -/

/-- **E-VI-30 (a), the pseudo-counts conserve flow** (VI.30(a); cut arm by clause (C)). For every
weighted corpus (the empty one included), every base share vector `m⁰` and every
prior strength `N^pr > 0`: the base's expected uses `t^0_s` are strictly positive and conserve flow
with root mass `𝟙_s`; the augmented counts `cnt^pr = cnt + N^pr·t^0_s` are strictly positive,
conserve flow with root mass `(Σ_i ω_i + N^pr)·𝟙_s` and are anchored.

Reading: `t^0_s` is `drawnUses cut γ m0 s` (the expected uses of the law the pricing at `(γ, m⁰)`
draws on `G`), `cnt^pr` is `Corpus.augmentedCount`, `Σ_i ω_i` is `totalWeight`. Flow and anchoring
are stated on `G` (the clause's root mass) and on the priced skeleton with the root mass read by
`rootMassAt` (clause (C2): on the cut arm the cut root mass), where the count system of the MAP
estimate reads them. The consequences for `m̂^pr` are
`isShareVector_mapEstimate_lintegral_useCount`. -/
theorem augmentedCount_pos_conservesFlow_isAnchored {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (c : G.Corpus s) (ω₀ : ℝ) (hω₀ : 0 < ω₀) :
    (∀ R (p : G.Production R), 0 < G.drawnUses cut γ m0 s R p) ∧
    G.ConservesFlow (G.drawnUses cut γ m0 s) (Pi.single s 1) ∧
    (G.cutIf cut).ConservesFlow (G.drawnUses cut γ m0 s)
      (rootMassAt cut G (G.drawnUses cut γ m0 s) (Pi.single s 1)) ∧
    (∀ R (p : G.Production R), 0 < c.augmentedCount cut γ m0 ω₀ R p) ∧
    G.ConservesFlow (c.augmentedCount cut γ m0 ω₀) (Pi.single s (c.totalWeight + ω₀)) ∧
    G.IsAnchored (c.augmentedCount cut γ m0 ω₀) (Pi.single s (c.totalWeight + ω₀)) ∧
    (G.cutIf cut).ConservesFlow (c.augmentedCount cut γ m0 ω₀)
      (rootMassAt cut G (c.augmentedCount cut γ m0 ω₀) (Pi.single s (c.totalWeight + ω₀))) ∧
    (G.cutIf cut).IsAnchored (c.augmentedCount cut γ m0 ω₀)
      (rootMassAt cut G (c.augmentedCount cut γ m0 ω₀) (Pi.single s (c.totalWeight + ω₀))) := by
  exact ⟨drawnUses_pos hadm cut hm0, conservesFlow_drawnUses hadm cut hm0,
    conservesFlow_cutIf (conservesFlow_drawnUses hadm cut hm0) cut,
    c.augmentedCount_pos hadm cut hm0 hω₀, c.conservesFlow_augmentedCount hadm cut hm0 hω₀.le,
    c.isAnchored_augmentedCount hadm cut hm0 hω₀,
    conservesFlow_cutIf (c.conservesFlow_augmentedCount hadm cut hm0 hω₀.le) cut,
    isAnchored_cutIf (c.conservesFlow_augmentedCount hadm cut hm0 hω₀.le)
      (c.isAnchored_augmentedCount hadm cut hm0 hω₀) cut⟩

/-- **E-VI-30 (a), the MAP estimate** (VI.30(a); cut arm by clause (C)). For every
weighted corpus, base share vector `m⁰` and strength `N^pr > 0`, the MAP estimate `m̂^pr` is a
strictly positive share vector (no mask, no gate, no floor), and its law is the one whose expected
uses per derivation from `s` are `cnt^pr/(Σ_i ω_i + N^pr)`: it has those expected uses, and every
share vector whose law has them is `m̂^pr`. The empty corpus gives `m̂^pr = m⁰`.

Reading: `m̂^pr` is `Corpus.mapEstimate` (the count-system shares of `cnt^pr` on the priced
skeleton);
"strictly positive share vector" is `IsShareVector`. The expected uses of the law at `(γ, m̂^pr)`
are the lower integrals of `useCount` under `shareLaw`, as in E-VI-24. The empty corpus is a
corpus of size zero. -/
theorem isShareVector_mapEstimate_lintegral_useCount {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (c : G.Corpus s) (ω₀ : ℝ) (hω₀ : 0 < ω₀) :
    G.IsShareVector (c.mapEstimate cut γ m0 ω₀) ∧
    (∀ R (p : G.Production R), ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞)
        ∂G.shareLaw cut γ (c.mapEstimate cut γ m0 ω₀) s =
      ENNReal.ofReal (c.augmentedCount cut γ m0 ω₀ R p / (c.totalWeight + ω₀))) ∧
    (∀ m : G.ProdFun, G.IsShareVector m →
      (∀ R (p : G.Production R), ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ m s =
        ENNReal.ofReal (c.augmentedCount cut γ m0 ω₀ R p / (c.totalWeight + ω₀))) →
      m = c.mapEstimate cut γ m0 ω₀) ∧
    (c.size = 0 → c.mapEstimate cut γ m0 ω₀ = m0) := by
  exact ⟨c.isShareVector_mapEstimate hadm cut hm0 hω₀,
    c.lintegral_useCount_mapEstimate hadm cut hm0 hω₀,
    fun m hm h => c.eq_mapEstimate_of_lintegral_useCount hadm cut hm0 hω₀ hm h,
    c.mapEstimate_of_size_eq_zero hadm cut hm0 hω₀⟩

/-- **E-VI-30 (b), what the prior adds, read at the output** (VI.30(b); cut arm by clause (C)). The
pricing output of `m̂^pr` is
`P(p|R) = (cnt(p) + N^pr·t^0_s(p)) / (cnt(R) + N^pr·v⁰_s(R))` at every rule; at every rule the
corpus never visits it is the base's output `P⁰(·|R)` exactly.

Reading: the pricing output is the drawn rows `drawnChart cut γ`; `v⁰_s` is the tree-law visitation
of the base's drawn rows `drawnTreeLawVisitation cut γ m0 s`, `t^0_s = drawnUses cut γ m0 s`,
`cnt(R)` is `ruleCount`; a rule the corpus never visits is `¬ IsVisited`. "Each visit carrying the
base's output row" is the identity `t^0_s(p) = v⁰_s(R)·P⁰(p|R)` (`drawnUses_apply`), not a further
clause.
-/
theorem drawnChart_mapEstimate_eq_augmented_ratio {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (c : G.Corpus s) (ω₀ : ℝ) (hω₀ : 0 < ω₀) :
    (∀ R (p : G.Production R), G.drawnChart cut γ (c.mapEstimate cut γ m0 ω₀) R p =
      (c.count R p + ω₀ * G.drawnUses cut γ m0 s R p) /
        (c.ruleCount R + ω₀ * G.drawnTreeLawVisitation cut γ m0 s R)) ∧
    ∀ R, ¬ c.IsVisited R → ∀ p : G.Production R,
      G.drawnChart cut γ (c.mapEstimate cut γ m0 ω₀) R p = G.drawnChart cut γ m0 R p := by
  exact ⟨c.drawnChart_mapEstimate_eq hadm cut hm0 hω₀,
    fun R hR p => c.drawnChart_mapEstimate_of_not_isVisited hadm cut hm0 hω₀ hR p⟩

/-- **E-VI-30 (c), optimality: the program's MAP** (VI.30(c); cut arm by clause (C)). `m̂^pr` is
the unique maximiser of the augmented likelihood `ℓ^pr` over share vectors at `γ`;
over every proper assignment of rows `Q`, subcritical or not, the augmented counts' likelihood
`Π_R Π_{p∈R} Q(p|R)^{cnt^pr(p)}` is at most its value at the count ratios `cnt^pr(p)/cnt^pr(R)`, and
attains it only there; the count ratios are the pricing output of `m̂^pr`.

Reading: `ℓ^pr` is `Corpus.augmentedLogLik` (at a share vector the drawn rows are strictly positive,
so its logarithms are genuine). Over proper rows, which may vanish, the value
`Σ_R Σ_{p∈R} cnt^pr(p)·ln Q(p|R)` is read through its exponential, the product of real powers (a
zero row entry gives the product zero, never a junk `log 0 = 0`), as in E-VI-4 (b); "proper" is
`IsProperLaw`, with no subcriticality asked. The prior factor `Π_p P(p|R)^{N^pr t^0_s(p)}` is the
prior part of the augmented counts in `Corpus.augmentedLogLik_eq`, not a clause. Nothing is claimed
about a Dirichlet reading of that factor, a density on share vectors, or a mode in share
coordinates. -/
theorem mapEstimate_maximizes_augmentedLogLik {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (c : G.Corpus s) (ω₀ : ℝ) (hω₀ : 0 < ω₀) :
    (∀ m : G.ProdFun, G.IsShareVector m →
      c.augmentedLogLik cut γ m0 ω₀ m ≤
        c.augmentedLogLik cut γ m0 ω₀ (c.mapEstimate cut γ m0 ω₀)) ∧
    (∀ m : G.ProdFun, G.IsShareVector m →
      c.augmentedLogLik cut γ m0 ω₀ m =
          c.augmentedLogLik cut γ m0 ω₀ (c.mapEstimate cut γ m0 ω₀) →
        m = c.mapEstimate cut γ m0 ω₀) ∧
    (∀ Q : G.ProdFun, G.IsProperLaw Q →
      ∏ R, ∏ p : G.Production R, Q R p ^ c.augmentedCount cut γ m0 ω₀ R p ≤
        ∏ R, ∏ p : G.Production R, (c.augmentedCount cut γ m0 ω₀ R p /
          G.ruleMass (c.augmentedCount cut γ m0 ω₀) R) ^ c.augmentedCount cut γ m0 ω₀ R p) ∧
    (∀ Q : G.ProdFun, G.IsProperLaw Q →
      ∏ R, ∏ p : G.Production R, Q R p ^ c.augmentedCount cut γ m0 ω₀ R p =
          ∏ R, ∏ p : G.Production R, (c.augmentedCount cut γ m0 ω₀ R p /
            G.ruleMass (c.augmentedCount cut γ m0 ω₀) R) ^ c.augmentedCount cut γ m0 ω₀ R p →
        Q = fun R p => c.augmentedCount cut γ m0 ω₀ R p /
          G.ruleMass (c.augmentedCount cut γ m0 ω₀) R) ∧
    (fun R p => c.augmentedCount cut γ m0 ω₀ R p / G.ruleMass (c.augmentedCount cut γ m0 ω₀) R) =
      G.drawnChart cut γ (c.mapEstimate cut γ m0 ω₀) := by
  exact ⟨fun m hm => c.augmentedLogLik_le_mapEstimate hadm cut hm0 hω₀ hm,
    fun m hm h => c.eq_mapEstimate_of_augmentedLogLik_eq hadm cut hm0 hω₀ hm h,
    fun Q hQ => prod_rpow_le_prod_countRatio_rpow hQ
      (fun R p => (c.augmentedCount_pos hadm cut hm0 hω₀ R p).le),
    fun Q hQ h => eq_countRatio_of_prod_rpow_eq hQ
      (c.augmentedCount_pos hadm cut hm0 hω₀) h,
    c.countRatio_augmentedCount_eq_drawnChart hadm cut hm0 hω₀⟩

/-- **E-VI-30 (d), the ends of the strength** (VI.30(d); cut arm by clause (C)).
For every weighted corpus and base share vector `m⁰`: `N^pr ↦ m̂^pr` is continuous on `(0, ∞)`;
`m̂^pr → m⁰` as `N^pr → ∞`; as `N^pr → 0` the output rows at the rules the corpus visits tend to the
corpus frequencies `cnt(p)/cnt(R)`.

Reading: continuity and limits are in the product topology on production functions (entrywise);
`N^pr → 0` is from the right. "The plug-in estimator's output there (VI.4)" is E-VI-4 (a) (the
plug-in's output at a visited rule is `cnt(p)/cnt(R)`), cited, not restated. The limit of the
shares as `N^pr → 0` at every rule is `mapEstimate_zero_limit`. -/
theorem continuousOn_mapEstimate_and_tendsto_base {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (c : G.Corpus s) :
    ContinuousOn (fun ω₀ : ℝ => c.mapEstimate cut γ m0 ω₀) (Set.Ioi 0) ∧
    Tendsto (fun ω₀ : ℝ => c.mapEstimate cut γ m0 ω₀) atTop (𝓝 m0) ∧
    ∀ R, c.IsVisited R → ∀ p : G.Production R,
      Tendsto (fun ω₀ : ℝ => G.drawnChart cut γ (c.mapEstimate cut γ m0 ω₀) R p) (𝓝[>] 0)
        (𝓝 (c.count R p / c.ruleCount R)) := by
  exact ⟨c.continuousOn_mapEstimate hadm cut hm0, c.tendsto_mapEstimate_atTop hadm cut hm0,
    fun R hR p => c.tendsto_drawnChart_mapEstimate_zero hadm cut hm0 hR p⟩

/-- **E-VI-30 (d), the limit of the shares as `N^pr → 0`** (VI.30(d); cut arm by clause (C)). For
every weighted corpus and base share vector `m⁰`, the shares `m̂^pr` converge at
every rule as `N^pr → 0`. The limit is the count-system share vector of the counts `cnt` on the
visited rules and the base's expected uses `t^0_s` on the others: a closed share vector, priced by
its
mask (subcritical), whose output is the corpus frequencies `cnt(p)/cnt(R)` on the visited rules and
the base's output `P⁰(·|R)` on the others, and which is zero at the zero-count productions of the
visited rules.

Reading: `N₀` is the mixed count vector (`0 < ruleCount R` is `IsVisited R`), `m₀` its shares
`countSystemShares` on the priced skeleton (clause (C2): the count system of `G_cut` on the cut
arm), the object `Corpus.mapEstimate` reads at `cnt^pr`; both enter by their defining equations. The
limit is from the right, in the product topology on production functions. "Closed share vector,
priced by its mask" is `IsGatedClosedShare` of the priced skeleton and `PricesByMask` (which carries
the subcriticality on `G`); the output is the re-priced output `repricedOutput`, as there; `P⁰` is
`drawnChart cut γ m0`. Only the ratios of the counts within a rule matter, so the corpus counts and
`t^0_s` (root mass one) can be mixed. At the unvisited rules the limit need not be the row that
`m̂^pl` keeps there: `witness_resolventGraph_mapEstimate_zero_limit_ne_base`. -/
theorem mapEstimate_zero_limit {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (c : G.Corpus s) (N₀ m₀ : G.ProdFun)
    (hN₀ : N₀ = fun R p => if 0 < c.ruleCount R then c.count R p else G.drawnUses cut γ m0 s R p)
    (hm₀ : m₀ = (G.cutIf cut).countSystemShares γ m0 N₀) :
    Tendsto (fun ω₀ : ℝ => c.mapEstimate cut γ m0 ω₀) (𝓝[>] 0) (𝓝 m₀) ∧
    (G.cutIf cut).IsGatedClosedShare m₀ ∧ PricesByMask G cut γ m₀ ∧
    (∀ R, c.IsVisited R → ∀ p : G.Production R,
      (G.cutIf cut).repricedOutput γ m₀ R p = c.count R p / c.ruleCount R) ∧
    (∀ R, ¬ c.IsVisited R → ∀ p : G.Production R,
      (G.cutIf cut).repricedOutput γ m₀ R p = G.drawnChart cut γ m0 R p) ∧
    ∀ R, c.IsVisited R → ∀ p : G.Production R, c.count R p = 0 → m₀ R p = 0 := by
  exact match Corpus.mapEstimate_zero_limit G s γ hadm cut m0 hm0 c N₀ m₀ hN₀ hm₀ with
    | ⟨ht, hg, hp, h3, h4, h5⟩ => ⟨ht, hg, ⟨_, hp⟩, h3, h4, h5⟩

/-- **E-VI-30 (d), witness: the limit at an unvisited rule is not the plug-in's row** (VI.30(d)). On
`A → ⟨B⟩ | a`, `B → ⟨A⟩ | b` at the unit charge, from the corpus of the one derivation `A → a`: for
every base share vector `m⁰`, the shares `m̂^pr` converge as `N^pr → 0`, and at both productions of
the unvisited rule `B` the limit differs from the shares of `m⁰`, which `m̂^pl` keeps there.

Reading: the skeleton is `resolventGraph` with the start `A = 0`; production `true` is the reference
and `false` the terminal one; "the corpus of the one derivation" is every corpus with those counts,
and one exists. The full arm. -/
theorem witness_resolventGraph_mapEstimate_zero_limit_ne_base :
    (∃ c : resolventGraph.Corpus 0, c.count =
      fun R p => if R = 0 ∧ (show Bool from p) = false then 1 else 0) ∧
    ∀ (m0 : resolventGraph.ProdFun), resolventGraph.IsShareVector m0 →
      ∀ c : resolventGraph.Corpus 0,
        (c.count = fun R p => if R = 0 ∧ (show Bool from p) = false then 1 else 0) →
        ∃ m₀ : resolventGraph.ProdFun,
          Tendsto (fun ω₀ : ℝ => c.mapEstimate false resolventGraph.unitCharge m0 ω₀) (𝓝[>] 0)
            (𝓝 m₀) ∧
          ∀ p : resolventGraph.Production 1,
            plugInAt false c resolventGraph.unitCharge m0 1 p = m0 1 p ∧ m₀ 1 p ≠ m0 1 p := by
  exact ⟨PriorMapWitness.exists_corpus_return,
    fun _ hm0 c hc => PriorMapWitness.mapEstimate_zero_limit_ne_base hm0 c hc⟩

/-- **E-VI-30, witness: pseudo-counts that conserve flow, against per-rule ones** (VI.30). On `S →
⟨S⟩⟨S⟩ | ε` at unit charge, the base `m⁰ = (14/9, 4/9)` has output rows
`(1/3, 2/3)` and expected uses `t^0_s = (1, 2)`. For the corpus of the one derivation `S → ε`
(`cnt = (0, 1)`) at `N^pr = 1`: `cnt^pr = (1, 3)`, conserving flow with root mass `2`; the output
rows
of `m̂^pr` are `(1/4, 3/4)`, its expected size is `2`, and `m̂^pr = (5/4, 3/4)`. One pseudo-count
per production with no data would fill the critical row `(1/2, 1/2)`, which no share vector prices.

Reading: `treeGrammar` (production `true` is `⟨S⟩⟨S⟩`, `false` is `ε`; literals list `true`
first); full skeleton (one rule: the cut skeleton is the same). "The corpus of the one derivation
`S → ε`" is every corpus with counts `(0, 1)` (its derivations are the one-node one, total weight
one); such a corpus exists. The expected size is the lower integral of `nodeCount`. The critical
row is stated as in `witness_treeSkeleton_drawnChart_ne_half`: it is the output of no share vector
at any positive charge, on either arm; no row is formed from counts. -/
theorem witness_treeSkeleton_mapEstimate_drawnChart_ne_half :
    treeGrammar.chart treeGrammar.unitCharge
        (fun _ p => cond (show Bool from p) (14 / 9) (4 / 9)) =
      (fun _ p => cond (show Bool from p) (1 / 3) (2 / 3)) ∧
    treeGrammar.drawnUses false treeGrammar.unitCharge
        (fun _ p => cond (show Bool from p) (14 / 9) (4 / 9)) () =
      (fun _ p => cond (show Bool from p) 1 2) ∧
    (∃ c : treeGrammar.Corpus (), c.count = fun _ p => cond (show Bool from p) 0 1) ∧
    (∀ c : treeGrammar.Corpus (), c.count = (fun _ p => cond (show Bool from p) 0 1) →
      c.augmentedCount false treeGrammar.unitCharge
          (fun _ p => cond (show Bool from p) (14 / 9) (4 / 9)) 1 =
        (fun _ p => cond (show Bool from p) 1 3) ∧
      treeGrammar.ConservesFlow (fun _ p => cond (show Bool from p) 1 3) (fun _ => 2) ∧
      treeGrammar.drawnChart false treeGrammar.unitCharge
          (c.mapEstimate false treeGrammar.unitCharge
            (fun _ p => cond (show Bool from p) (14 / 9) (4 / 9)) 1) =
        (fun _ p => cond (show Bool from p) (1 / 4) (3 / 4)) ∧
      ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
          ∂treeGrammar.shareLaw false treeGrammar.unitCharge
            (c.mapEstimate false treeGrammar.unitCharge
              (fun _ p => cond (show Bool from p) (14 / 9) (4 / 9)) 1) () = 2 ∧
      c.mapEstimate false treeGrammar.unitCharge
          (fun _ p => cond (show Bool from p) (14 / 9) (4 / 9)) 1 =
        (fun _ p => cond (show Bool from p) (5 / 4) (3 / 4))) ∧
    ∀ (cut : Bool) (γ m : treeGrammar.ProdFun), treeGrammar.IsPositiveCharge γ →
      treeGrammar.IsShareVector m → treeGrammar.drawnChart cut γ m ≠ fun _ _ => 1 / 2 := by
  exact PriorMapWitness.prior_map_witness

/-- **E-VI-4′(e), consistency** (VI.4′(e); cut arm by clause (C)). Under (DM), for
the unweighted counts of the first `n` draws, at every fixed prior strength `N^pr` (any real) and
every base `m⁰`, the MAP estimate `m̂^pr → m_true` almost surely at every production: the
pseudo-counts `N^pr·t^0_s` are fixed while the counts grow with `n`, so `cnt^pr/n → t^{m_true}_s`.

Reading: `m̂^pr` is `Corpus.mapEstimate` of `sampleCorpus` (the unweighted corpus of the first `n`
draws); the strength `N^pr` and the base `m⁰` (any production function) are fixed before the draws,
so the null set may depend on them. That `cnt^pr/n → t^{m_true}_s` is the reason, not a clause.

Widened: `m⁰` need not be a share vector, nor `N^pr` positive.

Widened: that `P` is a probability measure is not asked: the draws have a law, so it is one. -/
theorem ae_tendsto_mapEstimate {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar) (ω₀ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : ℕ → Ω → G.Derivation s) (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    ∀ᵐ ω ∂P, ∀ R (p : G.Production R),
      Tendsto (fun n => (sampleCorpus (fun i => τ i ω) n).mapEstimate cut γ m0 ω₀ R p) atTop
        (𝓝 (mstar R p)) := by
  exact Skeleton.ae_tendsto_mapEstimate G s γ hadm cut mstar m0 hmstar ω₀ P τ hdata

/-! ### VI.31 — count conditions: the closest pricing, or a certificate -/

/-- **E-VI-31 (a), the count function** (VI.31(a); cut arm by clause (C)). Let
`P_{γ⁰,m⁰}` be a base law. For every share vector `m`, `KL_s(P_{γ,m} ‖ P_{γ⁰,m⁰}) = 𝒦(t^m_s)`; `𝒦`
is convex on
`[0, ∞)^{productions}`; and the set of laws `{P_{γ,m} : m ∈ ℳ}` does not depend on the charge:
it is the same at every positive charge, on either arm.

Reading: a base law is the drawn rows `P_{γ⁰,m⁰} = drawnChart cutb γb mb` of a share vector `mb` at
a positive charge `γb` on an arm `cutb` (the library `IsBaseLaw`, unpacked so that its law
`shareLaw cutb γb mb s` can be named); this ranges over every base law. `KL_s` is
`InformationTheory.discreteRelEntropy` on `Der(s)` (in `[0, ∞]`), `t^m_s = drawnUses cut γ m s`,
`𝒦 = countDivergence P_{γ⁰,m⁰}`. A list of `k` count conditions `(a, ā)` is met by `N` when
`Σ_p a_i(p) N(p) ≤ a_{i,0}` for every `i` (an equality is two conditions; `a_{i,0}` is `abar i`),
and `ℳ` at `(cut, γ)` is the set of share vectors whose expected uses meet the conditions
(`MeetsCountConditions`); "does not depend on `γ`" is the equality of the images of `ℳ` under
`m ↦ P_{γ,m}` at any two admissible charges and arms (the conditions and `𝒦` do not mention the
charge). The strict convexity of `𝒦` is `countConditions_strictConvexOn`. -/
theorem countDivergence_eq_discreteRelEntropy_and_convexOn {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut cutb : Bool) (γb mb : G.ProdFun)
    (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) :
    (∀ m : G.ProdFun, G.IsShareVector m →
      InformationTheory.discreteRelEntropy (G.shareLaw cut γ m s) (G.shareLaw cutb γb mb s) =
        ENNReal.ofReal (G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut γ m s))) ∧
    ConvexOn ℝ {N : G.ProdFun | ∀ R (p : G.Production R), 0 ≤ N R p}
      (G.countDivergence (G.drawnChart cutb γb mb)) ∧
    ∀ (k : ℕ) (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) (cut' : Bool) (γ' : G.ProdFun),
      G.IsAdmissibleGrammar s γ' →
      (fun m => G.shareLaw cut γ m s) ''
          {m : G.ProdFun | G.IsShareVector m ∧
            G.MeetsCountConditions a abar (G.drawnUses cut γ m s)} =
        (fun m => G.shareLaw cut' γ' m s) ''
          {m : G.ProdFun | G.IsShareVector m ∧
            G.MeetsCountConditions a abar (G.drawnUses cut' γ' m s)} := by
  exact ⟨fun _ hm => Skeleton.discreteRelEntropy_shareLaw_eq_countDivergence hadm cut cutb hm
      hγb hmb, Skeleton.convexOn_countDivergence (Skeleton.drawnChart_safe
      (hadm.of_isPositiveCharge hγb) cutb hmb).2.1, fun k a abar cut' _ hadm' =>
      Skeleton.image_shareLaw_meetsCountConditions_eq G s hadm hadm' cut cut' k a abar⟩

/-- **E-VI-31 (a), strict convexity of the count function** (VI.31(a)). For every
base law `P_{γ⁰,m⁰}`, `𝒦` is strictly convex along every segment joining two distinct strictly
positive vectors that conserve flow with root mass `𝟙_s`.

Reading: the base law as in `countDivergence_eq_discreteRelEntropy_and_convexOn`; "strictly convex
along every segment joining two distinct such vectors" is `StrictConvexOn` on the (convex) set of
vectors strictly positive at every production and conserving flow with root mass `𝟙_s` on `G`: for
two distinct members and `t ∈ (0, 1)` the value at the convex combination is strictly below the
combination of the values. Both endpoints are asked to be strictly positive at every production;
vectors with zero entries are in `strictConvexOn_countDivergence_of_isAnchored`. -/
theorem countConditions_strictConvexOn {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s :
    V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cutb : Bool) (γb mb : G.ProdFun)
    (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) :
    StrictConvexOn ℝ
      {N : G.ProdFun | (∀ R (p : G.Production R), 0 < N R p) ∧ G.ConservesFlow N (Pi.single s 1)}
      (G.countDivergence (G.drawnChart cutb γb mb)) := by
  exact Skeleton.countConditions_strictConvexOn G s γ hadm cutb γb mb hγb hmb

/-- **E-VI-31 (a), strict convexity where entries vanish** (VI.31(a)). At strictly positive rows
`P`, on every skeleton and for every root mass `r`, `𝒦_P` is strictly convex on the count vectors
that conserve flow with root mass `r` and are anchored at it; their entries may vanish.

Reading: "anchored at `r`" is `IsAnchored`: every rule with positive mass is reached from the root
mass through productions of positive count. That it cannot be dropped is
`witness_countRefusalSkeleton_not_strictConvexOn`. -/
theorem strictConvexOn_countDivergence_of_isAnchored {V : Type*} [Fintype V] {G : Skeleton V}
    {P : G.ProdFun} (hP : G.IsPositiveLaw P)
    (r : V → ℝ) :
    StrictConvexOn ℝ {N : G.ProdFun | G.ConservesFlow N r ∧ G.IsAnchored N r}
      (G.countDivergence P) := by
  exact Skeleton.strictConvexOn_countDivergence_of_isAnchored hP r

/-- **E-VI-31 (a), anchored flows are fixed by their rows** (VI.31(a)). Two count vectors that
conserve flow with the same root mass, are anchored at it, and have equal relative frequencies
`N(p)/N(R)` at every rule where both have positive mass, are equal.

Reading: at a rule where only one of them has mass nothing is asked. -/
theorem eq_of_isAnchored_of_countRows_eq_of_ruleMass_pos {V : Type*} [Fintype V] {G : Skeleton V}
    {N M : G.ProdFun} {a : V → ℝ}
    (hN : G.ConservesFlow N a) (hM : G.ConservesFlow M a) (haN : G.IsAnchored N a)
    (haM : G.IsAnchored M a)
    (hrow : ∀ R, 0 < G.ruleMass N R → 0 < G.ruleMass M R → ∀ p : G.Production R,
      N R p / G.ruleMass N R = M R p / G.ruleMass M R) : N = M := by
  exact Skeleton.eq_of_isAnchored_of_countRows_eq_of_ruleMass_pos hN hM haN haM hrow

/-- **E-VI-31 (b), existence and uniqueness; no minimiser at a face** (VI.31(b); cut arm by clause
(C)). If `ℳ` is nonempty, exactly one `m⋆ ∈ ℳ` minimises
`KL_s(P_{γ,m} ‖ P_{γ⁰,m⁰})` over `ℳ`. Its expected uses `N⋆ = t^{m⋆}_s` are strictly positive,
conserve
flow with root mass `𝟙_s`, meet the conditions, and are the unique minimiser of `𝒦` over the
closure of the set of strictly positive vectors that conserve flow with root mass `𝟙_s` and meet
the conditions (so over that set too). `m⋆ = 𝔪_{Γ̄_{N⋆}}[N⋆]`; at every other admissible charge `γ′`
(on
either arm) the minimiser is the re-chart `χ_{γ′}^{-1}(P_{γ,m⋆})`.

Reading: the base law, `KL_s`, `t^m_s`, `𝒦` and `ℳ` as in
`countDivergence_eq_discreteRelEntropy_and_convexOn`. "Exactly one minimiser" is a member of `ℳ`
whose divergence is at most that of every member, and equal to it only at itself. The closure is in
the product topology on production functions; the set lies in its closure, so the closure clause
gives the clause over the set. `𝔪_{Γ̄_{N⋆}}[N⋆]` is `countSystemShares` of the priced skeleton (any
`m⁰`: `N⋆` is positive at every rule). The re-chart is the chart's read-off on the priced skeleton
at `γ′` (`chartInv`, as in E-VI-4 (c)); it is stated to lie in `ℳ` at `γ′` and to minimise there
(uniqueness there is this clause at `γ′`). -/
theorem countConditions_closest_theory {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s :
    V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut cutb : Bool) (γb mb : G.ProdFun)
    (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) (k : ℕ) (a : Fin k → G.ProdFun)
    (abar : Fin k → ℝ)
    (hA : ∃ m : G.ProdFun, G.IsShareVector m ∧
      G.MeetsCountConditions a abar (G.drawnUses cut γ m s)) :
    ∃ mstar : G.ProdFun,
      (G.IsShareVector mstar ∧ G.MeetsCountConditions a abar (G.drawnUses cut γ mstar s)) ∧
      (∀ m : G.ProdFun, G.IsShareVector m →
        G.MeetsCountConditions a abar (G.drawnUses cut γ m s) →
        InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
            (G.shareLaw cutb γb mb s) ≤
          InformationTheory.discreteRelEntropy (G.shareLaw cut γ m s)
            (G.shareLaw cutb γb mb s)) ∧
      (∀ m : G.ProdFun, G.IsShareVector m →
        G.MeetsCountConditions a abar (G.drawnUses cut γ m s) →
        InformationTheory.discreteRelEntropy (G.shareLaw cut γ m s)
            (G.shareLaw cutb γb mb s) =
          InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
            (G.shareLaw cutb γb mb s) →
        m = mstar) ∧
      (∀ R (p : G.Production R), 0 < G.drawnUses cut γ mstar s R p) ∧
      G.ConservesFlow (G.drawnUses cut γ mstar s) (Pi.single s 1) ∧
      (∀ N ∈ closure {N : G.ProdFun | (∀ R (p : G.Production R), 0 < N R p) ∧
          G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N},
        G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut γ mstar s) ≤
            G.countDivergence (G.drawnChart cutb γb mb) N ∧
          (G.countDivergence (G.drawnChart cutb γb mb) N =
              G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut γ mstar s) →
            N = G.drawnUses cut γ mstar s)) ∧
      (∀ m0 : G.ProdFun,
        mstar = (G.cutIf cut).countSystemShares γ m0 (G.drawnUses cut γ mstar s)) ∧
      ∀ (cut' : Bool) (γ' : G.ProdFun), G.IsAdmissibleGrammar s γ' →
        G.IsShareVector ((G.cutIf cut').chartInv γ' (G.drawnChart cut γ mstar)) ∧
        G.MeetsCountConditions a abar (G.drawnUses cut' γ'
          ((G.cutIf cut').chartInv γ' (G.drawnChart cut γ mstar)) s) ∧
        ∀ m : G.ProdFun, G.IsShareVector m →
          G.MeetsCountConditions a abar (G.drawnUses cut' γ' m s) →
          InformationTheory.discreteRelEntropy (G.shareLaw cut' γ'
              ((G.cutIf cut').chartInv γ' (G.drawnChart cut γ mstar)) s)
              (G.shareLaw cutb γb mb s) ≤
            InformationTheory.discreteRelEntropy (G.shareLaw cut' γ' m s)
              (G.shareLaw cutb γb mb s) := by
  exact Skeleton.countConditions_closest_theory G s γ hadm cut cutb γb mb hγb hmb k a abar hA

/-- **E-VI-31 (b), the infinite slope at a zero** (VI.31(b); cut arm by clause (C)). Let `N` lie in
the closure of the set of strictly positive vectors that conserve flow with root mass `𝟙_s` and meet
the conditions, and let some entry of `N` be zero. Then some rule of positive mass has a production
with `N(p) = 0`, and along the segment from `N` to any member `N₁` of the set `𝒦` leaves `N` with
slope `−∞`: this is why no minimiser over the closure has a zero.

Reading: the base law and `𝒦` as in `countDivergence_eq_discreteRelEntropy_and_convexOn`; the slope
is the limit of the difference quotient of `𝒦` at `N + t(N₁ − N)` as `t ↓ 0`. -/
theorem countConditions_slope_at_zero {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cutb : Bool) (γb mb : G.ProdFun)
    (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) (k : ℕ) (a : Fin k → G.ProdFun)
    (abar : Fin k → ℝ) (N N₁ : G.ProdFun)
    (hN : N ∈ closure {N : G.ProdFun | (∀ R (p : G.Production R), 0 < N R p) ∧
      G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N})
    (hN₁ : N₁ ∈ {N : G.ProdFun | (∀ R (p : G.Production R), 0 < N R p) ∧
      G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N})
    (h0 : ∃ R, ∃ p : G.Production R, N R p = 0) :
    (∃ R, ∃ p : G.Production R, 0 < G.ruleMass N R ∧ N R p = 0) ∧
    Tendsto (fun t : ℝ => (G.countDivergence (G.drawnChart cutb γb mb) ((1 - t) • N + t • N₁) -
      G.countDivergence (G.drawnChart cutb γb mb) N) / t) (𝓝[>] 0) atBot := by
  exact Skeleton.tendsto_slope_countDivergence_atBot hadm
    (Skeleton.drawnChart_safe (hadm.of_isPositiveCharge hγb) cutb hmb).2.1 hN hN₁
    h0.choose_spec.choose_spec

/-- **E-VI-31 (c), closest among all laws** (VI.31(c); cut arm by clause (C)). Every law `μ` on
`Der(s)` with `KL_s(μ ‖ P_{γ⁰,m⁰}) < ∞` has finite expected size. If the expected uses of a law `μ`
meet the conditions, at finite divergence or not, then `KL_s(μ ‖ P_{γ⁰,m⁰}) ≥ KL_s(P⋆ ‖ P_{γ⁰,m⁰})`,
`P⋆ = P_{γ,m⋆}`, with equality only at `μ = P⋆`: no law on derivations, context-free or not, meets
the conditions closer to the base.

Reading: the base law, `KL_s` and `ℳ` as in `countDivergence_eq_discreteRelEntropy_and_convexOn`;
`m⋆` is the minimiser of `countConditions_closest_theory`, entered as a hypothesis (a member of `ℳ`
minimising the divergence over `ℳ`). A law on `Der(s)` is a probability measure on the complete
derivations from `s`; finite expected size is `HasFiniteMeanSize`; "its expected uses meet the
conditions" is `UsesMeetCountConditions` (finite expected uses, read as reals, meeting every
condition). -/
theorem countConditions_closest_law {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut cutb : Bool) (γb mb : G.ProdFun)
    (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) (k : ℕ) (a : Fin k → G.ProdFun)
    (abar : Fin k → ℝ) (mstar : G.ProdFun) (hmstar : G.IsShareVector mstar)
    (hmeet : G.MeetsCountConditions a abar (G.drawnUses cut γ mstar s))
    (hmin : ∀ m : G.ProdFun, G.IsShareVector m →
      G.MeetsCountConditions a abar (G.drawnUses cut γ m s) →
      InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
          (G.shareLaw cutb γb mb s) ≤
        InformationTheory.discreteRelEntropy (G.shareLaw cut γ m s)
          (G.shareLaw cutb γb mb s)) :
    (∀ μ : Measure (G.Derivation s), IsProbabilityMeasure μ →
      InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) ≠ ⊤ →
      G.HasFiniteMeanSize μ) ∧
    ∀ μ : Measure (G.Derivation s), IsProbabilityMeasure μ →
      G.UsesMeetCountConditions a abar μ →
      InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
          (G.shareLaw cutb γb mb s) ≤
        InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) ∧
      (InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) =
          InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
            (G.shareLaw cutb γb mb s) →
        μ = G.shareLaw cut γ mstar s) := by
  exact ⟨fun μ _ hfin => Skeleton.hasFiniteMeanSize_of_discreteRelEntropy_shareLaw_ne_top G s
      hadm cutb hγb hmb μ hfin, fun μ _ huse =>
      Skeleton.discreteRelEntropy_shareLaw_le_and_eq_of_usesMeetCountConditions G s γ hadm cut
      cutb γb mb hγb hmb k a abar mstar hmstar hmeet hmin μ huse⟩

/-- **E-VI-31 (d), refusal** (VI.31(d); cut arm by clause (C)). `ℳ` is empty
exactly when a refusal certificate exists: `ζ ∈ [0, ∞)^k` and `π` real on rules whose reduced cost
is nonnegative at every production, with value `Σ_i ζ_i a_{i,0} + π(s)` negative, or nonpositive
with a strictly positive reduced cost somewhere.

Reading: `ℳ` as in `countDivergence_eq_discreteRelEntropy_and_convexOn` at `(cut, γ)`; the
certificate is the library `IsRefusalCertificate` (references `c_p(S)` of `G`). "`k + |V|` numbers,
checked by evaluating `r` at every production and one sum" describes the certificate's form, not a
clause. That an empty `ℳ` does not exclude a closed share vector meeting the conditions is
`witness_countRefusalSkeleton_not_usesMeetCountConditions`,
`witness_countConditionsTrap_isRefusalCertificate`; the face version is
`not_usesMeetCountConditions_iff_peel_refusal`, `countConditions_closest_of_peelMask`. -/
theorem countConditions_refusal_theory {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s :
    V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (k : ℕ)
    (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) :
    (¬ ∃ m : G.ProdFun, G.IsShareVector m ∧
        G.MeetsCountConditions a abar (G.drawnUses cut γ m s)) ↔
      ∃ (ζ : Fin k → ℝ) (π : V → ℝ), G.IsRefusalCertificate a abar s ζ π := by
  exact Skeleton.countConditions_refusal_theory G s γ hadm cut k a abar

/-- **E-VI-31 (e), the exponential form; the Pythagorean inequality** (VI.31(e); cut arm by clause
(C)). At the minimiser `m⋆` there are `ζ ∈ [0, ∞)^k`, `ζ_i = 0` at every
condition `N⋆` meets strictly, and `π` real on rules with
`ln(P⋆(p|R)/P_{γ⁰,m⁰}(p|R)) = −Σ_i ζ_i a_i(p) + Σ_S c_p(S) π(S) − π(R)` at every production;
equivalently `P⋆(τ) = P_{γ⁰,m⁰}(τ)·e^{−Σ_i ζ_i X^{a_i}(τ)}/e^{π(s)}` on `Der(s)`, with
`e^{π(R)} = Σ_{τ∈Der(R)} P_{γ⁰,m⁰}(τ)·e^{−Σ_i ζ_i X^{a_i}(τ)}` finite at every rule, and `P⋆` the
named law of the weights `P_{γ⁰,m⁰}(p|R)·e^{−Σ_i ζ_i a_i(p)}`. For every law `μ`
on `Der(s)` with finite expected uses meeting the conditions,
`KL_s(μ ‖ P_{γ⁰,m⁰}) = KL_s(μ ‖ P⋆) + KL_s(P⋆ ‖ P_{γ⁰,m⁰}) + Σ_i ζ_i·(a_{i,0} − Σ_p a_i(p)
t^μ_s(p))` in `[0, ∞]`,
the slack term nonnegative, and the two-term identity holds when every condition with `ζ_i > 0`
is met with equality.

Reading: the base law, `KL_s` and `ℳ` as in `countDivergence_eq_discreteRelEntropy_and_convexOn`;
`m⋆` as in `countConditions_closest_law` (a hypothesis); `P⋆ = drawnChart cut γ m⋆` (rows) with law
`shareLaw cut γ m⋆ s`; `P(τ)` is `Derivation.prob` of the rows, `X^a(τ)` is `Derivation.pathStat a`;
"finite at every rule" is a `HasSum` to the real `e^{π(R)}`; the named-law reading is `namedRows`
(I.D16); `N⋆ = t^{m⋆}_s`, `t^μ_s = expectedCountsUnder μ`. What is installed is `m⋆`; no row is
edited. The multiplier `ζ` need not be unique (`countConditions_multiplier_not_unique`). -/
theorem countConditions_exponential_theory {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut cutb : Bool) (γb mb : G.ProdFun)
    (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) (k : ℕ) (a : Fin k → G.ProdFun)
    (abar : Fin k → ℝ) (mstar : G.ProdFun) (hmstar : G.IsShareVector mstar)
    (hmeet : G.MeetsCountConditions a abar (G.drawnUses cut γ mstar s))
    (hmin : ∀ m : G.ProdFun, G.IsShareVector m →
      G.MeetsCountConditions a abar (G.drawnUses cut γ m s) →
      InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
          (G.shareLaw cutb γb mb s) ≤
        InformationTheory.discreteRelEntropy (G.shareLaw cut γ m s)
          (G.shareLaw cutb γb mb s)) :
    ∃ (ζ : Fin k → ℝ) (π : V → ℝ),
      (∀ i, 0 ≤ ζ i) ∧
      (∀ i, ∑ R, ∑ p : G.Production R, a i R p * G.drawnUses cut γ mstar s R p < abar i → ζ i = 0) ∧
      (∀ R (p : G.Production R),
        Real.log (G.drawnChart cut γ mstar R p / G.drawnChart cutb γb mb R p) =
          -∑ i, ζ i * a i R p + ∑ S, (G.mult R p S : ℝ) * π S - π R) ∧
      (∀ τ : G.Derivation s, τ.prob (G.drawnChart cut γ mstar) =
        τ.prob (G.drawnChart cutb γb mb) * Real.exp (-∑ i, ζ i * τ.pathStat (a i)) /
          Real.exp (π s)) ∧
      (∀ R, HasSum (fun τ : G.Derivation R =>
          τ.prob (G.drawnChart cutb γb mb) * Real.exp (-∑ i, ζ i * τ.pathStat (a i)))
        (Real.exp (π R))) ∧
      G.drawnChart cut γ mstar =
        G.namedRows (fun R p => G.drawnChart cutb γb mb R p * Real.exp (-∑ i, ζ i * a i R p)) ∧
      ∀ μ : Measure (G.Derivation s), IsProbabilityMeasure μ →
        G.UsesMeetCountConditions a abar μ →
        0 ≤ ∑ i, ζ i * (abar i - ∑ R, ∑ p : G.Production R, a i R p * G.expectedCountsUnder μ R p) ∧
        InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) =
          InformationTheory.discreteRelEntropy μ (G.shareLaw cut γ mstar s) +
            InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
              (G.shareLaw cutb γb mb s) +
            ENNReal.ofReal (∑ i, ζ i *
              (abar i - ∑ R, ∑ p : G.Production R, a i R p * G.expectedCountsUnder μ R p)) ∧
        ((∀ i, 0 < ζ i →
            ∑ R, ∑ p : G.Production R, a i R p * G.expectedCountsUnder μ R p = abar i) →
          InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) =
            InformationTheory.discreteRelEntropy μ (G.shareLaw cut γ mstar s) +
              InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
                (G.shareLaw cutb γb mb s)) := by
  exact Skeleton.countConditions_exponential_theory G s γ hadm cut cutb γb mb hγb hmb k a abar mstar
    hmstar hmeet hmin

/-- **E-VI-31 (e), the multiplier need not be unique** (VI.31(e); cut arm by clause (C)). Listing a
condition twice leaves the conditions met, hence `ℳ` and `m⋆`, unchanged;
and whenever the doubled condition's multiplier is positive it splits between the two copies in
more than one way: from a multiplier `(ζ, π)` of `countConditions_exponential_theory`'s form for a
list in which a condition appears twice, with positive total `ζ_{i₁} + ζ_{i₂}` on the two copies,
another `ζ′ ≠ ζ` of that form exists, with the same `π`.

Reading: "listing the condition `j` of `(a, ā)` twice" is the list `vecCons (a j) a` with bounds
`vecCons (ā j) ā` (the copy in front, so the copies are `0` and `j.succ`); "`ℳ` and `m⋆` unchanged"
is that a vector meets the doubled list exactly when it meets the original one (`ℳ` and the
minimisation defining `m⋆` read the conditions only through `MeetsCountConditions`). The splitting
clause is stated for every list with two distinct indices `i₁ ≠ i₂` carrying the same condition,
which includes the doubled lists. "Of `countConditions_exponential_theory`'s form" is the whole
conclusion of `countConditions_exponential_theory` at `(ζ, π)` (sign, slackness, the row identity,
the path form, the finite totals, the named-law reading, the Pythagorean clauses).

Widened: the hypotheses of `countConditions_exponential_theory` (admissible grammar, positive base
charge, share vectors, `m⋆` meeting the conditions and minimising) are dropped, as the splitting
reads only the given `(ζ, π)`; with them, `countConditions_exponential_theory` supplies the `(ζ, π)`
this clause splits. The positivity hypothesis is needed: a doubled condition met strictly by `N⋆`
keeps multiplier `0` on both copies. -/
theorem countConditions_multiplier_not_unique {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (s : V) (γ : G.ProdFun) (cut cutb : Bool) (γb mb mstar : G.ProdFun) :
    (∀ (k : ℕ) (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) (j : Fin k) (N : G.ProdFun),
      G.MeetsCountConditions (Matrix.vecCons (a j) a) (Matrix.vecCons (abar j) abar) N ↔
        G.MeetsCountConditions a abar N) ∧
    ∀ (k : ℕ) (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) (i₁ i₂ : Fin k), i₁ ≠ i₂ →
      a i₁ = a i₂ → abar i₁ = abar i₂ → ∀ (ζ : Fin k → ℝ) (π : V → ℝ), 0 < ζ i₁ + ζ i₂ →
      ((∀ i, 0 ≤ ζ i) ∧
        (∀ i, ∑ R, ∑ p : G.Production R, a i R p * G.drawnUses cut γ mstar s R p < abar i → ζ i = 0)
            ∧
        (∀ R (p : G.Production R),
          Real.log (G.drawnChart cut γ mstar R p / G.drawnChart cutb γb mb R p) =
            -∑ i, ζ i * a i R p + ∑ S, (G.mult R p S : ℝ) * π S - π R) ∧
        (∀ τ : G.Derivation s, τ.prob (G.drawnChart cut γ mstar) =
          τ.prob (G.drawnChart cutb γb mb) * Real.exp (-∑ i, ζ i * τ.pathStat (a i)) /
            Real.exp (π s)) ∧
        (∀ R, HasSum (fun τ : G.Derivation R =>
            τ.prob (G.drawnChart cutb γb mb) * Real.exp (-∑ i, ζ i * τ.pathStat (a i)))
          (Real.exp (π R))) ∧
        G.drawnChart cut γ mstar = G.namedRows
          (fun R p => G.drawnChart cutb γb mb R p * Real.exp (-∑ i, ζ i * a i R p)) ∧
        ∀ μ : Measure (G.Derivation s), IsProbabilityMeasure μ →
          G.UsesMeetCountConditions a abar μ →
          0 ≤ ∑ i, ζ i * (abar i - ∑ R, ∑ p : G.Production R, a i R p * G.expectedCountsUnder μ R p)
              ∧
          InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) =
            InformationTheory.discreteRelEntropy μ (G.shareLaw cut γ mstar s) +
              InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
                (G.shareLaw cutb γb mb s) +
              ENNReal.ofReal (∑ i, ζ i *
                (abar i - ∑ R, ∑ p : G.Production R, a i R p * G.expectedCountsUnder μ R p)) ∧
          ((∀ i, 0 < ζ i →
              ∑ R, ∑ p : G.Production R, a i R p * G.expectedCountsUnder μ R p = abar i) →
            InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) =
              InformationTheory.discreteRelEntropy μ (G.shareLaw cut γ mstar s) +
                InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
                  (G.shareLaw cutb γb mb s))) →
      ∃ ζ' : Fin k → ℝ, ζ' ≠ ζ ∧
        (∀ i, 0 ≤ ζ' i) ∧
        (∀ i, ∑ R, ∑ p : G.Production R, a i R p * G.drawnUses cut γ mstar s R p < abar i → ζ' i
            = 0) ∧
        (∀ R (p : G.Production R),
          Real.log (G.drawnChart cut γ mstar R p / G.drawnChart cutb γb mb R p) =
            -∑ i, ζ' i * a i R p + ∑ S, (G.mult R p S : ℝ) * π S - π R) ∧
        (∀ τ : G.Derivation s, τ.prob (G.drawnChart cut γ mstar) =
          τ.prob (G.drawnChart cutb γb mb) * Real.exp (-∑ i, ζ' i * τ.pathStat (a i)) /
            Real.exp (π s)) ∧
        (∀ R, HasSum (fun τ : G.Derivation R =>
            τ.prob (G.drawnChart cutb γb mb) * Real.exp (-∑ i, ζ' i * τ.pathStat (a i)))
          (Real.exp (π R))) ∧
        G.drawnChart cut γ mstar = G.namedRows
          (fun R p => G.drawnChart cutb γb mb R p * Real.exp (-∑ i, ζ' i * a i R p)) ∧
        ∀ μ : Measure (G.Derivation s), IsProbabilityMeasure μ →
          G.UsesMeetCountConditions a abar μ →
          0 ≤ ∑ i, ζ' i * (abar i - ∑ R, ∑ p : G.Production R, a i R p * G.expectedCountsUnder μ R
              p) ∧
          InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) =
            InformationTheory.discreteRelEntropy μ (G.shareLaw cut γ mstar s) +
              InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
                (G.shareLaw cutb γb mb s) +
              ENNReal.ofReal (∑ i, ζ' i *
                (abar i - ∑ R, ∑ p : G.Production R, a i R p * G.expectedCountsUnder μ R p)) ∧
          ((∀ i, 0 < ζ' i →
              ∑ R, ∑ p : G.Production R, a i R p * G.expectedCountsUnder μ R p = abar i) →
            InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) =
              InformationTheory.discreteRelEntropy μ (G.shareLaw cut γ mstar s) +
                InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
                  (G.shareLaw cutb γb mb s)) := by
  exact Skeleton.countConditions_multiplier_not_unique G s γ cut cutb γb mb mstar

open PricedGrammars.ReplicatingDivergenceWitness in
/-- **E-VI-31 (e), witness: a doubled condition with a positive multiplier** (VI.31(e)). On
`s → a | a′` at the unit charge, with the equal-share pricing as the base law and the condition
"expected uses of `a` at most `1/4`" listed twice: the hypotheses of
`countConditions_exponential_theory` hold (admissible grammar, positive base charge, share vectors,
a minimiser `m⋆` of the divergence over `ℳ` meeting the conditions); `P⋆` has row `(1/4, 3/4)`, so
`P⋆ ≠ P_{γ⁰,m⁰}`; and every multiplier of the row identity of `countConditions_exponential_theory`
puts total `ln 3 > 0` on the two copies. With `countConditions_exponential_theory` (a multiplier
exists) and `countConditions_multiplier_not_unique` (a positive doubled multiplier splits), the
multiplier at this witness is not unique.

Reading: `ReplicatingDivergenceWitness.divGraph` (one rule, productions `0` (`a`) and `1` (`a′`) of
`Fin 2`, no references); full skeleton for both the pricing and the base (`cut = cutb = false`),
`γ = γ⁰ = unitCharge`, `m⁰ = equalShares`; the condition `a_1 = 1_{p = a}`, `a_{1,0} = 1/4`, listed
twice, is the list `![a_1, a_1]` with bounds `![1/4, 1/4]` (the doubled list `vecCons (a_1) ![a_1]`
of `countConditions_multiplier_not_unique` with `j = 0`). The rows are stated as functions on
productions. -/
theorem witness_divGraph_doubled_condition_multiplier :
    divGraph.IsAdmissibleGrammar () divGraph.unitCharge ∧
    divGraph.IsPositiveCharge divGraph.unitCharge ∧ divGraph.IsShareVector divGraph.equalShares ∧
    ∃ mstar : divGraph.ProdFun, divGraph.IsShareVector mstar ∧
      divGraph.MeetsCountConditions
        ![fun _ p => if p = 0 then 1 else 0, fun _ p => if p = 0 then 1 else 0] ![1 / 4, 1 / 4]
        (divGraph.drawnUses false divGraph.unitCharge mstar ()) ∧
      (∀ m : divGraph.ProdFun, divGraph.IsShareVector m →
        divGraph.MeetsCountConditions
          ![fun _ p => if p = 0 then 1 else 0, fun _ p => if p = 0 then 1 else 0] ![1 / 4, 1 / 4]
          (divGraph.drawnUses false divGraph.unitCharge m ()) →
        InformationTheory.discreteRelEntropy
            (divGraph.shareLaw false divGraph.unitCharge mstar ())
            (divGraph.shareLaw false divGraph.unitCharge divGraph.equalShares ()) ≤
          InformationTheory.discreteRelEntropy (divGraph.shareLaw false divGraph.unitCharge m
              ())
            (divGraph.shareLaw false divGraph.unitCharge divGraph.equalShares ())) ∧
      divGraph.drawnChart false divGraph.unitCharge mstar =
        (fun _ p => if p = 0 then 1 / 4 else 3 / 4) ∧
      divGraph.drawnChart false divGraph.unitCharge mstar ≠
        divGraph.drawnChart false divGraph.unitCharge divGraph.equalShares ∧
      ∀ (ζ : Fin 2 → ℝ) (π : Unit → ℝ),
        (∀ R (p : divGraph.Production R),
          Real.log (divGraph.drawnChart false divGraph.unitCharge mstar R p /
              divGraph.drawnChart false divGraph.unitCharge divGraph.equalShares R p) =
            -∑ i, ζ i * (![fun _ p => if p = 0 then 1 else 0,
                fun _ p => if p = 0 then 1 else 0] : Fin 2 → divGraph.ProdFun) i R p +
              ∑ S, (divGraph.mult R p S : ℝ) * π S - π R) →
        ζ 0 + ζ 1 = Real.log 3 := by
  exact CountConditionsMultiplierWitness.doubled_condition_witness

/-- **E-VI-31 (f), solved-charge targets** (VI.31(f); cut arm by clause (C)). At
a charge priced on either arm and a target `Γ̄^tgt > 0` as in VI.29, a share vector has
`Γ̄_{γ,m} = Γ̄^tgt` exactly when `t^m_s` meets the `|V|` count equalities
`Σ_{p∈R} (γ_{Γ̄^tgt}(p) − Γ̄^tgt(R))·t^m_s(p) = 0`. So for every list of count conditions met
exactly by the vectors meeting those equalities, `ℳ` is VI.29's attainable set (and E-VI-31 (b)
names its member closest to the base), and a refusal certificate exists exactly when `Γ̄^tgt` fails
VI.29(b)'s interval check.

Reading: stated at both arms (`cut : Bool`); as in
`cutIf_chargedLfp_eq_iff_sum_div_prodChargeFun_eq`, `Γ̄_{γ,m}` is `chargedLfp` of the priced
skeleton `cutIf cut` (`G` itself for `cut = false`, the cut skeleton on the cut arm, standing clause
(C3)), `γ_{Γ̄^tgt} = (cutIf cut).prodChargeFun γ E`, `t^m_s = drawnUses cut γ m s`; the `|V|`
equalities enter as any condition list `(a, ā)` that a vector meets exactly when it meets them (an
equality is two conditions); VI.29's set is `{m share vector : Γ̄_{γ,m} = Γ̄^tgt}` and its check
`PassesIntervalCheck G cut γ E`. -/
theorem countConditions_solvedCharge_targets {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (E : V → ℝ)
    (hE : ∀ R, 0 < E R) :
    (∀ m : G.ProdFun, G.IsShareVector m →
      ((G.cutIf cut).chargedLfp γ m = E ↔
        ∀ R, ∑ p : G.Production R,
            ((G.cutIf cut).prodChargeFun γ E R p - E R) *
              G.drawnUses cut γ m s R p = 0)) ∧
    ∀ (k : ℕ) (a : Fin k → G.ProdFun) (abar : Fin k → ℝ),
      (∀ N : G.ProdFun, G.MeetsCountConditions a abar N ↔
        ∀ R, ∑ p : G.Production R,
          ((G.cutIf cut).prodChargeFun γ E R p - E R) * N R p = 0) →
      {m : G.ProdFun | G.IsShareVector m ∧
          G.MeetsCountConditions a abar (G.drawnUses cut γ m s)} =
        {m : G.ProdFun | G.IsShareVector m ∧ (G.cutIf cut).chargedLfp γ m = E} ∧
      ((∃ (ζ : Fin k → ℝ) (π : V → ℝ), G.IsRefusalCertificate a abar s ζ π) ↔
        ¬ PassesIntervalCheck G cut γ E) := by
  exact ⟨fun _ hm => Skeleton.cutIf_chargedLfp_eq_iff_sum_drawnUses_eq_zero
      hadm cut hm E, fun _ a abar hcond =>
      ⟨Skeleton.cutIf_setOf_meetsCountConditions_eq_of_targets G s γ hadm cut E a abar
      hcond, Skeleton.cutIf_exists_isRefusalCertificate_iff_of_targets G s γ hadm cut
      E hE a abar hcond⟩⟩

/-- **E-VI-31 (e), chart reading** (VI.31(e), with I.35 and I.D21). `P⋆` is the named law of the
weights `P_{γ⁰,m⁰}(p|R)·e^{−Σ_i ζ_i a_i(p)}`; these weights are strictly positive and,
`P⋆ = P_{γ,m⋆}` being subcritical, their size-weighted total is finite from every rule (I.35(c)).
These are the hypotheses of I.35(b) (`namedLaw_door` in Chapter I), by which `m⋆` is the one share
vector that prices to the named law of these weights.

Reading: the base law, `a` and `m⋆` as in `countConditions_exponential_theory`
(`P_{γ⁰,m⁰} = drawnChart cutb γb mb`, `P⋆ = drawnChart cut γ m⋆`); "these weights" are those of any
`ζ` at which `P⋆` is the named law (`namedRows`, I.D21) of `ω_ζ = P_{γ⁰,m⁰}·e^{−Σ_i ζ_i a_i}` with a
finite tree total at every rule, which is what `countConditions_exponential_theory` supplies for its
`ζ` (the `HasSum` to the real `e^{π(R)}`); the statement is made at every such `ζ`, and needs
neither the minimality of `m⋆` nor the conditions' targets nor the slackness of `ζ`. The
size-weighted total is `NamedLaw.sizeTotal`. -/
theorem drawnChart_door {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut cutb : Bool) (γb mb : G.ProdFun)
    (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) (k : ℕ) (a : Fin k → G.ProdFun)
    (mstar : G.ProdFun) (hmstar : G.IsShareVector mstar) :
    ∀ ζ : Fin k → ℝ,
      (∀ R, NamedLaw.treeTotal (G := G)
        (fun R p => G.drawnChart cutb γb mb R p * Real.exp (-∑ i, ζ i * a i R p)) R ≠ ⊤) →
      G.drawnChart cut γ mstar =
        G.namedRows
          (fun R p => G.drawnChart cutb γb mb R p * Real.exp (-∑ i, ζ i * a i R p)) →
      (∀ R (p : G.Production R), 0 < G.drawnChart cutb γb mb R p * Real.exp (-∑ i, ζ i * a i R p)) ∧
      ∀ R, NamedLaw.sizeTotal (G := G)
        (fun R p => G.drawnChart cutb γb mb R p * Real.exp (-∑ i, ζ i * a i R p)) R ≠ ⊤ := by
  exact NamedLaw.drawnChart_door s γ hadm cut cutb γb mb hγb hmb k a mstar hmstar

/-- **E-VI-31 (h)(i), weak duality** (VI.31(h)(i); cut arm by clause (C)). For
`ζ ∈ [0, ∞)^k` with the tilted total `Z_ζ(s) = Σ_{τ∈Der(s)} P_{γ⁰,m⁰}(τ)·e^{−Σ_i ζ_i X^{a_i}(τ)}`
finite,
the dual value is `dual(ζ) = −ln Z_ζ(s) − Σ_i ζ_i a_{i,0}`, and every law `μ` on `Der(s)` with
finite expected uses meeting the conditions has `KL_s(μ ‖ P_{γ⁰,m⁰}) ≥ dual(ζ)`.

Reading: the base law, `KL_s`, `a`, `ā` as in `countDivergence_eq_discreteRelEntropy_and_convexOn`
and `countConditions_exponential_theory`; `P(τ)` is `Derivation.prob` of the rows, `X^a(τ)` is
`Derivation.pathStat a`. "`Z_ζ(s)` finite" is a `HasSum` of the tilted terms to a real `Z` (the
value is then `Z_ζ(s)`, the tree total at `s` of the weights `P_{γ⁰,m⁰}(p|R)·e^{−Σ_i ζ_i a_i(p)}`,
I.D19, I.D21); `dual(ζ)` is the real `−ln Z − Σ_i ζ_i a_{i,0}`. The divergence lives in `[0, ∞]`;
the bound is `ofReal dual(ζ) ≤ KL_s`, which is exactly the real inequality (a negative `dual(ζ)`
bounds nothing, and `ofReal` reads it as `0`). "Finite expected uses meeting the conditions" is
`UsesMeetCountConditions`. -/
theorem countConditions_weakDuality {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cutb : Bool) (γb mb : G.ProdFun)
    (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) (k : ℕ) (a : Fin k → G.ProdFun)
    (abar : Fin k → ℝ) (ζ : Fin k → ℝ) (hζ : ∀ i, 0 ≤ ζ i) (Z : ℝ)
    (hZ : HasSum (fun τ : G.Derivation s =>
      τ.prob (G.drawnChart cutb γb mb) * Real.exp (-∑ i, ζ i * τ.pathStat (a i))) Z) :
    ∀ μ : Measure (G.Derivation s), IsProbabilityMeasure μ →
      G.UsesMeetCountConditions a abar μ →
      ENNReal.ofReal (-Real.log Z - ∑ i, ζ i * abar i) ≤
        InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) := by
  exact Skeleton.countConditions_weakDuality hadm hγb hmb hζ hZ

/-- **E-VI-31 (h)(i)–(ii), a supersolution stands for the tilted total** (VI.31(h)(i) last sentence
and (ii) last sentence; cut arm by clause (C)). A real supersolution `b` of the
tree system of the weights `ω_ζ(p) = P_{γ⁰,m⁰}(p|R)·e^{−Σ_i ζ_i a_i(p)}` (I.33(d)) makes `Z_ζ(s)`
finite with `b(s) ≥ Z_ζ(s) > 0`, so `−ln b(s) − Σ_i ζ_i a_{i,0} ≤ dual(ζ)`; and for every share
vector `m̂` the gap read from `b`, `g_b = 𝒦(t^{m̂}_s) + ln b(s) + Σ_i ζ_i a_{i,0}`, is at least
`g = 𝒦(t^{m̂}_s) − dual(ζ)`.

Reading: the base law, `a`, `ā`, `Z_ζ`, `dual(ζ)` as in `countConditions_weakDuality`; `t^{m̂}_s`,
`𝒦` as in `countDivergence_eq_discreteRelEntropy_and_convexOn`. A real supersolution is `b : V → ℝ`,
`b ≥ 0`, with the real tree operator `DerivationLaw.weightedTreeOp G ω_ζ b ≤ b` at every rule (the
real reading of I.D19). "Finite" is the existence of the `HasSum`; the bounds are stated at its
value (every `Z` it sums to). "May stand for `Z_ζ` (resp. `g`)" is read as these two inequalities:
every bound of `countConditions_weakDuality`, `countConditions_dualityGap` and
`countConditions_dualityGap_closest` is monotone in `dual(ζ)` (resp. `g`), so it holds with `b(s)`
in place of `Z_ζ(s)`; the substituted bounds are not restated. The statement quantifies over every
real `ζ` and every production function `m̂` (neither `ζ ≥ 0` nor a share vector is asked for). -/
theorem countConditions_supersolution {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s :
    V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cutb : Bool) (γb mb : G.ProdFun)
    (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) (k : ℕ) (a : Fin k → G.ProdFun)
    (abar : Fin k → ℝ) (ζ : Fin k → ℝ) (b : V → ℝ) (hb : ∀ S, 0 ≤ b S)
    (hsuper : ∀ R, DerivationLaw.weightedTreeOp G
      (fun R p => G.drawnChart cutb γb mb R p * Real.exp (-∑ i, ζ i * a i R p)) b R ≤ b R) :
    (∃ Z : ℝ, HasSum (fun τ : G.Derivation s =>
      τ.prob (G.drawnChart cutb γb mb) * Real.exp (-∑ i, ζ i * τ.pathStat (a i))) Z) ∧
    ∀ Z : ℝ, HasSum (fun τ : G.Derivation s =>
        τ.prob (G.drawnChart cutb γb mb) * Real.exp (-∑ i, ζ i * τ.pathStat (a i))) Z →
      0 < Z ∧ Z ≤ b s ∧
      -Real.log (b s) - ∑ i, ζ i * abar i ≤ -Real.log Z - ∑ i, ζ i * abar i ∧
      ∀ (cut : Bool) (mhat : G.ProdFun),
        G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut γ mhat s) -
            (-Real.log Z - ∑ i, ζ i * abar i) ≤
          G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut γ mhat s) +
            Real.log (b s) + ∑ i, ζ i * abar i := by
  exact Skeleton.countConditions_supersolution hadm hγb hmb hb hsuper

/-- **E-VI-31 (h)(ii), the duality gap** (VI.31(h)(ii) first sentence; cut arm by clause (C)). For
every share vector `m̂`, `KL_s(P_{γ,m̂} ‖ P_{γ⁰,m⁰}) = 𝒦(t^{m̂}_s)`, and
`𝒦(t^{m̂}_s) ≤ KL_s(μ ‖ P_{γ⁰,m⁰}) + g` for every law `μ` on `Der(s)` with finite expected uses
meeting the conditions, `g = 𝒦(t^{m̂}_s) − dual(ζ)`.

Reading: the base law, `KL_s`, `t^{m̂}_s`, `𝒦` as in
`countDivergence_eq_discreteRelEntropy_and_convexOn`; `ζ ≥ 0`, `Z_ζ` and `dual(ζ)` as in
`countConditions_weakDuality`. `g` is the real number `𝒦(t^{m̂}_s) − dual(ζ)`, possibly negative
(when `t^{m̂}_s` does not meet the conditions). The inequality is read in the reals at every `μ`
with `KL_s(μ ‖ P_{γ⁰,m⁰}) < ∞` (`𝒦(t^{m̂}_s) ≤ KL_s(μ ‖ P_{γ⁰,m⁰}).toReal + g`); at
`KL_s(μ ‖ P_{γ⁰,m⁰}) = ∞` it is vacuous (`∞ + g = ∞`) and is not stated. A negative `g` thus gives
`KL_s(μ ‖ P_{γ⁰,m⁰}) ≥ 𝒦(t^{m̂}_s) + |g|`, not a truncation at `0`. The answer is checked at given
multipliers; no algorithm is claimed. -/
theorem countConditions_dualityGap {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut cutb : Bool) (γb mb : G.ProdFun)
    (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) (k : ℕ) (a : Fin k → G.ProdFun)
    (abar : Fin k → ℝ) (mhat : G.ProdFun) (hmhat : G.IsShareVector mhat)
    (ζ : Fin k → ℝ) (hζ : ∀ i, 0 ≤ ζ i) (Z : ℝ)
    (hZ : HasSum (fun τ : G.Derivation s =>
      τ.prob (G.drawnChart cutb γb mb) * Real.exp (-∑ i, ζ i * τ.pathStat (a i))) Z) :
    InformationTheory.discreteRelEntropy (G.shareLaw cut γ mhat s) (G.shareLaw cutb γb mb s) =
        ENNReal.ofReal (G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut γ mhat s)) ∧
    ∀ μ : Measure (G.Derivation s), IsProbabilityMeasure μ →
      G.UsesMeetCountConditions a abar μ →
      InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) ≠ ⊤ →
      G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut γ mhat s) ≤
        (InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s)).toReal +
          (G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut γ mhat s) -
            (-Real.log Z - ∑ i, ζ i * abar i)) := by
  exact Skeleton.countConditions_dualityGap hadm hγb hmb hmhat hζ hZ

/-- **E-VI-31 (h)(ii), the answer is within the gap of the closest law** (VI.31(h)(ii) second
sentence; cut arm by clause (C)). If `t^{m̂}_s` meets the conditions, then
`KL_s(P_{γ,m̂} ‖ P⋆) ≤ g`, `g = 𝒦(t^{m̂}_s) − dual(ζ)` (in particular `g ≥ 0`).

Reading: the base law, `KL_s`, `t^{m̂}_s`, `𝒦` as in
`countDivergence_eq_discreteRelEntropy_and_convexOn`; `m⋆` and `P⋆ = shareLaw cut γ m⋆ s`
as in `countConditions_closest_law` (the minimiser entered as a hypothesis); `ζ ≥ 0`, `Z_ζ`,
`dual(ζ)` as in `countConditions_weakDuality`. `g ≥ 0` here (`P_{γ,m̂}` is itself a law meeting the
conditions, so weak duality gives `dual(ζ) ≤ 𝒦(t^{m̂}_s)`); it is stated, so that `KL ≤ ofReal g` is
exactly the real inequality. -/
theorem countConditions_dualityGap_closest {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut cutb : Bool) (γb mb : G.ProdFun)
    (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) (k : ℕ) (a : Fin k → G.ProdFun)
    (abar : Fin k → ℝ) (mstar : G.ProdFun) (hmstar : G.IsShareVector mstar)
    (hmeet : G.MeetsCountConditions a abar (G.drawnUses cut γ mstar s))
    (hmin : ∀ m : G.ProdFun, G.IsShareVector m →
      G.MeetsCountConditions a abar (G.drawnUses cut γ m s) →
      InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
          (G.shareLaw cutb γb mb s) ≤
        InformationTheory.discreteRelEntropy (G.shareLaw cut γ m s)
          (G.shareLaw cutb γb mb s))
    (mhat : G.ProdFun) (hmhat : G.IsShareVector mhat)
    (hmeethat : G.MeetsCountConditions a abar (G.drawnUses cut γ mhat s))
    (ζ : Fin k → ℝ) (hζ : ∀ i, 0 ≤ ζ i) (Z : ℝ)
    (hZ : HasSum (fun τ : G.Derivation s =>
      τ.prob (G.drawnChart cutb γb mb) * Real.exp (-∑ i, ζ i * τ.pathStat (a i))) Z) :
    0 ≤ G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut γ mhat s) -
        (-Real.log Z - ∑ i, ζ i * abar i) ∧
      InformationTheory.discreteRelEntropy (G.shareLaw cut γ mhat s)
          (G.shareLaw cut γ mstar s) ≤
        ENNReal.ofReal (G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut γ mhat s) -
          (-Real.log Z - ∑ i, ζ i * abar i)) := by
  exact Skeleton.countConditions_dualityGap_closest hadm hγb hmb hmstar hmeet hmin hmhat hmeethat hζ
      hZ

/-- **E-VI-31 (h)(iii), the gap at a tilted answer** (VI.31(h)(iii); cut arm by clause (C)). If
`P_{γ,m̂}` is the named law of the weights `P_{γ⁰,m⁰}(p|R)·e^{−Σ_i ζ_i a_i(p)}`,
then `g = Σ_i ζ_i·(a_{i,0} − Σ_p a_i(p) t^{m̂}_s(p))`.

Reading: the base law, `t^{m̂}_s`, `𝒦` as in `countDivergence_eq_discreteRelEntropy_and_convexOn`;
`Z_ζ`, `dual(ζ)` and `g` as in `countConditions_dualityGap`. "Is the named law" is read as in
`drawnChart_door`: the tree total of the weights is finite at every rule
(`NamedLaw.treeTotal … ≠ ⊤`, I.D21) and the drawn rows at `m̂` are its named-law reading
(`namedRows`). The identity is stated at every real `ζ` (`ζ ≥ 0` is not needed) and needs no
condition on `t^{m̂}_s`. -/
theorem countConditions_tiltedGap {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut cutb : Bool) (γb mb : G.ProdFun)
    (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) (k : ℕ) (a : Fin k → G.ProdFun)
    (abar : Fin k → ℝ) (mhat : G.ProdFun) (hmhat : G.IsShareVector mhat) (ζ : Fin k → ℝ)
    (hfin : ∀ R, NamedLaw.treeTotal (G := G)
      (fun R p => G.drawnChart cutb γb mb R p * Real.exp (-∑ i, ζ i * a i R p)) R ≠ ⊤)
    (htilt : G.drawnChart cut γ mhat =
      G.namedRows (fun R p => G.drawnChart cutb γb mb R p * Real.exp (-∑ i, ζ i * a i R p)))
    (Z : ℝ) (hZ : HasSum (fun τ : G.Derivation s =>
      τ.prob (G.drawnChart cutb γb mb) * Real.exp (-∑ i, ζ i * τ.pathStat (a i))) Z) :
    G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut γ mhat s) -
        (-Real.log Z - ∑ i, ζ i * abar i) =
      ∑ i, ζ i * (abar i - ∑ R, ∑ p : G.Production R, a i R p * G.drawnUses cut γ mhat s R p) := by
  exact Skeleton.countConditions_tiltedGap hadm hγb hmb hmhat hfin htilt hZ

/-- **E-VI-31 (h)(iv), strong duality at every multiplier of the exponential form** (VI.31(h)(iv);
cut arm by clause (C)). At every `(ζ, π)` meeting (e)'s clauses at `m⋆`,
`Z_ζ(s) = e^{π(s)}` and `dual(ζ) = KL_s(P⋆ ‖ P_{γ⁰,m⁰})`.

Reading: the base law, `KL_s`, `𝒦` as in `countDivergence_eq_discreteRelEntropy_and_convexOn`;
`Z_ζ`, `dual(ζ)` as in `countConditions_weakDuality`; `P⋆ = drawnChart cut γ m⋆` with law
`shareLaw cut γ m⋆ s`. "(e)'s clauses" are the multiplier clauses of
`countConditions_exponential_theory`: `ζ_i = 0` at every condition `t^{m⋆}_s` meets strictly, and
the log form `ln(P⋆(p|R)/P_{γ⁰,m⁰}(p|R)) = −Σ_i ζ_i a_i(p) + Σ_S c_p(S) π(S) − π(R)` at every
production (the derivation form and the finite tree totals of (e) are consequences, not hypotheses).
`Z_ζ(s) = e^{π(s)}` is the `HasSum` of the tilted terms to `exp (π s)`;
`dual(ζ) = KL_s(P⋆ ‖ P_{γ⁰,m⁰})` is stated in the reals through the count function
(`𝒦(t^{m⋆}_s) = −π(s) − Σ_i ζ_i a_{i,0}`) and in `[0, ∞]`. `m⋆` is any share vector whose expected
uses meet the conditions and at which such `(ζ, π)` exist: the statement reads neither the
minimality of `m⋆` nor `ζ ≥ 0`, which the identities do not use. With `ζ ≥ 0` such an `m⋆` is the
minimiser, by `countConditions_weakDuality`.
Every multiplier pair of the exponential form closes the gap, not just one. -/
theorem countConditions_strongDuality {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s :
    V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut cutb : Bool) (γb mb : G.ProdFun)
    (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) (k : ℕ) (a : Fin k → G.ProdFun)
    (abar : Fin k → ℝ) (mstar : G.ProdFun) (hmstar : G.IsShareVector mstar)
    (hmeet : G.MeetsCountConditions a abar (G.drawnUses cut γ mstar s)) :
    ∀ (ζ : Fin k → ℝ) (π : V → ℝ),
      (∀ i, ∑ R, ∑ p : G.Production R, a i R p * G.drawnUses cut γ mstar s R p < abar i → ζ i = 0) →
      (∀ R (p : G.Production R),
        Real.log (G.drawnChart cut γ mstar R p / G.drawnChart cutb γb mb R p) =
          -∑ i, ζ i * a i R p + ∑ S, (G.mult R p S : ℝ) * π S - π R) →
      HasSum (fun τ : G.Derivation s =>
          τ.prob (G.drawnChart cutb γb mb) * Real.exp (-∑ i, ζ i * τ.pathStat (a i)))
        (Real.exp (π s)) ∧
      G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut γ mstar s) =
        -Real.log (Real.exp (π s)) - ∑ i, ζ i * abar i ∧
      InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s)
          (G.shareLaw cutb γb mb s) =
        ENNReal.ofReal (-Real.log (Real.exp (π s)) - ∑ i, ζ i * abar i) := by
  exact Skeleton.countConditions_strongDuality hadm hγb hmb hmstar hmeet

/-- **E-VI-31 (j), the face version: the peel is a complete refusal** (VI.31(j)).
Peel round by round: a round at the kept productions `A` is a certificate as in (d) whose reduced
cost is nonnegative at the kept productions of the rules the masked skeleton still reaches from
`s`, with value at most zero; it certifies every production of positive reduced cost as a forced
zero (no law meeting the conditions uses it), and the next kept set drops them. Within at most one
round per production either (1) a round of negative value ends the chain, or (2) a strictly
positive flow on the peeled skeleton meets the conditions; the chain of (1) exists exactly when
no law on `Der(s)` has expected uses meeting the conditions.

Reading: rounds are `IsPeelRound` and the kept productions `peelMask` (plain families of
productions, which may keep none at a rule; not kept sets); a chain is a sequence `c` of
certificates `(ζ, π)` with rounds `0, …, n` valid at the families they produce. "No law uses it"
is: every probability law on `Der(s)` whose expected uses meet the conditions
(`UsesMeetCountConditions`) has expected uses zero outside the next family. "A strictly positive
flow on the peeled skeleton" is a vector on the productions of `G`, positive exactly at the kept
productions of the rules `s` reaches along the kept productions (`CountFlow.UsedReaches`), zero
elsewhere, conserving flow with root mass `𝟙_s` on `G` and meeting the conditions. "One round per
production" is the bound `n ≤ Σ_R n_R`. Masking and pruning orphans is read through reach along
the kept productions; no masked skeleton is formed. The conditions and the peel do not mention
the charge or the arm. -/
theorem not_usesMeetCountConditions_iff_peel_refusal {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (k : ℕ) (a : Fin k → G.ProdFun)
    (abar : Fin k → ℝ) :
    (∀ (c : ℕ → (Fin k → ℝ) × (V → ℝ)) (j : ℕ),
      (∀ i ≤ j, G.IsPeelRound a abar s (G.peelMask a c i) (c i).1 (c i).2) →
      ∀ μ : Measure (G.Derivation s), IsProbabilityMeasure μ →
        G.UsesMeetCountConditions a abar μ →
        ∀ R (p : G.Production R), p ∉ G.peelMask a c (j + 1) R → G.expectedCountsUnder μ R p = 0) ∧
    (∃ (n : ℕ) (c : ℕ → (Fin k → ℝ) × (V → ℝ)), n ≤ Fintype.card (Σ R, G.Production R) ∧
      (∀ j < n, G.IsPeelRound a abar s (G.peelMask a c j) (c j).1 (c j).2) ∧
      ((G.IsPeelRound a abar s (G.peelMask a c n) (c n).1 (c n).2 ∧
          refusalValue abar (c n).1 (c n).2 s < 0) ∨
        ∃ N : G.ProdFun,
          (∀ R (p : G.Production R),
            CountFlow.UsedReaches G (fun T q => q ∈ G.peelMask a c n T) s R ∧
              p ∈ G.peelMask a c n R → 0 < N R p) ∧
          (∀ R (p : G.Production R),
            ¬ (CountFlow.UsedReaches G (fun T q => q ∈ G.peelMask a c n T) s R ∧
              p ∈ G.peelMask a c n R) → N R p = 0) ∧
          G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N)) ∧
    ((¬ ∃ μ : Measure (G.Derivation s), IsProbabilityMeasure μ ∧
        G.UsesMeetCountConditions a abar μ) ↔
      ∃ (n : ℕ) (c : ℕ → (Fin k → ℝ) × (V → ℝ)), n ≤ Fintype.card (Σ R, G.Production R) ∧
        (∀ j ≤ n, G.IsPeelRound a abar s (G.peelMask a c j) (c j).1 (c j).2) ∧
        refusalValue abar (c n).1 (c n).2 s < 0) := by
  exact ⟨fun c j hr μ _ hmeet R p hp =>
      Skeleton.expectedCountsUnder_eq_zero_of_not_mem_peelMask G s a abar c j hr μ hmeet
      R p hp, Skeleton.exists_peel_chain a abar s,
      Skeleton.not_exists_usesMeetCountConditions_iff G s hadm a abar⟩

/-- **E-VI-31 (j), the face version: the closest law** (VI.31(j); cut arm by clause (C)). When the
peel ends in case (2) — rounds `0, …, n − 1` are valid and a strictly positive
flow on the peeled skeleton (kept productions `M`) meets the conditions — the start derives within
`M` and the peeled skeleton is admissible, and there is a closed share vector `m^cl` of `G` with
support `M` at the rules the start reaches along `M` (any positive shares at the orphans) that
prices by its mask, whose law meets the conditions and is the unique law on `Der(s)`, context-free
or not, closest to the base among all laws meeting the conditions.

Reading: the base law, `KL_s` as in `countDivergence_eq_discreteRelEntropy_and_convexOn`; rounds,
the kept productions and the flow of case (2) as in `not_usesMeetCountConditions_iff_peel_refusal`;
the statement holds at every chain ending in case (2) (universal form; that some chain ends in case
(2) exactly when some law meets the conditions is `not_usesMeetCountConditions_iff_peel_refusal`).
The peeled skeleton is the restriction along `M` at the start (`restrictToKept`; `M` is a plain
family, not a kept set), formed once the start derives within `M` (`IsMaskProductive`, the
non-refusal); "admissible" is `IsAdmissibleGrammar` of that restriction at its start and the
restricted charge; the law of `m^cl` is its re-priced law `repricedMeasureAt cut G γ m^cl s`
(the mask's pricing, I.24). "Closest, uniquely" is: its divergence from the base is at most that of
every probability law meeting the conditions, with equality only at itself. -/
theorem countConditions_closest_of_peelMask {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut cutb : Bool) (γb mb : G.ProdFun)
    (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) (k : ℕ) (a : Fin k → G.ProdFun)
    (abar : Fin k → ℝ) (c : ℕ → (Fin k → ℝ) × (V → ℝ)) (n : ℕ)
    (hround : ∀ j < n, G.IsPeelRound a abar s (G.peelMask a c j) (c j).1 (c j).2)
    (hflow : ∃ N : G.ProdFun,
      (∀ R (p : G.Production R),
        CountFlow.UsedReaches G (fun T q => q ∈ G.peelMask a c n T) s R ∧
          p ∈ G.peelMask a c n R → 0 < N R p) ∧
      (∀ R (p : G.Production R),
        ¬ (CountFlow.UsedReaches G (fun T q => q ∈ G.peelMask a c n T) s R ∧
          p ∈ G.peelMask a c n R) → N R p = 0) ∧
      G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N) :
    (∃ hs : G.IsMaskProductive (G.peelMask a c n) s,
      (G.restrictToKept (G.peelMask a c n) s hs).IsAdmissibleGrammar
        (G.keptStart (G.peelMask a c n) s hs) (G.keptProdFun (G.peelMask a c n) s hs γ)) ∧
    ∃ mbar : G.ProdFun,
      G.IsClosedShare mbar ∧
      (∀ R, CountFlow.UsedReaches G (fun T q => q ∈ G.peelMask a c n T) s R →
        G.supportMask mbar R = G.peelMask a c n R) ∧
      (∀ R, ¬ CountFlow.UsedReaches G (fun T q => q ∈ G.peelMask a c n T) s R →
        ∀ p : G.Production R, 0 < mbar R p) ∧
      PricesByMask G cut γ mbar ∧
      IsProbabilityMeasure (repricedMeasureAt cut G γ mbar s) ∧
      G.UsesMeetCountConditions a abar (repricedMeasureAt cut G γ mbar s) ∧
      ∀ μ : Measure (G.Derivation s), IsProbabilityMeasure μ →
        G.UsesMeetCountConditions a abar μ →
        InformationTheory.discreteRelEntropy (repricedMeasureAt cut G γ mbar s)
            (G.shareLaw cutb γb mb s) ≤
          InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) ∧
        (InformationTheory.discreteRelEntropy μ (G.shareLaw cutb γb mb s) =
            InformationTheory.discreteRelEntropy (repricedMeasureAt cut G γ mbar s)
              (G.shareLaw cutb γb mb s) →
          μ = repricedMeasureAt cut G γ mbar s) := by
  exact ⟨Skeleton.isAdmissibleGrammar_precondition_peelMask G s γ hadm k a c n
        (hflow.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩),
      match Skeleton.exists_closest_of_peelMask G s γ hadm cut cutb γb mb hγb hmb k a abar c n
        hround hflow with
      | ⟨mbar, hmbar, h1, h2, h3, h4, h5, h6⟩ => ⟨mbar, hmbar, h1, h2, ⟨_, h3⟩, h4, h5, h6⟩⟩

/-! ### VI.32 — the trap -/

/-- **Witness skeleton** `S → ⟨A⟩ | a`, `A → b⟨A⟩ | c` on `Fin 2` (`S = 0`, `A = 1`): at each rule
production `true` references `A` once (`S → ⟨A⟩`, `A → b⟨A⟩`) and production `false` is terminal
(`S → a`, `A → c`). The statements about it are
`witness_countRefusalSkeleton_not_usesMeetCountConditions` and
`witness_countConditionsTrap_isRefusalCertificate`. -/
def countRefusalSkeleton : Skeleton (Fin 2) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p S := if p = true ∧ S = 1 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The conditions of VI.32(a) on `countRefusalSkeleton`: condition `0` reads `N(S→⟨A⟩)`, condition
`1` reads `−N(A→b⟨A⟩)`. -/
def refusalConds : Fin 2 → countRefusalSkeleton.ProdFun :=
  fun i R p => if i = 0 then (if R = 0 ∧ (show Bool from p) = true then 1 else 0)
    else (if R = 1 ∧ (show Bool from p) = true then -1 else 0)

/-- The bounds of VI.32(a): `N(S→⟨A⟩) ≤ 0` and `−N(A→b⟨A⟩) ≤ −1`. -/
def refusalBounds : Fin 2 → ℝ := ![0, -1]

/-- The vector of VI.32(a): `N(S→a) = 1`, `N(A→b⟨A⟩) = 1`, `N(S→⟨A⟩) = N(A→c) = 0`. -/
def refusalVec : countRefusalSkeleton.ProdFun :=
  fun R p => if R = 0 then (if (show Bool from p) = true then 0 else 1)
    else (if (show Bool from p) = true then 1 else 0)

/-- **E-VI-32 (a), refusal witness** (VI.32(a)). On `S → ⟨A⟩ | a`,
`A → b⟨A⟩ | c` (admissible at every positive charge), with the conditions `N(S→⟨A⟩) ≤ 0` and
`N(A→b⟨A⟩) ≥ 1`: the vector `N(S→a) = 1`, `N(A→b⟨A⟩) = 1`, `N(S→⟨A⟩) = N(A→c) = 0` is
nonnegative, conserves flow with root mass `e_S` and meets the conditions, yet no law on `Der(S)`
has expected uses meeting them — in particular no closed share vector at any charge, on either
arm: a law that never uses `S→⟨A⟩` never visits `A`.

Reading: `countRefusalSkeleton`, `refusalConds`, `refusalBounds` (`N ≥ 1` written
`−N ≤ −1`), `refusalVec`; admissible is `IsAdmissibleGrammar` at the start `0`; a law on
`Der(S)` is a probability measure on the complete derivations from `0`, and its expected uses
meet the conditions in the sense of `UsesMeetCountConditions`; the law at a closed share vector is
`repricedMeasureAt` (whatever its mask). Nonnegativity is part of `ConservesFlow`.

Kept, though the proof does not read it: that `γ` is a positive charge and `m` a closed share
vector. The refusal is a refusal of pricings: no closed share vector meets the conditions at any
charge. -/
theorem witness_countRefusalSkeleton_not_usesMeetCountConditions :
    (∀ γ : countRefusalSkeleton.ProdFun, countRefusalSkeleton.IsPositiveCharge γ →
      countRefusalSkeleton.IsAdmissibleGrammar 0 γ) ∧
    countRefusalSkeleton.ConservesFlow refusalVec (Pi.single 0 1) ∧
    countRefusalSkeleton.MeetsCountConditions refusalConds refusalBounds
      refusalVec ∧
    (∀ μ : Measure (countRefusalSkeleton.Derivation 0), IsProbabilityMeasure μ →
      ¬ countRefusalSkeleton.UsesMeetCountConditions refusalConds refusalBounds μ) ∧
    ∀ (cut : Bool) (γ m : countRefusalSkeleton.ProdFun), countRefusalSkeleton.IsPositiveCharge γ →
      countRefusalSkeleton.IsClosedShare m →
      ¬ countRefusalSkeleton.UsesMeetCountConditions refusalConds refusalBounds
        (repricedMeasureAt cut countRefusalSkeleton γ m 0) := by
  exact ⟨fun _ hγ => CountConditionsTrap.refusalSkeleton_isAdmissibleGrammar hγ,
      CountConditionsTrap.refusalVec_conservesFlow, CountConditionsTrap.refusalVec_meets, fun μ hμ
      => @CountConditionsTrap.refusal_not_uses_of_isProbabilityMeasure μ hμ, fun cut γ m _ _ =>
      CountConditionsTrap.refusal_not_usesMeetCountConditions cut γ m⟩

/-- **E-VI-31 (a), witness: affine along a cycle no derivation enters** (VI.31(a)). On
`S → ⟨A⟩ | a`, `A → b⟨A⟩ | c`, for positive base rows `P`: the vector with `N(S→a) = 1`,
`N(A→b⟨A⟩) = k` and zero elsewhere, `k ≥ 0`, conserves flow with root mass one at `S`, and the count
function there is `−ln P(a|S) − k·ln P(b⟨A⟩|A)`, affine in `k`. So `𝒦` is not strictly convex on the
flows with zero entries.

Reading: the skeleton is `countRefusalSkeleton` (VI.32(a)); production `true` is the reference and
`false` the terminal one; the base rows are any strictly positive ones, no pricing being read.

Kept, though the proof does not read it: that `P` is strictly positive. At a zero entry the formula
would rest on the value `0` that Lean gives to `ln 0`. -/
theorem witness_countRefusalSkeleton_countDivergence_affine (P : countRefusalSkeleton.ProdFun)
    (hP : countRefusalSkeleton.IsPositiveLaw P) (k : ℝ) (hk : 0 ≤ k) :
    countRefusalSkeleton.ConservesFlow
      (fun R p => if R = 0 then (if (show Bool from p) = true then 0 else 1)
        else (if (show Bool from p) = true then k else 0)) (Pi.single 0 1) ∧
    countRefusalSkeleton.countDivergence P
      (fun R p => if R = 0 then (if (show Bool from p) = true then 0 else 1)
        else (if (show Bool from p) = true then k else 0)) =
      -Real.log (P 0 false) - k * Real.log (P 1 true) := by
  exact CountConditionsTrap.countDivergence_circulation hP hk

/-- **E-VI-31 (a), witness: no strict convexity on all the flows** (VI.31(a)). On `S → ⟨A⟩ | a`,
`A → b⟨A⟩ | c`, at every strictly positive rows `P`, `𝒦_P` is not strictly convex on the count
vectors that conserve flow with root mass one at `S`: it is affine in the flow around the cycle
`A → b⟨A⟩` (`witness_countRefusalSkeleton_countDivergence_affine`), which `S → a` does not enter.

Reading: the skeleton is `countRefusalSkeleton`.

Kept, though the proof does not read it: that `P` is strictly positive. At a zero entry the count
function would rest on the value `0` that Lean gives to `ln 0`. -/
theorem witness_countRefusalSkeleton_not_strictConvexOn {P : countRefusalSkeleton.ProdFun}
    (hP : countRefusalSkeleton.IsPositiveLaw P) :
    ¬ StrictConvexOn ℝ {N : countRefusalSkeleton.ProdFun |
      countRefusalSkeleton.ConservesFlow N (Pi.single 0 1)}
        (countRefusalSkeleton.countDivergence P) := by
  exact CountConditionsTrap.not_strictConvexOn_countDivergence_of_conservesFlow hP

/-- **Witness skeleton** `S → ⟨A⟩ | ⟨B⟩`, `A → b⟨A⟩ | c`, `B → d⟨B⟩ | e` on `Fin 3` (`S = 0`,
`A = 1`, `B = 2`): at `S` production `false` is `⟨A⟩` and `true` is `⟨B⟩`; at `A` and at `B`
production `true` references the rule itself once and `false` is terminal. The statements about it
are `witness_trapSkeleton_closest_uses_eq_trapNstar` and
`witness_countConditionsTrap_isRefusalCertificate`. -/
def trapSkeleton : Skeleton (Fin 3) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if R = 0 then (if p = true then (if S = 2 then 1 else 0)
      else (if S = 1 then 1 else 0))
    else (if p = true ∧ S = R then 1 else 0)
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The conditions of VI.32(b) on `trapSkeleton`: condition `0` reads `N(S→⟨A⟩)`, condition `1`
reads `−(N(A→b⟨A⟩) + N(B→d⟨B⟩))`. -/
def trapConds : Fin 2 → trapSkeleton.ProdFun :=
  fun i R p => if i = 0 then (if R = 0 ∧ (show Bool from p) = false then 1 else 0)
    else (if R ≠ 0 ∧ (show Bool from p) = true then -1 else 0)

/-- The bounds of VI.32(b): `N(S→⟨A⟩) ≤ 0` and `−(N(A→b⟨A⟩) + N(B→d⟨B⟩)) ≤ −10`. -/
def trapBounds : Fin 2 → ℝ := ![0, -10]

/-- The base rows of VI.32(b): `P_{γ⁰,m⁰}(S→⟨A⟩) = P_{γ⁰,m⁰}(S→⟨B⟩) = 1/2`,
`P_{γ⁰,m⁰}(A→b⟨A⟩) = 9/10`,
`P_{γ⁰,m⁰}(A→c) = 1/10`, `P_{γ⁰,m⁰}(B→d⟨B⟩) = P_{γ⁰,m⁰}(B→e) = 1/2`. -/
noncomputable def trapBase : trapSkeleton.ProdFun :=
  fun R p => if R = 1 then (if (show Bool from p) = true then 9 / 10 else 1 / 10) else 1 / 2

/-- The expected uses `N⋆` of VI.32(b): `N⋆(S→⟨B⟩) = 1`, `N⋆(B→d⟨B⟩) = 10`, `N⋆(B→e) = 1`, zero
elsewhere. -/
def trapNstar : trapSkeleton.ProdFun :=
  fun R p => if R = 0 then (if (show Bool from p) = true then 1 else 0)
    else if R = 2 then (if (show Bool from p) = true then 10 else 1) else 0

/-- The flow-conserving vector `N°` of VI.32(b): `N°(S→⟨B⟩) = 1`, `N°(B→e) = 1`,
`N°(A→b⟨A⟩) = 10`, zero elsewhere. -/
def trapNcirc : trapSkeleton.ProdFun :=
  fun R p => if R = 0 then (if (show Bool from p) = true then 1 else 0)
    else if R = 1 then (if (show Bool from p) = true then 10 else 0)
    else (if (show Bool from p) = true then 0 else 1)

/-- **E-VI-32 (b), wrong-answer witness** (VI.32(b)). On `S → ⟨A⟩ | ⟨B⟩`,
`A → b⟨A⟩ | c`, `B → d⟨B⟩ | e` (admissible at every positive charge), with the base law of output
rows `(1/2, 1/2; 9/10, 1/10; 1/2, 1/2)` (a base law) and the conditions `N(S→⟨A⟩) ≤ 0`,
`N(A→b⟨A⟩) + N(B→d⟨B⟩) ≥ 10`: among the laws on `Der(S)` whose expected uses meet the conditions
the least divergence from the base is attained, and exactly at the expected uses `N⋆`, with
`𝒦(N⋆) = ln 2 + 10 ln(20/11) + ln(2/11)`; the vector `N°` conserves flow with root mass `𝟙_S`,
meets the conditions and has `𝒦(N°) = 2 ln 2 + 10 ln(10/9) < 𝒦(N⋆)` (and `11^11 < 18^10`).
`N⋆` is the expected uses of the law of the closed share vector on the mask that keeps `S→⟨B⟩`,
at the unit charge `m(S→⟨B⟩) = 2`, `m(B→d⟨B⟩) = 240/121`, `m(B→e) = 2/121`, and that law attains
the least divergence.

Reading: `trapSkeleton` and its data `trapConds` (`N ≥ 10` written `−N ≤ −10`), `trapBounds`,
`trapBase`, `trapNstar`, `trapNcirc`. "The base law of these output rows" is every share vector at a
positive charge, on either arm, whose drawn rows are these rows, and such a share vector exists; its
law on `Der(S)` is `shareLaw`. The divergence is `discreteRelEntropy`, `𝒦` is `countDivergence` of
the base rows. "Attained exactly at `N⋆`" is: a law meeting the conditions with expected uses `N⋆`
attains the least divergence, and every law meeting the conditions that attains it has expected uses
`N⋆`. The mask's shares fix `S` and `B`; the orphan `A`'s shares are any pair with that of `A → c`
positive (`A` is not reached, so they do not enter the law; the support is productive); its law is
`repricedMeasure` at the unit charge on the full skeleton. That minimising `𝒦` over the flow
equations alone can put expected uses on a cyclic component no derivation enters is what
`𝒦(N°) < 𝒦(N⋆)` says. -/
theorem witness_trapSkeleton_closest_uses_eq_trapNstar :
    (∀ γ : trapSkeleton.ProdFun, trapSkeleton.IsPositiveCharge γ →
      trapSkeleton.IsAdmissibleGrammar 0 γ) ∧
    (∃ γb mb : trapSkeleton.ProdFun, trapSkeleton.IsPositiveCharge γb ∧
      trapSkeleton.IsShareVector mb ∧
        trapSkeleton.drawnChart false γb mb = trapBase) ∧
    trapSkeleton.countDivergence trapBase trapNstar =
      Real.log 2 + 10 * Real.log (20 / 11) + Real.log (2 / 11) ∧
    trapSkeleton.ConservesFlow trapNcirc (Pi.single 0 1) ∧
    trapSkeleton.MeetsCountConditions trapConds trapBounds
      trapNcirc ∧
    trapSkeleton.countDivergence trapBase trapNcirc =
      2 * Real.log 2 + 10 * Real.log (10 / 9) ∧
    trapSkeleton.countDivergence trapBase trapNcirc <
      trapSkeleton.countDivergence trapBase trapNstar ∧
    (11 : ℕ) ^ 11 < 18 ^ 10 ∧
    ∀ (cutb : Bool) (γb mb : trapSkeleton.ProdFun), trapSkeleton.IsPositiveCharge γb →
      trapSkeleton.IsShareVector mb →
      trapSkeleton.drawnChart cutb γb mb = trapBase →
      (∃ μ : Measure (trapSkeleton.Derivation 0), IsProbabilityMeasure μ ∧
        trapSkeleton.UsesMeetCountConditions trapConds trapBounds μ ∧
        trapSkeleton.expectedCountsUnder μ = trapNstar ∧
        InformationTheory.discreteRelEntropy μ (trapSkeleton.shareLaw cutb γb mb 0) =
          ENNReal.ofReal
            (trapSkeleton.countDivergence trapBase trapNstar) ∧
        ∀ ν : Measure (trapSkeleton.Derivation 0), IsProbabilityMeasure ν →
          trapSkeleton.UsesMeetCountConditions trapConds trapBounds ν →
          InformationTheory.discreteRelEntropy μ (trapSkeleton.shareLaw cutb γb mb 0) ≤
            InformationTheory.discreteRelEntropy ν (trapSkeleton.shareLaw cutb γb mb 0)) ∧
      (∀ μ : Measure (trapSkeleton.Derivation 0), IsProbabilityMeasure μ →
        trapSkeleton.UsesMeetCountConditions trapConds trapBounds μ →
        (∀ ν : Measure (trapSkeleton.Derivation 0), IsProbabilityMeasure ν →
          trapSkeleton.UsesMeetCountConditions trapConds trapBounds ν →
          InformationTheory.discreteRelEntropy μ (trapSkeleton.shareLaw cutb γb mb 0) ≤
            InformationTheory.discreteRelEntropy ν (trapSkeleton.shareLaw cutb γb mb 0)) →
        trapSkeleton.expectedCountsUnder μ = trapNstar) ∧
      ∀ m : trapSkeleton.ProdFun, trapSkeleton.IsClosedShare m →
        m 0 false = 0 → m 0 true = 2 → 0 < m 1 false →
        m 2 true = 240 / 121 → m 2 false = 2 / 121 →
        IsProbabilityMeasure (trapSkeleton.repricedMeasure trapSkeleton.unitCharge m 0) ∧
        trapSkeleton.expectedCountsUnder
            (trapSkeleton.repricedMeasure trapSkeleton.unitCharge m 0) =
          trapNstar ∧
        ∀ ν : Measure (trapSkeleton.Derivation 0), IsProbabilityMeasure ν →
          trapSkeleton.UsesMeetCountConditions trapConds trapBounds ν →
          InformationTheory.discreteRelEntropy
              (trapSkeleton.repricedMeasure trapSkeleton.unitCharge m 0)
              (trapSkeleton.shareLaw cutb γb mb 0) ≤
            InformationTheory.discreteRelEntropy ν (trapSkeleton.shareLaw cutb γb mb 0) := by
  exact ⟨fun _ hγ => CountConditionsTrap.trapSkeleton_isAdmissibleGrammar hγ,
      CountConditionsTrap.exists_drawnChart_eq_trapBase,
      CountConditionsTrap.trapNstar_countDivergence, CountConditionsTrap.trapNcirc_conservesFlow,
      CountConditionsTrap.trapNcirc_meets, CountConditionsTrap.trapNcirc_countDivergence,
      CountConditionsTrap.trapNcirc_lt_trapNstar, CountConditionsTrap.trap_pow_lt_pow,
      CountConditionsTrap.trap_minimizers_of_drawnChart_eq⟩

/-- **E-VI-32 (c), the strictly positive version refuses both** (VI.32(c)). No
share vector, at any positive charge and on either arm, meets the conditions of (a) or of (b):
`ζ = (1, 0)`, `π = 0` is a refusal certificate in (a) and in (b) (`r(S→⟨A⟩) = 1 > 0`,
`Σ_i ζ_i a_{i,0} + π(S) = 0`).

Reading: the witnesses and conditions of `witness_countRefusalSkeleton_not_usesMeetCountConditions`
and `witness_trapSkeleton_closest_uses_eq_trapNstar`; the certificate is `IsRefusalCertificate` from
the start `0`; "meets" is `MeetsCountConditions` of the expected uses `drawnUses`. -/
theorem witness_countConditionsTrap_isRefusalCertificate :
    countRefusalSkeleton.IsRefusalCertificate refusalConds refusalBounds 0 ![1, 0]
      (fun _ => 0) ∧
    trapSkeleton.IsRefusalCertificate trapConds trapBounds 0
      ![1, 0] (fun _ => 0) ∧
    (∀ (cut : Bool) (γ m : countRefusalSkeleton.ProdFun), countRefusalSkeleton.IsPositiveCharge γ →
      countRefusalSkeleton.IsShareVector m →
      ¬ countRefusalSkeleton.MeetsCountConditions refusalConds refusalBounds
        (countRefusalSkeleton.drawnUses cut γ m 0)) ∧
    ∀ (cut : Bool) (γ m : trapSkeleton.ProdFun), trapSkeleton.IsPositiveCharge γ →
      trapSkeleton.IsShareVector m →
      ¬ trapSkeleton.MeetsCountConditions trapConds trapBounds
        (trapSkeleton.drawnUses cut γ m 0) := by
  exact ⟨CountConditionsTrap.refusal_isRefusalCertificate,
      CountConditionsTrap.trap_isRefusalCertificate,
      CountConditionsTrap.refusal_not_meetsCountConditions_drawnUses,
      CountConditionsTrap.trap_not_meetsCountConditions_drawnUses⟩

/-- **E-VI-13′, from the deviation bound to the box event at the empirical rows** (VI.13′). The
visit-level box of VI.11 is the box event of VI.12 and VI.13: under either protocol, with the
empirical rows as centres and the telescoped radii at the visited rules, the box event
`RowsInBox P̂ h Q^env` fails with probability at most `δ_conf`; so VI.13(ii)'s false-positive bound
composes with VI.11.

Reading: the hypotheses are those of `protocolBox_measure_deviation_le_both`, each protocol arm
carrying its own (`N` complete derivations generated by the stream; or a trace with no rejection,
read in order). The centres `P̂(ω)` and radii `h(ω)` are any data-dependent choice that is the
empirical row (`TreeSampleBox.empFreq`, `CappedSampler.empFreq`) at radius
`radiusTel (numParameters V G.Production) δ (cnt(R))` at every visited rule (`0 < cnt(R)`), and some
probability row at radius `1` at every unvisited rule (a box of radius `1` around a row holds every
row, so an unvisited rule constrains nothing). The statement holds for every such choice, and it
concludes that the centres are rows at every rule carrying a production and the radii are
nonnegative — the side conditions `hrow`, `hh` of `certifiedDecisions_flag_falsePositive_le` — so
that statement applies at `hbox` with no further hypothesis. The bound is on the measure, as in
`protocolBox_measure_deviation_le_both`; no measurability of the event is claimed. -/
theorem protocolBox_measure_not_rowsInBox_le_both {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    [∀ R : V, MeasurableSpace (G.Production R)] [∀ R : V, MeasurableSingletonClass (G.Production R)]
    [∀ R : V, DecidableEq (G.Production R)] [Nonempty ((R : V) × G.Production R)]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ∀ R : V, ℕ → Ω → G.Production R) (Q : G.ProdFun)
    (hind : iIndepFun (fun (rk : (_ : V) × ℕ) ω => Y rk.1 rk.2 ω) P)
    (hmeas : ∀ R k, Measurable (Y R k))
    (hlaw : ∀ R k p, P.real {ω | Y R k ω = p} = Q R p)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (∀ (N : ℕ) (w : Ω → Fin N → G.Derivation s),
      (∀ ω, TreeSampleBox.StreamGenerated G (fun R k => Y R k ω) (w ω)) →
      ∀ (Phat : Ω → G.ProdFun) (h : Ω → V → ℝ),
        (∀ ω R, 0 < TreeSampleBox.batchVisits G (w ω) R →
          (∀ p, Phat ω R p = TreeSampleBox.empFreq G (w ω) R p) ∧
          h ω R = ConfidenceBox.radiusTel (PrefixDeviation.numParameters V G.Production) δ
            (TreeSampleBox.batchVisits G (w ω) R)) →
        (∀ ω R, TreeSampleBox.batchVisits G (w ω) R = 0 →
          ConfidenceBox.IsRow (Phat ω R) ∧ h ω R = 1) →
        (∀ ω R, ConfidenceBox.IsRow (Phat ω R)) ∧ (∀ ω R, 0 ≤ h ω R) ∧
          P {ω | ¬ G.RowsInBox (Phat ω) (h ω) Q} ≤ ENNReal.ofReal δ) ∧
    (∀ T : Ω → CappedSampler.Trace V, (∀ ω, CappedSampler.NoRejection (T ω)) →
      (∀ ω, CappedSampler.InOrder (T ω)) →
      ∀ (Phat : Ω → G.ProdFun) (h : Ω → V → ℝ),
        (∀ ω R, 0 < CappedSampler.visits (T ω) R →
          (∀ p, Phat ω R p =
            CappedSampler.empFreq (PrefixDeviation.streamAt Y ω) (T ω) R p) ∧
          h ω R = ConfidenceBox.radiusTel (PrefixDeviation.numParameters V G.Production) δ
            (CappedSampler.visits (T ω) R)) →
        (∀ ω R, CappedSampler.visits (T ω) R = 0 →
          ConfidenceBox.IsRow (Phat ω R) ∧ h ω R = 1) →
        (∀ ω R, ConfidenceBox.IsRow (Phat ω R)) ∧ (∀ ω R, 0 ≤ h ω R) ∧
          P {ω | ¬ G.RowsInBox (Phat ω) (h ω) Q} ≤ ENNReal.ofReal δ) := by
  exact ProtocolBox.measure_not_rowsInBox_le_both G s P Y Q hind hmeas hlaw δ hδ0 hδ1

/-! ### VI.23″ — the identity in the factors, on every skeleton -/

section NonzeroGains

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The squared gains of a matrix `J` on the gauge quotient away from its kernel there: the
quotients `(Jv·Jv)/(v·v)` over nonzero flat vectors `v` that are gauge-fixed and orthogonal (flat
dot product) to every gauge-fixed direction `J` kills. These are the squared gains on the orthogonal
complement of the kernel inside the gauge-fixed directions, so their extremes are the squares of the
largest and the least nonzero singular values of `J` on the gauge quotient. -/
abbrev quotientRangeGainSet (H : Skeleton V) (J : Matrix V (Σ R : V, H.Production R) ℝ) : Set ℝ
    := Skeleton.rangeGainSet H J

open Classical in
/-- The squared condition number of `J_res` over its nonzero singular values on the gauge
quotient, on the priced skeleton: the ratio of the largest to the least squared gain of
`residualJacobian` in `quotientRangeGainSet`. At full column rank on the gauge quotient it is
`hessianCond`. JUNK VALUE: `0` when `quotientRangeGainSet` is empty. -/
noncomputable def residualCondNZ (G : Skeleton V) (cut : Bool) (γ η : G.ProdFun) : ℝ :=
  sSup (quotientRangeGainSet (G.cutIf cut)
      ((G.cutIf cut).residualJacobian γ η)) /
    sInf (quotientRangeGainSet (G.cutIf cut)
      ((G.cutIf cut).residualJacobian γ η))

end NonzeroGains

open Classical in
/-- **E-VI-23″, the identity in the factors: the factorisation** (VI.23″). At every
admissible skeleton and charge,
`J_res = (I − J)⁻¹ B` with `B` block-diagonal over the rules, the block of `R` the row
`b_R = (P(p|R)(Γ̄(p) − Γ̄(R)))_p`, whose entries sum to zero.

Reading: on the priced skeleton `H = G.cutIf cut` (both arms, by clause (C), as in
E-VI-19); `J_res = residualJacobian`, `J = solverJacobian` at `σ(η)`, `b_R(p) = logitSource`.
"Block-diagonal over the rules" is the shape of `B`: its entry at row `T` and column `⟨R, p⟩` is
`b_R(p)` when `T = R` and `0` otherwise. Decidable equality of productions is classical. -/
theorem cutIf_residualJacobian_eq_inv_mul_logitSource {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (η : G.ProdFun) :
    (G.cutIf cut).residualJacobian γ η =
      (1 - (G.cutIf cut).solverJacobian γ ((G.cutIf cut).softmaxShare η))⁻¹ *
        Matrix.of (fun (T : V) (a : Σ R : V, (G.cutIf cut).Production R) =>
          (Pi.single a.1 ((G.cutIf cut).logitSource γ
            ((G.cutIf cut).softmaxShare η) a.1 a.2) : V → ℝ) T) ∧
    ∀ R : V, ∑ p : G.Production R,
      (G.cutIf cut).logitSource γ ((G.cutIf cut).softmaxShare η) R p = 0 := by
  exact ⟨residualJacobian_eq_inv_mul
    (G.cutIf_productive cut hadm.productive) hadm.charge_pos η,
    sum_logitSource (G.cutIf_productive cut hadm.productive) hadm.charge_pos η⟩

open Classical in
/-- **E-VI-23″, the rank** (VI.23″). At every
admissible skeleton and charge, the rank of `J_res` is the number of rules whose production
charges are not all equal; these are exactly the rules `R` with `b_R ≠ 0` (the
set `S` of the conditioning clause `cutIf_residualRangeCondSq_bounds`).

Reading: as in `cutIf_residualJacobian_eq_inv_mul_logitSource`; the production charges are
`prodChargeFun` at `Γ̄(η) = momentMap`. The first conjunct is the rank clause of E-VI-19 (c); the
second ties it to the rows of `B`. -/
theorem cutIf_residualJacobian_rank_logitSource_iff {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (η : G.ProdFun) :
    ((G.cutIf cut).residualJacobian γ η).rank =
      (Finset.univ.filter fun R : V => ∃ p q : G.Production R,
        (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ η) R p ≠
          (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ
              η) R q).card ∧
    ∀ R : V, (∃ p : G.Production R,
        (G.cutIf cut).logitSource γ ((G.cutIf cut).softmaxShare η) R p ≠ 0) ↔
      ∃ p q : G.Production R,
        (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ η) R p ≠
          (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ
              η) R q := by
  exact ⟨(Skeleton.cutIf_residualJacobian_rank hadm cut η).1,
    exists_logitSource_ne_zero_iff
      (G.cutIf_productive cut hadm.productive) hadm.charge_pos η⟩

open Classical in
/-- **E-VI-23″, the conditioning** (VI.23″).
At every admissible skeleton and charge, over the nonzero singular values on the gauge quotient,
`cond(K_S)/s_b ≤ cond(J_res) ≤ cond(K_S)·s_b`, where `K = (I − J)⁻¹`, `K_S` its columns at the
rules `S` with `b_R ≠ 0`, and `s_b` the spread (largest over smallest) of `‖b_R‖` over `S`.

Reading: as in `cutIf_residualJacobian_eq_inv_mul_logitSource`. "Over the nonzero singular values on
the gauge quotient" is `residualCondNZ` (the extremes of the squared gains of `J_res` on gauge-fixed
directions orthogonal to its kernel there). The condition numbers enter squared, as in
`cutIf_residualJacobian_factors`: `cond(J_res)²` is `residualCondNZ` and `cond(K_S)²` is
`Matrix.GaussNewton.condSq` of the submatrix of `K` at the columns `S = {R | ∃ p, b_R(p) ≠ 0}` (`K`
is invertible, so `K_S` has full column rank and all its gains count). `‖b_R‖` is the Euclidean norm
`√(Σ_p b_R(p)²)`. The spread enters, as in `cutIf_residualJacobian_factors`, as every pair of bounds
`a ≤ ‖b_R‖ ≤ A` over `S` with `a > 0` (so `s_b ≤ A/a`, with equality at the extrema), which implies,
and at the extrema is, the clause's form. When `S` is empty `J_res = 0`, both sides are Lean's junk
`0`, and the clause is vacuous in content. -/
theorem cutIf_residualRangeCondSq_bounds {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (η : G.ProdFun) :
    ∀ a A : ℝ, 0 < a →
      (∀ R : V, (∃ p : G.Production R, (G.cutIf cut).logitSource γ
          ((G.cutIf cut).softmaxShare η) R p ≠ 0) →
        a ≤ Real.sqrt (∑ p : G.Production R, (G.cutIf cut).logitSource γ
          ((G.cutIf cut).softmaxShare η) R p ^ 2) ∧
        Real.sqrt (∑ p : G.Production R, (G.cutIf cut).logitSource γ
          ((G.cutIf cut).softmaxShare η) R p ^ 2) ≤ A) →
      residualCondNZ G cut γ η ≤ Matrix.GaussNewton.condSq
          (((1 - (G.cutIf cut).solverJacobian γ
            ((G.cutIf cut).softmaxShare η))⁻¹).submatrix id
            (Subtype.val : {R : V // ∃ p : G.Production R, (G.cutIf cut).logitSource γ
              ((G.cutIf cut).softmaxShare η) R p ≠ 0} → V)) * (A / a) ^ 2 ∧
        Matrix.GaussNewton.condSq
          (((1 - (G.cutIf cut).solverJacobian γ
            ((G.cutIf cut).softmaxShare η))⁻¹).submatrix id
            (Subtype.val : {R : V // ∃ p : G.Production R, (G.cutIf cut).logitSource γ
              ((G.cutIf cut).softmaxShare η) R p ≠ 0} → V)) * (a / A) ^ 2 ≤
          residualCondNZ G cut γ η := by
  exact Skeleton.cutIf_residualRangeCondSq_bounds G s γ hadm cut η

/-- **Witness skeleton** `A → ⟨B⟩ | a`, `B → ⟨A⟩` on `Fin 2` (`A = 0`, `B = 1`): rule `0` has two
productions, `0 = ⟨B⟩` and `1 = a` (terminal); rule `1` has the one production `0 = ⟨A⟩`. On it the
full condition number of `(I − J)⁻¹` does not bound `cond(J_res)` from below
(`witness_rankOneGraph_residualCondNZ_eq_one`). -/
def rankOneGraph : Skeleton (Fin 2) where
  Production R := Fin (if R = 0 then 2 else 1)
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p.val = 0 then (if S = R then 0 else 1) else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

open Classical in
/-- **E-VI-23″, witness: the full `cond(K)` fails on the lower side**
(VI.23″). On `A → ⟨B⟩ | a`, `B → ⟨A⟩` at the unit charge, every output `(1 − ε, ε)` at `A`
(`ε ∈ (0, 1)`) is the pricing output of some share vector; along every sequence of such share
vectors with `ε → 0`, `J_res` has rank one and `cond(J_res) = 1` over its nonzero singular values on
the gauge quotient at every term, while `κ_res`, the condition number of `(I − J)⁻¹`, diverges.
Since `S = {A}` here (`s_b = 1`), no bound `κ_res/s_b ≤ cond(J_res)` holds.

Reading: the row of `A` is listed `⟨B⟩` first, `a` second; `B`'s row is `(1)`, forced. Share vectors
are reached through logits (`softmaxShare` is onto the share vectors); `P = chart` at the unit
charge on the full arm. `cond(J_res)² = 1` is
`residualCondNZ = 1`; `κ_res → ∞` is `condSq ((1 − J)⁻¹) → ∞`, as in
`witness_resolventGraph_tendsto_hessianCond`. The failure of the full-`K` lower bound is the
conjunction of the two (stated through them, not as a separate clause). No particular curve is
chosen: the statement quantifies over every sequence of share vectors with these outputs and
`ε → 0`. -/
theorem witness_rankOneGraph_residualCondNZ_eq_one :
    (∀ e : ℝ, 0 < e → e < 1 → ∃ η : rankOneGraph.ProdFun,
      rankOneGraph.chart rankOneGraph.unitCharge
          (rankOneGraph.softmaxShare η) 0 =
        fun p => if p.val = 0 then 1 - e else e) ∧
    ∀ (η : ℕ → rankOneGraph.ProdFun) (e : ℕ → ℝ), (∀ n, 0 < e n ∧ e n < 1) →
      Tendsto e atTop (𝓝 0) →
      (∀ n, rankOneGraph.chart rankOneGraph.unitCharge
          (rankOneGraph.softmaxShare (η n)) 0 =
        fun p => if p.val = 0 then 1 - e n else e n) →
      (∀ n, (rankOneGraph.residualJacobian rankOneGraph.unitCharge (η n)).rank =
          1 ∧
        residualCondNZ rankOneGraph false rankOneGraph.unitCharge (η n) = 1) ∧
      Tendsto (fun n => Matrix.GaussNewton.condSq ((1 - rankOneGraph.solverJacobian
          rankOneGraph.unitCharge (rankOneGraph.softmaxShare (η n)))⁻¹))
        atTop atTop := by
  exact RankOneWitness.rankOne_witness

/-! ### EM in shares extended: the MAP round and the generalised round -/

section MapRound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The expected complete-data fit `e^{Q_m(m')}`, `Q_m(m') = Σ_R Σ_{p∈R} N_m(p)·ln P_{γ,m'}(p|R)`,
read through its exponential `Π_R Π_{p∈R} P_{γ,m'}(p|R)^{N_m(p)}`: the posterior expected counts at
`m` (`emCounts`) scored by the candidate `m'`'s re-priced output. A candidate whose support misses a
production with `N_m(p) > 0` scores zero (`Q_m(m') = −∞`), and `0^0 = 1` keeps the convention
`0·ln 0 = 0`. -/
noncomputable def emQAt (cut : Bool) (G : Skeleton V) (γ : G.ProdFun) {s : V}
    (d : G.ObservationData s) (m m' : G.ProdFun) : ℝ :=
  ∏ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ m' R p ^ emCounts cut G γ d m R p

/-- The augmented expected complete-data fit `e^{Q^pr_m(m')}`,
`Q^pr_m(m') = Σ_R Σ_{p∈R} N^pr_m(p)·ln P_{γ,m'}(p|R)`, read through its exponential as `emQAt`. -/
noncomputable def mapQAt (cut : Bool) (G : Skeleton V) (γ m0 : G.ProdFun) (Npr : ℝ)
    {s : V} (d : G.ObservationData s) (m m' : G.ProdFun) : ℝ :=
  ∏ R, ∏ p : G.Production R,
    (G.cutIf cut).repricedOutput γ m' R p ^ mapCountsAt cut G γ m0 Npr d m R p

/-- The rows of a partial round at `m` on a chosen set `C` of rules: the count ratios
`N_m(p)/N_m(R)` on the rules of `C`, and `m`'s rows (its re-priced output) elsewhere. JUNK VALUE:
`0` at a rule of `C` with `N_m(R) = 0`. -/
noncomputable def partialRowsAt (cut : Bool) (G : Skeleton V) (γ : G.ProdFun) {s : V}
    (d : G.ObservationData s) (m : G.ProdFun) (C : Finset V) : G.ProdFun :=
  fun R p => if R ∈ C then emCounts cut G γ d m R p / G.ruleMass (emCounts cut G γ d m) R
    else (G.cutIf cut).repricedOutput γ m R p

end MapRound

/-- **E-VI-33 (a), the MAP round** (VI.33(a); cut arm by clause (C)). At every
charge, for all observation data, every base share vector `m⁰` and every prior strength
`N^pr > 0`, and every `m ∈ 𝔽` with posterior expected counts `N_m`: the augmented counts
`N^pr_m = N_m + N^pr·t^0_s` are strictly positive, conserve flow with root mass
`(Σ_i ω_i + N^pr)·𝟙_s` and are anchored; the MAP round `m^{pr+} = 𝔪_{Γ̄_{N^pr_m}}[N^pr_m]` is a
strictly positive share vector — no mask, no gate, no floor — whose pricing output is
`N^pr_m(p)/N^pr_m(R)` at every rule; rules the observations never visit carry the base's output
exactly; hence every round from every fed start is a strictly positive share vector that prices
safely (subcritical) and is fed.

Reading: `N_m` is `emCounts`, `N^pr_m` is `mapCountsAt`, `m^{pr+}` is `mapRoundAt`, the iterates
`mapIterateAt`; `𝔽` is `IsFedAt`; `t^0_s` is `drawnUses cut γ m0 s` (as in E-VI-30 (a)). The
weights of `ObservationData` sum to one, so the root mass is `(1 + N^pr)·𝟙_s`. Flow and anchoring
are stated on `G` and on the priced skeleton with the root mass read by `rootMassAt` (clause
(C2)), as in E-VI-30 (a). The pricing output is the drawn rows `drawnChart cut γ`; "a rule the
observations never visit" is a rule with `N_m(R) = 0`. "Every round from every fed start" is every
iterate after the start (`k + 1`): the start itself may lie on a face. "Prices safely" is
`PricesSafely` (proper, strictly positive, subcritical drawn rows). -/
theorem mapRound_spec {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (Npr : ℝ) (hNpr : 0 < Npr) (d : G.ObservationData s) :
    ∀ m : G.ProdFun, IsFedAt cut G γ d m →
      (∀ R (p : G.Production R), 0 < mapCountsAt cut G γ m0 Npr d m R p) ∧
      G.ConservesFlow (mapCountsAt cut G γ m0 Npr d m) (Pi.single s (1 + Npr)) ∧
      G.IsAnchored (mapCountsAt cut G γ m0 Npr d m) (Pi.single s (1 + Npr)) ∧
      (G.cutIf cut).ConservesFlow (mapCountsAt cut G γ m0 Npr d m)
        (rootMassAt cut G (mapCountsAt cut G γ m0 Npr d m) (Pi.single s (1 + Npr))) ∧
      (G.cutIf cut).IsAnchored (mapCountsAt cut G γ m0 Npr d m)
        (rootMassAt cut G (mapCountsAt cut G γ m0 Npr d m) (Pi.single s (1 + Npr))) ∧
      G.IsShareVector (mapRoundAt cut G γ m0 Npr d m) ∧
      (∀ R (p : G.Production R), G.drawnChart cut γ (mapRoundAt cut G γ m0 Npr d m) R p =
        mapCountsAt cut G γ m0 Npr d m R p / G.ruleMass (mapCountsAt cut G γ m0 Npr d m) R) ∧
      (∀ R, ¬ 0 < G.ruleMass (emCounts cut G γ d m) R → ∀ p : G.Production R,
        G.drawnChart cut γ (mapRoundAt cut G γ m0 Npr d m) R p = G.drawnChart cut γ m0 R p) ∧
      ∀ k : ℕ, G.IsShareVector (mapIterateAt cut G γ m0 Npr d m (k + 1)) ∧
        PricesSafely G cut γ (mapIterateAt cut G γ m0 Npr d m (k + 1)) ∧
        IsFedAt cut G γ d (mapIterateAt cut G γ m0 Npr d m (k + 1)) := by
  exact Skeleton.mapRound_spec hadm cut hm0 hNpr d

/-- **E-VI-33 (b), the augmented fit never falls** (VI.33(b); cut arm by clause (C)). For every `m
∈ 𝔽`, `LL^pr(m^{pr+}) ≥ LL^pr(m)`: the EM inequality with the prior term
carried on both sides, the MAP round being the unique maximiser of the augmented expected
complete-data fit `Q^pr_m(m') = Σ_R Σ_{p∈R} N^pr_m(p)·ln P_{γ,m'}(p|R)`. Along the rounds `LL^pr`
is nondecreasing and bounded above, so it converges.

Reading: `LL^pr` is read through its exponential `augFitAt` (the observed fit `emLikelihoodAt`
times the prior factor; a face where the prior factor vanishes has `LL^pr = −∞`, fit `0`), and
`Q^pr_m` through its exponential `mapQAt`, as E-VI-30 (c) reads `ℓ^pr` over proper rows; the
bound above is `e^{LL^pr} ≤ 1`. The candidates `m'` of the maximiser are the gated closed share
vectors of the priced skeleton (those whose law `P_{γ,m'}` VI.D11 defines); uniqueness is: a
candidate attaining the maximum is the MAP round. The iterates are `mapIterateAt`. -/
theorem augFitAt_le_mapRoundAt {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (Npr : ℝ) (hNpr : 0 < Npr) (d : G.ObservationData s) :
    (∀ m : G.ProdFun, IsFedAt cut G γ d m →
      augFitAt cut G γ m0 Npr d m ≤ augFitAt cut G γ m0 Npr d (mapRoundAt cut G γ m0 Npr d m)) ∧
    (∀ m : G.ProdFun, IsFedAt cut G γ d m → ∀ m' : G.ProdFun,
      (G.cutIf cut).IsGatedClosedShare m' →
      mapQAt cut G γ m0 Npr d m m' ≤
        mapQAt cut G γ m0 Npr d m (mapRoundAt cut G γ m0 Npr d m)) ∧
    (∀ m : G.ProdFun, IsFedAt cut G γ d m → ∀ m' : G.ProdFun,
      (G.cutIf cut).IsGatedClosedShare m' →
      mapQAt cut G γ m0 Npr d m m' = mapQAt cut G γ m0 Npr d m (mapRoundAt cut G γ m0 Npr d m) →
      m' = mapRoundAt cut G γ m0 Npr d m) ∧
    (∀ m : G.ProdFun, IsFedAt cut G γ d m → augFitAt cut G γ m0 Npr d m ≤ 1) ∧
    (∀ m : G.ProdFun, IsFedAt cut G γ d m →
      Monotone (fun k : ℕ => augFitAt cut G γ m0 Npr d (mapIterateAt cut G γ m0 Npr d m k)) ∧
        ∃ ℓ : ℝ, Tendsto (fun k : ℕ =>
          augFitAt cut G γ m0 Npr d (mapIterateAt cut G γ m0 Npr d m k)) atTop (𝓝 ℓ)) := by
  exact ⟨fun _ hm => Skeleton.augFit_le_mapRound hadm cut hm0 hNpr d hm,
    fun _ hm _ hm' => (Skeleton.mapQ_le_mapRound_and_eq hadm cut hm0 hNpr d hm hm').1,
    fun _ hm _ hm' => (Skeleton.mapQ_le_mapRound_and_eq hadm cut hm0 hNpr d hm hm').2,
    fun _ hm => Skeleton.augFit_le_one hadm cut hm0 hNpr d hm,
    fun _ hm => Skeleton.monotone_augFit_mapIterate hadm cut hm0 hNpr d hm⟩

/-- **E-VI-33 (c), bounded counts and strictly positive limit points** (VI.33(c); cut arm by clause
(C)). When every observation `O_i` is a finite set of derivations, the
posterior expected counts are bounded uniformly over `m` by the largest size in the observations,
so every MAP round's output row is bounded below by
`N^pr t^0_s(p) / (N^pr v⁰_s(R) + Σ_i ω_i·max_i |O_i|)` at every production; the iterates stay in a
compact set of strictly positive share vectors and every limit point is strictly positive.

Reading: a finite observation is `(d.obs i).carrier.Finite`; the size of a derivation is its number
of applying nodes `DerivationLaw.nodeCount`, and `max_i |O_i|` is the largest size of a derivation
in the observations (not the number of derivations). The first conjunct says the largest size exists
for finite observations; the rest is stated for every bound `B` on the sizes (the convention
"extrema enter as every upper bound": at the exact maximum it is the clause's form), and holds
without finiteness once such a bound is given — in a finite grammar an observation of bounded sizes
is finite. The weights sum to one, so `Σ_i ω_i·max_i |O_i|` is `B`. The counts are bounded through
their rule masses `N_m(R) ≤ B`. `v⁰_s` is `drawnTreeLawVisitation cut γ m0 s`, `t^0_s` is
`drawnUses cut γ m0 s`; the output is `drawnChart cut γ`. "A compact set of strictly positive share
vectors" is one compact `K` of share vectors holding every iterate after the start, uniformly over
fed starts; "limit point" is `MapClusterPt` along `atTop`, as in
`emStep_eq_and_hasFDerivAt_of_mapClusterPt`. -/
theorem isShareVector_mapClusterPt_mapIterateAt_of_bounded {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (Npr : ℝ) (hNpr : 0 < Npr) (d : G.ObservationData s) :
    ((∀ i, (d.obs i).carrier.Finite) →
      ∃ B : ℕ, ∀ i, ∀ τ ∈ (d.obs i).carrier, DerivationLaw.nodeCount τ ≤ B) ∧
    ∀ B : ℝ, (∀ i, ∀ τ ∈ (d.obs i).carrier, (DerivationLaw.nodeCount τ : ℝ) ≤ B) →
      (∀ m : G.ProdFun, IsFedAt cut G γ d m → ∀ R, G.ruleMass (emCounts cut G γ d m) R ≤ B) ∧
      (∀ m : G.ProdFun, IsFedAt cut G γ d m → ∀ R (p : G.Production R),
        Npr * G.drawnUses cut γ m0 s R p / (Npr * G.drawnTreeLawVisitation cut γ m0 s R + B) ≤
          G.drawnChart cut γ (mapRoundAt cut G γ m0 Npr d m) R p) ∧
      (∃ K : Set G.ProdFun, IsCompact K ∧ (∀ m' ∈ K, G.IsShareVector m') ∧
        ∀ m : G.ProdFun, IsFedAt cut G γ d m → ∀ k : ℕ,
          mapIterateAt cut G γ m0 Npr d m (k + 1) ∈ K) ∧
      ∀ m : G.ProdFun, IsFedAt cut G γ d m → ∀ mbar : G.ProdFun,
        MapClusterPt mbar atTop (fun k : ℕ => mapIterateAt cut G γ m0 Npr d m k) →
        G.IsShareVector mbar := by
  exact ⟨Skeleton.exists_nodeCount_le_of_finite d, fun _ hB =>
    ⟨fun _ hm R => Skeleton.ruleMass_expectedCountsUnder_posteriorMix_le d _
      (Skeleton.posteriorMix_isProbabilityMeasure_hasFiniteMeanSize_of_isFed G hadm cut d
        hm).1 hB R,
    fun _ hm R p => Skeleton.le_drawnChart_mapRound hadm cut hm0 hNpr d hB hm R p,
    Skeleton.exists_isCompact_mapIterate_mem hadm cut hm0 hNpr d hB,
    fun _ hm _ h => Skeleton.isShareVector_of_mapClusterPt_mapIterate hadm cut hm0 hNpr d hB
      hm h⟩⟩

/-- **E-VI-33 (c), VI.9(d) in full for the MAP round** (VI.33(c); cut arm by clause (C)). When every
observation is a finite set of derivations, from every fed start: the MAP rounds have a limit point,
and it is strictly positive; every limit point is a fixed point of the MAP round and a stationary
point of `LL^pr`, and `LL^pr` along the rounds tends to its value there; the iterates converge
whenever a limit point is isolated among the fixed points. (A limit on a face, possible for the
plain rounds, does not arise; convergence when the fixed points near a limit point form a continuum
is OPEN and is not stated.)

Reading: as in `isShareVector_mapClusterPt_mapIterateAt_of_bounded` and
`emStep_eq_and_hasFDerivAt_of_mapClusterPt`, `tendsto_emLikelihood_emIterate_of_mapClusterPt`,
`tendsto_emIterate_of_mapClusterPt_of_isolated`, with the plain round `emStepAt` replaced by
`mapRoundAt`, its iterates by the sequence `mapIterateAt`, and the fit `emLikelihoodAt` by the
augmented fit `augFitAt` (`e^{LL^pr}`; its derivative vanishes exactly where that of `LL^pr` does,
the fit being positive at a share vector). "Isolated among the fixed points" is a neighbourhood
holding no other strictly positive fixed share vector (every fixed point of a fed start's round is a
share vector, by `mapRound_spec`). -/
theorem mapIterate_limit_of_finite {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (Npr : ℝ) (hNpr : 0 < Npr) (d : G.ObservationData s)
    (hfin : ∀ i, (d.obs i).carrier.Finite) (m : G.ProdFun) (hfed : IsFedAt cut G γ d m) :
    -- the rounds have a limit point, and it is strictly positive
    (∃ mbar : G.ProdFun, G.IsShareVector mbar ∧
      MapClusterPt mbar atTop (mapIterateAt cut G γ m0 Npr d m)) ∧
    -- every limit point is a fixed point, a stationary point, and the fit tends to its value there
    (∀ mbar : G.ProdFun, MapClusterPt mbar atTop (mapIterateAt cut G γ m0 Npr d m) →
      mapRoundAt cut G γ m0 Npr d mbar = mbar ∧
        HasFDerivAt (fun ϑ => augFitAt cut G γ m0 Npr d (G.coordShares ϑ))
          (0 : (G.CoordIdx → ℝ) →L[ℝ] ℝ) (G.simplexCoords mbar) ∧
        Tendsto (fun k => augFitAt cut G γ m0 Npr d (mapIterateAt cut G γ m0 Npr d m k)) atTop
          (𝓝 (augFitAt cut G γ m0 Npr d mbar))) ∧
    -- a limit point isolated among the fixed points is the limit
    ∀ mbar : G.ProdFun, MapClusterPt mbar atTop (mapIterateAt cut G γ m0 Npr d m) →
      (∃ U ∈ 𝓝 mbar, ∀ m' ∈ U, G.IsShareVector m' →
        mapRoundAt cut G γ m0 Npr d m' = m' → m' = mbar) →
      Tendsto (mapIterateAt cut G γ m0 Npr d m) atTop (𝓝 mbar) := by
  exact Skeleton.mapIterate_limit_of_finite hadm cut hm0 hNpr d hfin hfed

/-- **E-VI-33 (c), fixed points of the MAP round** (VI.33(c); cut arm by clause (C)). A share
vector `m` is fixed by the MAP round
exactly when `N^pr_m(p)·Γ̄_m(p) ∝ m_p` within every rule; and every strictly positive fixed point
of the MAP round is a stationary point of `LL^pr`.

Reading: the augmented form of `emStepAt_eq_self_iff` and
`hasFDerivAt_emLikelihood_coordShares_of_emStep_eq`: `N^pr_m` is `mapCountsAt`, `Γ̄_m` the solved
charge through each production at the from-zero solve of `m`, proportionality "a factor `k` at that
rule"; the augmented counts are strictly positive (`mapRound_spec`), so there is no `N(R) = 0` case
and no `m⁰` clause. `LL^pr` is read through `augFitAt` in the local share coordinates, as in
`mapIterate_limit_of_finite`. A share vector is fed (`emIterateAt_pricesByMask_of_isFedAt`), so no
fed hypothesis is stated.

Widened: the observations need not be finite. -/
theorem mapRoundAt_eq_self_iff {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (Npr : ℝ) (hNpr : 0 < Npr) (d : G.ObservationData s) :
    (∀ m : G.ProdFun, G.IsShareVector m →
      (mapRoundAt cut G γ m0 Npr d m = m ↔
        ∀ R, ∃ k : ℝ, ∀ p : G.Production R,
          mapCountsAt cut G γ m0 Npr d m R p * (G.cutIf cut).prodChargeFun γ
            ((G.cutIf cut).repricedChargedLfp γ m) R p = k * m R p)) ∧
    ∀ m : G.ProdFun, G.IsShareVector m → mapRoundAt cut G γ m0 Npr d m = m →
      HasFDerivAt (fun ϑ => augFitAt cut G γ m0 Npr d (G.coordShares ϑ))
        (0 : (G.CoordIdx → ℝ) →L[ℝ] ℝ) (G.simplexCoords m) := by
  exact ⟨fun _ hm => Skeleton.mapRound_eq_self_iff hadm cut hm0 hNpr d hm,
    fun _ hm hfix =>
      Skeleton.hasFDerivAt_augFit_coordShares_of_mapRound_eq hadm cut hm0 hNpr d hm hfix⟩

/-- **Witness skeleton** `S → ⟨S⟩⟨S⟩⟨S⟩ | a` on one rule: production `true` references `S` three
times, production `false` is terminal. The statements named `witness_mapEMGrammar_…` are about it.
(The library `AbstentionWitness.abstention` is the same skeleton with `Fin 2` productions.) -/
def mapEMGrammar : Skeleton Unit where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if p then 3 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The counts of `T` observations of the one-node derivation `a` with the same pseudo-count `c`
added to both productions of `mapEMGrammar`: `c` at the stay `true`, `c + T` at `a`. A count
vector, read as a row only in the witness `witness_mapEMGrammar_uniform_not_prior`. -/
noncomputable def mapEMUniformCounts (c T : ℝ) : mapEMGrammar.ProdFun :=
  fun _ p => cond (show Bool from p) c (c + T)

/-- **E-VI-33 (d), witness: a uniform pseudo-count is not a prior of this kind** (VI.33(d)). On
`S → ⟨S⟩⟨S⟩⟨S⟩ | a` with the corpus of `T` observations of `a`, adding the same pseudo-count `c > 0`
to both productions and reading the row as frequencies gives `P(stay) = c/(2c + T)` and the mean
matrix `3c/(2c + T)`: at `c = T` its radius is `1` (critical), above `c = T` it exceeds `1`; from
`c = T` on the row is not subcritical, so no share vector at any positive charge, on either arm, has
it as pricing output (adding a uniform pseudo-count to the counts of a row, the usual smoothing, can
take a grammar with a cyclic component out of the subcritical laws).

Reading: the counts are `mapEMUniformCounts c T`, the row "read as frequencies" is the count ratios
`N(p)/N(R)`, computed from the counts and not a pricing output, formed only for this witness; the
proper law is `IsProperLaw`; the mean matrix is `meanMatrix` (`1 × 1`) and its radius
`Matrix.realRadius`. "A row that finishes only with infinite expected size" at `c = T` is read
through the radius `1` and non-subcriticality; the infinite expected size is not stated separately.
`T > 0` (a nonempty corpus). -/
theorem witness_mapEMGrammar_uniform_not_prior :
    ∀ c T : ℝ, 0 < c → 0 < T →
      (fun R p => mapEMUniformCounts c T R p /
          mapEMGrammar.ruleMass (mapEMUniformCounts c T) R) =
        (fun _ p => cond (show Bool from p) (c / (2 * c + T)) ((c + T) / (2 * c + T))) ∧
      mapEMGrammar.IsProperLaw (fun R p => mapEMUniformCounts c T R p /
          mapEMGrammar.ruleMass (mapEMUniformCounts c T) R) ∧
      mapEMGrammar.meanMatrix (fun R p => mapEMUniformCounts c T R p /
          mapEMGrammar.ruleMass (mapEMUniformCounts c T) R) () () =
        3 * c / (2 * c + T) ∧
      (c = T → Matrix.realRadius (mapEMGrammar.meanMatrix (fun R p =>
          mapEMUniformCounts c T R p /
            mapEMGrammar.ruleMass (mapEMUniformCounts c T) R)) = 1) ∧
      (T < c → 1 < Matrix.realRadius (mapEMGrammar.meanMatrix (fun R p =>
          mapEMUniformCounts c T R p /
            mapEMGrammar.ruleMass (mapEMUniformCounts c T) R))) ∧
      (T ≤ c →
        ¬ mapEMGrammar.IsSubcriticalLaw (fun R p => mapEMUniformCounts c T R p /
            mapEMGrammar.ruleMass (mapEMUniformCounts c T) R) ∧
        ∀ (cut : Bool) (γ m : mapEMGrammar.ProdFun), mapEMGrammar.IsPositiveCharge γ →
          mapEMGrammar.IsShareVector m →
          mapEMGrammar.drawnChart cut γ m ≠ fun R p => mapEMUniformCounts c T R p /
            mapEMGrammar.ruleMass (mapEMUniformCounts c T) R) := by
  exact MapEMWitness.uniform_not_prior

/-- **E-VI-33 (d), witness: the flow-conserving prior never tips the grammar** (VI.33(d)). On `S →
⟨S⟩⟨S⟩⟨S⟩ | a` at the unit charge with base `m⁰` the equal shares and data whose
observations are all the one-node derivation `a`: at every strength `N^pr > 0` and every fed `m`
the MAP round's output is `P(stay) = N^pr·t^0_s(stay) / (N^pr·v⁰_s(S) + 1)`, at most `P⁰(stay)`;
`Γ̄(S) = (2 + √10)/3` solves `3Γ̄(S)² − 4Γ̄(S) − 2 = 0`, `P⁰(stay) = Γ̄(S)/(2(1 + 3Γ̄(S)))`, and
`0.139 < P⁰(stay) < 0.140 < 1/3`.

Reading: `mapEMGrammar` (`true` is the stay); the observation "the one-node derivation" is the set
of derivations that never apply the stay, as in `witness_treeSkeleton_tree_leaf_round`; the data are
any observation data all of whose observations are that set. The full skeleton is read (one rule, so
the cut skeleton is the same). `t^0_s` is `drawnUses false 1 𝟙`, `v⁰_s` is
`drawnTreeLawVisitation false 1 𝟙`, `P⁰` is `drawnChart false 1 𝟙`, `Γ̄` is `chargedLfp`;
`t^0_s(stay) = v⁰_s(S)·P⁰(stay)` is the definition of `drawnUses` (`drawnUses_apply`), not a
conjunct. The `1` in the denominator is the total weight of the data: observation data carry weights
summing to one (VI.D11), so a corpus of `T` unit-weight observations at strength `N` is this form at
strength `N/T`: "every strength" here covers every corpus size. -/
theorem witness_mapEMGrammar_prior_never_tips :
    ∀ d : mapEMGrammar.ObservationData (),
      (∀ i, (d.obs i).carrier = {τ | τ.useCount ⟨(), true⟩ = 0}) →
      ∀ Npr : ℝ, 0 < Npr → ∀ m : mapEMGrammar.ProdFun,
        IsFedAt false mapEMGrammar mapEMGrammar.unitCharge d m →
        mapEMGrammar.drawnChart false mapEMGrammar.unitCharge
            (mapRoundAt false mapEMGrammar mapEMGrammar.unitCharge mapEMGrammar.equalShares
              Npr d m) () true =
          Npr * mapEMGrammar.drawnUses false mapEMGrammar.unitCharge mapEMGrammar.equalShares
              () () true /
            (Npr * mapEMGrammar.drawnTreeLawVisitation false mapEMGrammar.unitCharge
              mapEMGrammar.equalShares () () + 1) ∧
        mapEMGrammar.drawnChart false mapEMGrammar.unitCharge
            (mapRoundAt false mapEMGrammar mapEMGrammar.unitCharge mapEMGrammar.equalShares
              Npr d m) () true ≤
          mapEMGrammar.drawnChart false mapEMGrammar.unitCharge mapEMGrammar.equalShares
            () true ∧
        mapEMGrammar.chargedLfp mapEMGrammar.unitCharge mapEMGrammar.equalShares () =
          (2 + Real.sqrt 10) / 3 ∧
        3 * mapEMGrammar.chargedLfp mapEMGrammar.unitCharge
              mapEMGrammar.equalShares () ^ 2 -
            4 * mapEMGrammar.chargedLfp mapEMGrammar.unitCharge
              mapEMGrammar.equalShares () - 2 = 0 ∧
        mapEMGrammar.drawnChart false mapEMGrammar.unitCharge mapEMGrammar.equalShares
            () true =
          mapEMGrammar.chargedLfp mapEMGrammar.unitCharge
              mapEMGrammar.equalShares () /
            (2 * (1 + 3 * mapEMGrammar.chargedLfp mapEMGrammar.unitCharge
              mapEMGrammar.equalShares ())) ∧
        (0.139 : ℝ) < mapEMGrammar.drawnChart false mapEMGrammar.unitCharge
            mapEMGrammar.equalShares () true ∧
        mapEMGrammar.drawnChart false mapEMGrammar.unitCharge mapEMGrammar.equalShares
            () true < 0.140 ∧
        (0.140 : ℝ) < 1 / 3 := by
  exact MapEMWitness.prior_never_tips

/-- **E-VI-34 (a), the generalised EM inequality** (VI.34(a); cut arm by clause (C)). At every
charge, for all observation data and every `m ∈ 𝔽` with posterior expected counts `N_m`, and
`Q_m(m') = Σ_R Σ_{p∈R} N_m(p)·ln P_{γ,m'}(p|R)` (`−∞` when the support of `m'` misses that of
`N_m`): every candidate `m'` with `Q_m(m') ≥ Q_m(m)` has `LL(m') ≥ LL(m)`; the plain round `m⁺`
maximises `Q_m` over the candidates; a candidate with `LL(m') < LL(m)` has `Q_m(m') < Q_m(m)`.

Reading: `LL` is read through the fit `e^{LL}` (`emLikelihoodAt`) and `Q_m` through its exponential
`emQAt` (a candidate missing the support of `N_m` scores `0`, i.e. `−∞`); both are monotone
readings. The candidates `m'` are the gated closed share vectors of the priced skeleton: the closed
share vectors whose law `P_{γ,m'}` VI.D11 defines (productive support), the domain on which `LL(m')`
exists; that closedness alone does not give it, even where the support contains that of `N_m`, is
`witness_countRefusalSkeleton_closed_candidate_no_pricing`. The support condition is carried by
`emQAt`. The third conjunct is the contrapositive of the
first. The plain round is `emStepAt`. -/
theorem emLikelihoodAt_le_of_emQAt_le {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s :
    V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (d : G.ObservationData s) :
    (∀ m : G.ProdFun, IsFedAt cut G γ d m → ∀ m' : G.ProdFun,
      (G.cutIf cut).IsGatedClosedShare m' →
      emQAt cut G γ d m m ≤ emQAt cut G γ d m m' →
      emLikelihoodAt cut G γ d m ≤ emLikelihoodAt cut G γ d m') ∧
    (∀ m : G.ProdFun, IsFedAt cut G γ d m → ∀ m' : G.ProdFun,
      (G.cutIf cut).IsGatedClosedShare m' →
      emQAt cut G γ d m m' ≤ emQAt cut G γ d m (emStepAt cut G γ m0 d m)) ∧
    (∀ m : G.ProdFun, IsFedAt cut G γ d m → ∀ m' : G.ProdFun,
      (G.cutIf cut).IsGatedClosedShare m' →
      emLikelihoodAt cut G γ d m' < emLikelihoodAt cut G γ d m →
      emQAt cut G γ d m m' < emQAt cut G γ d m m) := by
  exact ⟨fun m hm m' hm' h => Skeleton.arm_emLikelihood_le_of_prod_rpow_le hadm cut d hm
      hm' h, fun m hm m' hm' => Skeleton.prod_rpow_le_prod_rpow_arm_emStep hadm cut hm0 d
      hm hm', fun m hm m' hm' h => Skeleton.prod_rpow_lt_of_arm_emLikelihood_lt hadm cut d
      hm hm' h⟩

/-- The closed share vector `S (1, 1)`, `A (2, 0)` on `countRefusalSkeleton`: at `A` the whole share
sits on `A → b⟨A⟩` (VI.34(a), the witness that a candidate needs productive support). -/
noncomputable def countRefusalClosedCandidate : countRefusalSkeleton.ProdFun := fun R p =>
  if R = 0 then 1 else if (show Bool from p) = true then 2 else 0

/-- **E-VI-34 (a), witness: a candidate needs productive support** (VI.34(a); a witness grammar). On
`S → ⟨A⟩ | a`, `A → b⟨A⟩ | c`, let every observation be exactly the derivation `S → a`. At every
positive charge, on either arm, the guessed counts `N_m` of every fed `m` are positive at `S → a`
only. The closed share vector `S (1, 1)`, `A (2, 0)` is positive there, so its support contains that
of `N_m`. But its support leaves `A` with `b⟨A⟩` alone: that support is not productive, and the
pricing equation at this share vector has no nonnegative solution, being `x(A) = γ(b⟨A⟩) + x(A)` at
`A`. So no `P_{γ,m′}` exists by which such a candidate could be scored.

Reading: the data are those of a corpus whose counts are one use of `S → a` and nothing else
(`ObservationData.ofCorpus`), and one such corpus exists; "not productive" is
`¬ IsGatedClosedShare` on the priced skeleton, a solution is `IsNonnegFixedPoint`. -/
theorem witness_countRefusalSkeleton_closed_candidate_no_pricing :
    (∃ c : countRefusalSkeleton.Corpus 0, ∃ _ : 0 < c.size,
      c.count = fun R p => if R = 0 ∧ p = false then 1 else 0) ∧
    ∀ (c : countRefusalSkeleton.Corpus 0) (hc : 0 < c.size),
      (c.count = fun R p => if R = 0 ∧ p = false then 1 else 0) →
      countRefusalSkeleton.IsClosedShare countRefusalClosedCandidate ∧
      ∀ (cut : Bool) (γ : countRefusalSkeleton.ProdFun), countRefusalSkeleton.IsPositiveCharge γ →
        (∀ m : countRefusalSkeleton.ProdFun,
          IsFedAt cut countRefusalSkeleton γ (Skeleton.ObservationData.ofCorpus c hc) m →
          ∀ R (p : countRefusalSkeleton.Production R),
            0 < emCounts cut countRefusalSkeleton γ (Skeleton.ObservationData.ofCorpus c hc) m R p ↔
              R = 0 ∧ p = false) ∧
        ¬ (countRefusalSkeleton.cutIf cut).IsGatedClosedShare countRefusalClosedCandidate ∧
        ¬ ∃ x : Fin 2 → ℝ, (countRefusalSkeleton.cutIf cut).IsNonnegFixedPoint γ
          countRefusalClosedCandidate x := by
  exact ⟨GeneralizedEMWitness.exists_corpus_terminal,
    fun c hc h => GeneralizedEMWitness.closed_candidate_no_pricing c hc h⟩

/-- **E-VI-34 (b), checkable rounds** (VI.34(b); cut arm by clause (C)). A damped, averaged or
smoothed round — a share mixture `(1−ϑ)m⁺ + ϑm'` of VI.9(e)(ii) — ascends whenever
`Q_m(mixture) ≥ Q_m(m)`, a number computed from the posterior expected counts and the candidate's
pricing output.

Reading: the mixture, `ϑ ∈ [0, 1]` and `m'` are those of `isGatedClosedShare_mix_emStepAt`, with the
condition under which the mixture is priced by its mask (`ϑ < 1`, or `m'` gated); `Q_m` is
`emQAt` and the fit `emLikelihoodAt`, as in `emLikelihoodAt_le_of_emQAt_le`. That a damped round
need not raise `Q_m` (share mixing is not row mixing) is
`witness_dampedWitness_damped_round_fails_check`. -/
theorem arm_emLikelihood_le_mix_of_prod_rpow_le {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (d : G.ObservationData s) :
    ∀ m : G.ProdFun, IsFedAt cut G γ d m → ∀ ϑ : ℝ, 0 ≤ ϑ → ϑ ≤ 1 →
      ∀ m' : G.ProdFun, G.IsClosedShare m' → (ϑ < 1 ∨ (G.cutIf cut).IsGatedClosedShare m') →
        emQAt cut G γ d m m ≤
          emQAt cut G γ d m ((1 - ϑ) • emStepAt cut G γ m0 d m + ϑ • m') →
        emLikelihoodAt cut G γ d m ≤
          emLikelihoodAt cut G γ d ((1 - ϑ) • emStepAt cut G γ m0 d m + ϑ • m') := by
  exact fun m hm ϑ h0 h1 m' hm' h hle =>
    Skeleton.arm_emLikelihood_le_mix_of_prod_rpow_le hadm cut m0 hm0 d hm h0 h1 hm' h hle

/-- **E-VI-34 (b), witness: the damped round fails the check** (VI.34(b)). On
VI.9(e)(ii)'s witness `S → ⟨A⟩⟨A⟩ | ε | ⟨A⟩, A → ε | ε` at charges `(1, 50, 50; 1, 50)`, with
the one observation `{S → ε; S → ⟨A⟩ with A → a}`, from `m = (1/2, 3/2, 1; 1/2, 3/2)` the plain
round `m⁺` is `(0, 171/91, 102/91; 2, 0)`, and the damped round `(9/10)m + (1/10)m⁺`, whose fit
falls (`witness_dampedWitness_damped_round`), has `Q_m(damped) < Q_m(m)`: it fails the check.

Reading: `dampedWitness`, `dampedWitnessCharge`, `dampedWitnessShares`,
`dampedWitnessStep` and the observation as in `witness_dampedWitness_damped_round`; the plain
round `m⁺` of `m` is `emStep` at `m`, the same at every `m⁰` (both rules are always counted);
`Q_m` is `emQAt` on the full skeleton (`cut = false`). `Q_m` does not read `m⁰`. -/
theorem witness_dampedWitness_damped_round_fails_check :
    ∀ d : dampedWitness.ObservationData 0,
      (∀ i, (d.obs i).carrier = {τ | τ.useCount ⟨0, (0 : Fin 3)⟩ = 0 ∧
        τ.useCount ⟨1, (1 : Fin 2)⟩ = 0}) →
      (∀ m0 : dampedWitness.ProdFun,
        dampedWitness.emStep dampedWitnessCharge m0 d dampedWitnessShares =
          dampedWitnessStep) ∧
      emQAt false dampedWitness dampedWitnessCharge d dampedWitnessShares
          ((9 / 10 : ℝ) • dampedWitnessShares + (1 / 10 : ℝ) • dampedWitnessStep) <
        emQAt false dampedWitness dampedWitnessCharge d dampedWitnessShares
          dampedWitnessShares := by
  exact fun d h => ⟨fun m0 => (ShareEMWitness.damped_round d h m0).1,
    GeneralizedEMWitness.damped_round_fails_check d h⟩

/-- **E-VI-34 (c), partial rounds** (VI.34(c); cut arm by clause (C)). For every
`m ∈ 𝔽` and a chosen set `C` of rules, the rows `N_m(p)/N_m(R)` on `C` with `m`'s rows elsewhere
raise `Q_m` rule by rule; they are the output of a share vector exactly when that row set is
subcritical (I.20's check), and then the partial round exists and ascends.

Reading: the rows are `partialRowsAt` (on `C` the count ratios, elsewhere `m`'s re-priced output);
the count ratio `N_m(p)/N_m(R)` exists only at a rule with `N_m(R) > 0`, so `C` is chosen among
those rules (the rows are defined at no other). "Rule by rule" is the per-rule factor
`Π_{p∈R} P(p|R)^{N_m(p)}` of `emQAt`. "The output of a share vector" is read as the re-priced output
of a gated closed share vector of the priced skeleton: the partial rows may vanish (a zero count on
`C`, a face of `m` off `C`), and where they are strictly positive such a vector is a share vector.
Subcriticality is `IsSubcriticalLaw` on `G`; I.20's check (one solve and a sign) is its library
equivalent `isSubcriticalLaw_iff_isUnit_and_inv_mulVec_nonneg`. "Ascends" is `LL(m') ≥ LL(m)`
through the fit `emLikelihoodAt`. -/
theorem partial_round {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (d : G.ObservationData s) :
    ∀ m : G.ProdFun, IsFedAt cut G γ d m → ∀ C : Finset V,
      (∀ R ∈ C, 0 < G.ruleMass (emCounts cut G γ d m) R) →
      (∀ R, ∏ p : G.Production R,
          (G.cutIf cut).repricedOutput γ m R p ^ emCounts cut G γ d m R p ≤
        ∏ p : G.Production R, partialRowsAt cut G γ d m C R p ^ emCounts cut G γ d m R p) ∧
      ((∃ m' : G.ProdFun, (G.cutIf cut).IsGatedClosedShare m' ∧
          (G.cutIf cut).repricedOutput γ m' = partialRowsAt cut G γ d m C) ↔
        G.IsSubcriticalLaw (partialRowsAt cut G γ d m C)) ∧
      ∀ m' : G.ProdFun, (G.cutIf cut).IsGatedClosedShare m' →
        (G.cutIf cut).repricedOutput γ m' = partialRowsAt cut G γ d m C →
        emLikelihoodAt cut G γ d m ≤ emLikelihoodAt cut G γ d m' := by
  exact fun m hm C hC => Skeleton.partial_round hadm cut d hm C hC

/-- **Witness skeleton** `S → ⟨A⟩⟨A⟩ | a`, `A → ⟨S⟩ | b` on `Fin 2` (`S = 0`, `A = 1`): at each rule
production `true` is the reference production (`⟨A⟩⟨A⟩` at `S`, `⟨S⟩` at `A`) and `false` the
terminal one. The statement about it is `witness_spliceSkeleton_splice_not_subcritical`. -/
def spliceSkeleton : Skeleton (Fin 2) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p then (if R = 0 ∧ S = 1 then 2 else if R = 1 ∧ S = 0 then 1 else 0) else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The witness law `(0.9, 0.1 ; 0.1, 0.9)` on `spliceSkeleton` (rows of `S` then `A`, the
reference production first). -/
noncomputable def spliceFirst : spliceSkeleton.ProdFun :=
  fun R p => if R = 0 then cond (show Bool from p) (9 / 10) (1 / 10)
    else cond (show Bool from p) (1 / 10) (9 / 10)

/-- The witness law `(0.1, 0.9 ; 0.9, 0.1)` on `spliceSkeleton`. -/
noncomputable def spliceSecond : spliceSkeleton.ProdFun :=
  fun R p => if R = 0 then cond (show Bool from p) (1 / 10) (9 / 10)
    else cond (show Bool from p) (9 / 10) (1 / 10)

/-- The splice of the two witness laws: `S`'s row from the first, `A`'s from the second. -/
noncomputable def spliceRows : spliceSkeleton.ProdFun :=
  fun R p => if R = 0 then spliceFirst R p else spliceSecond R p

/-- **E-VI-34 (c), witness: a splice of two subcritical laws need not be subcritical** (VI.34(c)).
On `S → ⟨A⟩⟨A⟩ | a`, `A → ⟨S⟩ | b`, the laws `(0.9, 0.1 ; 0.1, 0.9)` and
`(0.1, 0.9 ; 0.9, 0.1)` are proper and subcritical, their mean matrices of radius `√0.18`; the
splice taking `S`'s row from the first and `A`'s from the second is proper with radius
`√(1.8·0.9) ≈ 1.27`, not subcritical, and no share vector at any positive charge, on either arm,
has it as pricing output.

Reading: `spliceSkeleton`, `spliceFirst`, `spliceSecond`,
`spliceRows`; radii are `Matrix.realRadius` of `meanMatrix`; `√(1.8·0.9)` is
`Real.sqrt (162/100)`, `≈ 1.27` being read as the bracket `(1.27, 1.28)`. -/
theorem witness_spliceSkeleton_splice_not_subcritical :
    spliceSkeleton.IsProperLaw spliceFirst ∧
    spliceSkeleton.IsProperLaw spliceSecond ∧
    spliceSkeleton.IsProperLaw spliceRows ∧
    spliceSkeleton.IsSubcriticalLaw spliceFirst ∧
    spliceSkeleton.IsSubcriticalLaw spliceSecond ∧
    Matrix.realRadius (spliceSkeleton.meanMatrix spliceFirst) =
      Real.sqrt (18 / 100) ∧
    Matrix.realRadius (spliceSkeleton.meanMatrix spliceSecond) =
      Real.sqrt (18 / 100) ∧
    Matrix.realRadius (spliceSkeleton.meanMatrix spliceRows) =
      Real.sqrt (162 / 100) ∧
    (1.27 : ℝ) < Real.sqrt (162 / 100) ∧ Real.sqrt (162 / 100) < 1.28 ∧
    ¬ spliceSkeleton.IsSubcriticalLaw spliceRows ∧
    ∀ (cut : Bool) (γ m : spliceSkeleton.ProdFun), spliceSkeleton.IsPositiveCharge γ →
      spliceSkeleton.IsShareVector m → spliceSkeleton.drawnChart cut γ m ≠
        spliceRows := by
  exact GeneralizedEMWitness.splice_not_subcritical

/-! ### VI.35 — split–merge training in shares -/

section ForgettingAndMergeBack

variable {V V' : Type*} [Fintype V] [Fintype V'] [DecidableEq V] [DecidableEq V']
  {G : Skeleton V} {G' : Skeleton V'} {s : V} {s' : V'}

/-- The forgotten law `μ := φ_*P♯` of a closed share vector `m'` of a refinement: the push-forward
along forgetting (`Refinement.forgetDerivation`) of the law at `m'` on the priced skeleton of `G'`
(`repricedMeasureAt`). It is computed from the law of the refinement and installed nowhere. -/
noncomputable abbrev forgottenLaw (r : GrammarCoarsening.Refinement G' s' G s) (cut' : Bool)
    (γ' m' : G'.ProdFun) : Measure (G.Derivation s) :=
  (repricedMeasureAt cut' G' γ' m' s').map r.forgetDerivation

/-- The push-forward along forgetting of the posterior mixture, given the fibre data of `d`, of the
law at `m'` on the priced skeleton of `G'`: the posterior on the refinement with the copies
forgotten. -/
noncomputable abbrev forgottenPosterior (r : GrammarCoarsening.Refinement G' s' G s) (cut' : Bool)
    (γ' : G'.ProdFun) (d : G.ObservationData s) (m' : G'.ProdFun) : Measure (G.Derivation s) :=
  ((r.fiberData d).posteriorMix (repricedMeasureAt cut' G' γ' m' s')).map r.forgetDerivation

/-- The merge back `m^mb := 𝔪_{Γ̄_{N_μ}}[N_μ]` at the forgotten law `μ` of `m'`: the maximisation
step `mStepAt` of `G`'s priced skeleton at `μ`, with `m⁰` on the rules `μ` never visits. -/
noncomputable abbrev mergeBackAt (G : Skeleton V) (r : GrammarCoarsening.Refinement G' s' G s)
    (cut' : Bool) (γ' m' : G'.ProdFun) (cut : Bool) (γ m0 : G.ProdFun) : G.ProdFun :=
  mStepAt cut G γ m0 (forgottenLaw r cut' γ' m')

/-- The expected complete-data score `e^{Σ_R Σ_{p∈R} N(p)·ln P_{γ,m}(p|R)}` of a count vector `N` at
a candidate `m`, read through its exponential `Π_R Π_{p∈R} P_{γ,m}(p|R)^{N(p)}` with `P_{γ,m}`
the re-priced output of the priced skeleton (`0^0 = 1`: the convention `0·ln 0 = 0`). -/
noncomputable abbrev countScoreAt (cut : Bool) (G : Skeleton V) (γ N m : G.ProdFun) : ℝ :=
  ∏ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ m R p ^ N R p

/-- The copies a fine law visits agree: two fine productions at copies of positive visit `v`
with the same image carry the same fibre total. -/
abbrev VisitedCopiesAgree (r : GrammarCoarsening.Refinement G' s' G s) (P' : G'.ProdFun)
    (v : V' → ℝ) : Prop :=
  ∀ (R' S' : V') (p' : G'.Production R') (q' : G'.Production S'), 0 < v R' → 0 < v S' →
    r.imgProd ⟨R', p'⟩ = r.imgProd ⟨S', q'⟩ → r.fiberTotal P' R' p' = r.fiberTotal P' S' q'

/-- The spread of the copies `𝒮 := Σ_{R'} v(R')·KL(f_{R'} ‖ P(·|φR'))`: each copy's forgotten row
`f_{R'}` (`fiberCount` of the fine law) against the row `P` at its image, weighted by the visits
`v` (row divergences as sums of `InformationTheory.klTerm`, in `ℝ≥0∞`). -/
noncomputable abbrev copySpread (r : GrammarCoarsening.Refinement G' s' G s) (P' : G'.ProdFun)
    (v : V' → ℝ) (P : G.ProdFun) : ℝ≥0∞ :=
  ∑ R', ENNReal.ofReal (v R') *
    ∑ p : G.Production (r.vmap R'),
      InformationTheory.klTerm (r.fiberCount P' R' p) (P (r.vmap R') p)

/-- A share mixture of the copies' rows of shares: each copy `R'` of `R` contributes its shares
`m'` summed over the productions over each `p` (`prodFiberTotal`) and rescaled from `n_{R'}` to
`n_R`, with the mixing weight `w R'`. -/
noncomputable abbrev copyMixture (G : Skeleton V)
    (r : GrammarCoarsening.Refinement G' s' G s) (w : V' → ℝ) (m' : G'.ProdFun) : G.ProdFun :=
  r.prodFiberTotal fun R' p' => w R' * ((G.n (r.vmap R') : ℝ) / (G'.n R' : ℝ)) * m' R' p'

end ForgettingAndMergeBack

/-- **E-VI-35 (a), forgetting a law whose copies agree** (VI.35(a); either arm of the refinement by
clause (C)). If the pricing output `P♯` of a gated closed share vector of a
refinement `G♯` has copies that agree, with forgotten rows `f`, then `f` is a proper subcritical
law of `G` and forgetting carries the law of `P♯` from `s♯` onto the law of the rows `f`: every
`τ ∈ Der(s)` has `P♯(φ⁻¹(τ)) = Π_{u∈τ} f(p_u|R_u)`.

Reading: the refinement is `GrammarCoarsening.Refinement G' s' G s` (`r.vmap`, `r.emap`, the
reference bijection); `P♯` is `(G'.cutIf cut').repricedOutput γ' m'` (the drawn rows of the priced
skeleton of `G♯`, a law on the productions of `G♯`); "copies agree" is `AgreesAt` of the fibre
totals at every rule, and `f` is `forgetRows`; the law of rows is `rowsMeasure`, the product over
the nodes is `Derivation.prob`; the push-forward is `forgottenLaw`. The charge of `G` is not
read. The carried-charge clause is `agreesAt_repricedOutput_of_row_eq` and
`agreesAt_duplicate_repricedOutput`. -/
theorem forgetRows_repricedOutput_law {V V' : Type*} [Fintype V] [Fintype V'] [DecidableEq V]
    [DecidableEq V']
    (G : Skeleton V) (s : V) (G' : Skeleton V') (s' : V')
    (r : GrammarCoarsening.Refinement G' s' G s) (γ' : G'.ProdFun)
    (hadm' : G'.IsAdmissibleGrammar s' γ') (cut' : Bool) (m' : G'.ProdFun)
    (hm' : (G'.cutIf cut').IsGatedClosedShare m')
    (hagree : ∀ R, r.AgreesAt (r.fiberTotal ((G'.cutIf cut').repricedOutput γ' m')) R) :
    G.IsProperLaw (r.forgetRows ((G'.cutIf cut').repricedOutput γ' m')) ∧
    G.IsSubcriticalLaw (r.forgetRows ((G'.cutIf cut').repricedOutput γ' m')) ∧
    forgottenLaw r cut' γ' m' =
      G.rowsMeasure (r.forgetRows ((G'.cutIf cut').repricedOutput γ' m')) s ∧
    ∀ τ : G.Derivation s, repricedMeasureAt cut' G' γ' m' s' (r.fiber τ) =
      ENNReal.ofReal (τ.prob (r.forgetRows ((G'.cutIf cut').repricedOutput γ' m'))) := by
  exact GrammarCoarsening.Refinement.forgetRows_repricedOutput_law r hadm' cut' hm' hagree

/-- **E-VI-35 (a), the carried charge: copies made by values** (VI.35(a); either arm by clause
(C)). Annotate `G` by values (`ReplicatingAnnotation.eraseRefinement`, the start
carrying a single value). Under the charge carried along forgetting (`γ♯ = γ∘φ`), for a
production function of the annotated grammar whose copies of a rule `R` carry the same row, the
copies of `R` agree on the re-priced output (no other property of it is used).

Reading: the copies `⟨R, j⟩` of the annotation have the same productions (pairs of a production
of `R` and a value tuple on its children, the same children at every copy), so "the same row of
shares" is equality of `m'` at every two copies on every production; `γ∘φ` is `pullProdFun γ`;
the output is the re-priced output of the priced skeleton of `G♯` and "agree" is `AgreesAt` of
its fibre totals at `R`. Both arms hold here because the copies of `R` lie in the same component
of `G♯` exactly when `R` is cyclic, so the cut skeleton treats them alike; for copies made whole
the clause is stated on the full arm only (`agreesAt_duplicate_repricedOutput`). -/
theorem agreesAt_repricedOutput_of_row_eq {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (s
    : V)
    (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    (j₀ : Φ s) [Subsingleton (Φ s)] (γ : G.ProdFun)
    (cut : Bool) (m' : (ReplicatingDuplication.replicateGraph G Φ).ProdFun) (R : V)
    (hrow : ∀ (j j' : Φ R) (e : Σ p : G.Production R, ReplicatingDuplication.ValueTuple G Φ p),
      m' ⟨R, j⟩ e = m' ⟨R, j'⟩ e) :
    (ReplicatingAnnotation.eraseRefinement G Φ s j₀).AgreesAt
      ((ReplicatingAnnotation.eraseRefinement G Φ s j₀).fiberTotal
        (((ReplicatingDuplication.replicateGraph G Φ).cutIf cut).repricedOutput
          ((ReplicatingAnnotation.eraseRefinement G Φ s j₀).pullProdFun γ) m')) R := by
  exact ReplicatingAnnotation.agreesAt_repricedOutput_of_row_eq G s Φ j₀ γ cut R hrow

/-- **E-VI-35 (a), the carried charge: copies made whole** (VI.35(a); the full arm). Copy a rule `A`
other than the start whole (`Skeleton.duplicationRefinement`, each copy carrying `A`'s production
list, every occurrence of `A` assigned a copy). Under the charge carried along forgetting
(`γ♯ = γ∘φ`), at a gated closed share vector of the copied grammar whose copies of `A` carry the
same row of shares (the row is all that is asked), the copies of every rule agree on the pricing
output.

Reading: the copies of `A` are `Sum.inr j`, each with the productions of `A`; "the same row of
shares" is equality of `m'` at every two copies on every production of `A`; the rules other than `A`
have one copy each. `γ∘φ` is `pullProdFun γ`; "agree" is `AgreesAt` of the fibre totals of the
re-priced output of the copied grammar. Stated on the full arm only: on the cut arm the clause fails
when a copy's references to the other copies leave its component
(`witness_wholeCopyCutGrammar_not_agreesAt_cut`: with `A` of `s → ⟨A⟩, A → ⟨A⟩ | a` copied into
`A₀ → ⟨A₁⟩ | a` and `A₁ → ⟨A₁⟩ | a`, the cut deletes `A₀`'s reference and keeps `A₁`'s, and the two
copies price differently). -/
theorem agreesAt_duplicate_repricedOutput {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s A : V) {F : Type*} [Fintype F] [DecidableEq F] [Nonempty F]
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F) (hs : s ≠ A)
    (γ : G.ProdFun)
    (m' : (G.duplicate A F featOut featSelf).ProdFun)
    (hrow : ∀ (j j' : F) (p : G.Production A), m' (Sum.inr j) p = m' (Sum.inr j') p) :
    ∀ R, (G.duplicationRefinement A featOut featSelf hs).AgreesAt
      ((G.duplicationRefinement A featOut featSelf hs).fiberTotal
        ((G.duplicate A F featOut featSelf).repricedOutput
          ((G.duplicationRefinement A featOut featSelf hs).pullProdFun γ) m')) R := by
  exact Skeleton.agreesAt_duplicate_repricedOutput G s A featOut featSelf hs γ hrow

/-- **E-VI-35 (b), a split loses no fit** (VI.35(b); either arm on each grammar by clause (C)). For
a gated closed share vector `m` of `G` with pricing output `P_{γ,m}`: its uniform
refinement is proper, strictly positive exactly on `m`'s support and subcritical, so at every
charge `γ♯` of `G♯` exactly one gated closed share vector `m♯` of `G♯` (the refined shares) prices
to it, a share vector when `m` is (I.21; on the cut I.22). `P♯_{m♯}(O♯) = P_m(O)` for every
partial observation `O`; `m` is fed by data `D` exactly when `m♯` is fed by the fibre data, and the
fit of `m♯` on the fibre data equals the fit of `m` on `D`.

Reading: the uniform refinement is `spreadRows` of the output `(G.cutIf cut).repricedOutput γ m`;
"prices to it" is equality of the re-priced output of `G♯`'s priced skeleton (arm `cut'`, any
admissible charge `γ'`); exactly one is existence plus uniqueness among gated closed share
vectors. The support of `m` is where `m` is positive (the output vanishes off it). The fibre
observation and fibre data are `fiberObservation`, `fiberData`; fed and fit are `IsFedAt`,
`emLikelihoodAt` on each grammar's arm. The two arms are independent flags. The refined shares
at `γ♯ = γ∘φ` are `tiedShareLift_spreadRows`; the comparison of the best fits is
`refinement_sSup_arm_emLikelihood_le`. -/
theorem refinedShares_theory {V V' : Type*} [Fintype V] [Fintype V'] [DecidableEq V] [DecidableEq
    V']
    (G : Skeleton V) (s : V) (G' : Skeleton V') (s' : V')
    (r : GrammarCoarsening.Refinement G' s' G s) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (γ' : G'.ProdFun) (hadm' : G'.IsAdmissibleGrammar s' γ') (cut cut' : Bool) (m : G.ProdFun)
    (hm : (G.cutIf cut).IsGatedClosedShare m) :
    G'.IsProperLaw (r.spreadRows ((G.cutIf cut).repricedOutput γ m)) ∧
    (∀ (R' : V') (p' : G'.Production R'),
      0 < r.spreadRows ((G.cutIf cut).repricedOutput γ m) R' p' ↔
        0 < m (r.vmap R') (r.emap R' p')) ∧
    G'.IsSubcriticalLaw (r.spreadRows ((G.cutIf cut).repricedOutput γ m)) ∧
    ∃ msharp : G'.ProdFun, (G'.cutIf cut').IsGatedClosedShare msharp ∧
      (G'.cutIf cut').repricedOutput γ' msharp =
        r.spreadRows ((G.cutIf cut).repricedOutput γ m) ∧
      (∀ m'' : G'.ProdFun, (G'.cutIf cut').IsGatedClosedShare m'' →
        (G'.cutIf cut').repricedOutput γ' m'' = r.spreadRows ((G.cutIf cut).repricedOutput γ m) →
        m'' = msharp) ∧
      (G.IsShareVector m → G'.IsShareVector msharp) ∧
      (∀ O : G.PartialObservation s,
        repricedMeasureAt cut' G' γ' msharp s' (r.fiberObservation O).carrier =
          repricedMeasureAt cut G γ m s O.carrier) ∧
      ∀ d : G.ObservationData s,
        (IsFedAt cut G γ d m ↔ IsFedAt cut' G' γ' (r.fiberData d) msharp) ∧
        emLikelihoodAt cut' G' γ' (r.fiberData d) msharp = emLikelihoodAt cut G γ d m := by
  exact GrammarCoarsening.Refinement.refinedShares_theory r hadm hadm' cut cut' hm

/-- **E-VI-35 (b), the refined shares at the carried charge** (VI.35(b); the full arm). At the
charge carried along forgetting, `γ♯ = γ∘φ`, the refined shares of a gated closed share
vector `m` of `G` read `m♯_{p'} = m_p·n_{R'}/(n_R·k_{R'}(p))` for `p'` over `p` at `R'`: it is
a gated closed share vector of `G♯` (a share vector when `m` is) whose pricing output is the
uniform refinement of `P_{γ,m}`.

Reading: the refined shares at the carried charge are the library `Coarsening.tiedShareLift`
(`k_{R'}(p)` the number of productions of `R'` over `p`); `γ∘φ` is `pullProdFun γ`; the output is
`repricedOutput` and the uniform refinement `spreadRows`. By the uniqueness in
`refinedShares_theory` it is the refined shares at `γ∘φ`. Stated on the full arm for every
refinement: on the cut arm a copy whose references leave its component is priced on a different cut
skeleton and the closed form can fail (`witness_wholeCopyCutGrammar_tiedShareLift_ne_spreadRows`);
the annotation by values on either arm is `tiedShareLift_theory`. -/
theorem tiedShareLift_spreadRows {V V' : Type*} [Fintype V] [Fintype V']
    (G : Skeleton V) (s : V) (G' : Skeleton V') (s' : V')
    (r : GrammarCoarsening.Refinement G' s' G s) (γ : G.ProdFun) (m : G.ProdFun)
    (hm : G.IsGatedClosedShare m) :
    G'.IsGatedClosedShare (r.tiedShareLift m) ∧
    G'.repricedOutput (r.pullProdFun γ) (r.tiedShareLift m) = r.spreadRows (G.repricedOutput γ m) ∧
    (G.IsShareVector m → G'.IsShareVector (r.tiedShareLift m)) := by
  exact ⟨GrammarCoarsening.Coarsening.isGatedClosedShare_tiedShareLift r.toCoarsening
    r.emap_surjective hm, GrammarCoarsening.Coarsening.repricedOutput_tiedShareLift r.toCoarsening
    r.emap_surjective γ, GrammarCoarsening.Coarsening.isShareVector_tiedShareLift
    r.toCoarsening r.emap_surjective⟩

/-- **E-VI-35 (b), the refined shares of an annotation by values** (VI.35(b); either arm by clause
(C)). Along the annotation by values (`eraseRefinement`), at the carried
charge `γ♯ = γ∘φ`, the refined shares (`tiedShareLift`) of a gated closed share vector `m` of `G`
are a gated closed share vector of the annotated grammar (a share vector when `m` is) whose pricing
output is the uniform refinement of `P_{γ,m}`, on either arm.

Reading: as `tiedShareLift_spreadRows`, with the priced skeletons `cutIf cut` of both grammars. On
the cut arm the components of the annotation are the copies of the components of `G` (a copy `⟨R,
j⟩` reaches `⟨S, k⟩` exactly when `R` reaches `S`), so the cut skeleton of the annotation is the
annotation of the cut skeleton. -/
theorem tiedShareLift_theory {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    (j₀ : Φ s) [Subsingleton (Φ s)] (γ : G.ProdFun)
    (cut : Bool) (m : G.ProdFun) (hm : (G.cutIf cut).IsGatedClosedShare m) :
    ((ReplicatingDuplication.replicateGraph G Φ).cutIf cut).IsGatedClosedShare
      ((ReplicatingAnnotation.eraseRefinement G Φ s j₀).tiedShareLift m) ∧
    ((ReplicatingDuplication.replicateGraph G Φ).cutIf cut).repricedOutput
        ((ReplicatingAnnotation.eraseRefinement G Φ s j₀).pullProdFun γ)
        ((ReplicatingAnnotation.eraseRefinement G Φ s j₀).tiedShareLift m) =
      (ReplicatingAnnotation.eraseRefinement G Φ s j₀).spreadRows
        ((G.cutIf cut).repricedOutput γ m) ∧
    (G.IsShareVector m → (ReplicatingDuplication.replicateGraph G Φ).IsShareVector
      ((ReplicatingAnnotation.eraseRefinement G Φ s j₀).tiedShareLift m)) := by
  exact ReplicatingAnnotation.tiedShareLift_theory G s Φ j₀ γ cut hm

/-- **E-VI-35 (b), the best fits** (VI.35(b); either arm on each grammar). The best
fit over the share vectors of `G♯` on the fibre data is at least the best fit over the share
vectors of `G` on the data, at every pair of charges.

Reading: "best fit" is the supremum `sSup` of the fit `emLikelihoodAt` over the share vectors
(both sets are nonempty, and every fit is at most one, `emLikelihoodAt_le_emStepAt`). -/
theorem refinement_sSup_arm_emLikelihood_le {V V' : Type*} [Fintype V] [Fintype V'] [DecidableEq V]
    [DecidableEq V']
    (G : Skeleton V) (s : V) (G' : Skeleton V') (s' : V')
    (r : GrammarCoarsening.Refinement G' s' G s) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (γ' : G'.ProdFun) (hadm' : G'.IsAdmissibleGrammar s' γ') (cut cut' : Bool)
    (d : G.ObservationData s) :
    sSup ((fun m => emLikelihoodAt cut G γ d m) '' {m : G.ProdFun | G.IsShareVector m}) ≤
      sSup ((fun m => emLikelihoodAt cut' G' γ' (r.fiberData d) m) ''
        {m : G'.ProdFun | G'.IsShareVector m}) := by
  exact GrammarCoarsening.Refinement.sSup_arm_emLikelihood_le r hadm hadm' cut cut' d

/-- **E-VI-35 (c), EM on the refinement** (VI.35(c); either arm on each grammar).
From the refined shares `m♯` of a fed `m`, every EM iterate on `G♯` on the fibre data has a fit at
least the fit of `m` on the original data.

Reading: the fibre data `fiberData d` are observation data of `G♯` (a construction, not a
clause), so VI.9, VI.33 and VI.34 apply to `G♯` as stated there; this statement states only the new
clause. The refined shares are any gated closed share vector of `G♯` whose output is the uniform
refinement of `m`'s (unique by `refinedShares_theory`); the iterates are `emIterateAt` on `G♯` with
any base share vector `m0'`. A completely seen derivation's fibre observation is its fibre
(`fiberObservation_singleton_carrier`). -/
theorem refinement_le_arm_emLikelihood_emIterate {V V' : Type*} [Fintype V] [Fintype V']
    [DecidableEq V] [DecidableEq V']
    (G : Skeleton V) (s : V) (G' : Skeleton V') (s' : V')
    (r : GrammarCoarsening.Refinement G' s' G s) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (γ' : G'.ProdFun) (hadm' : G'.IsAdmissibleGrammar s' γ') (cut cut' : Bool) (m0' : G'.ProdFun)
    (hm0' : G'.IsShareVector m0') (d : G.ObservationData s) (m : G.ProdFun)
    (hfed : IsFedAt cut G γ d m) (msharp : G'.ProdFun)
    (hmsharp : (G'.cutIf cut').IsGatedClosedShare msharp)
    (hout : (G'.cutIf cut').repricedOutput γ' msharp =
      r.spreadRows ((G.cutIf cut).repricedOutput γ m)) :
    ∀ k : ℕ, emLikelihoodAt cut G γ d m ≤
      emLikelihoodAt cut' G' γ' (r.fiberData d)
        (emIterateAt cut' G' γ' m0' (r.fiberData d) msharp k) := by
  exact GrammarCoarsening.Refinement.le_arm_emLikelihood_emIterate r hadm hadm' cut cut' hm0' d
    hfed hmsharp hout

/-- **E-VI-35 (d), the merge back** (VI.35(d); either arm on each grammar). For a
gated closed share vector `m♯` of `G♯`, the forgotten law `μ := φ_*P♯_{m♯}` is a probability law
of finite mean size whose expected uses are the fibre totals of the fine ones,
`N_μ(p) = Σ_{p' over p} t♯_{s♯}(p')`. The merge back `m^mb := 𝔪_{Γ̄_{N_μ}}[N_μ]` (with `m⁰` where
`N_μ(R) = 0`) is a gated closed share vector of `G` whose pricing is subcritical, and the unique
gated closed share vector with `m⁰` on the rules `μ` never visits of greatest `Σ_p N_μ(p)·ln
P_{γ,m}(p|R)`.

Reading: `μ` is `forgottenLaw`, `m^mb` is `mergeBackAt` (`mStepAt` at `μ`); expected uses are
`expectedCountsUnder` and the fibre totals over all copies are `prodFiberTotal`; "whose pricing is
subcritical" is `PricesByMask`; the score is read through its exponential `countScoreAt` (as
`emQAt`), and "unique" is: a candidate with `m⁰` on the unvisited rules attaining the score of
`m^mb` is `m^mb`. That `m^mb` is the closest pricing of `G` to `μ` is `mergeBack_closest`. -/
theorem forgottenLaw_mergeBackAt_theory {V V' : Type*} [Fintype V] [Fintype V'] [DecidableEq V]
    [DecidableEq V']
    (G : Skeleton V) (s : V) (G' : Skeleton V') (s' : V')
    (r : GrammarCoarsening.Refinement G' s' G s) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (γ' : G'.ProdFun) (hadm' : G'.IsAdmissibleGrammar s' γ') (cut cut' : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (m' : G'.ProdFun) (hm' : (G'.cutIf cut').IsGatedClosedShare m') :
    IsProbabilityMeasure (forgottenLaw r cut' γ' m') ∧
    G.HasFiniteMeanSize (forgottenLaw r cut' γ' m') ∧
    G.expectedCountsUnder (forgottenLaw r cut' γ' m') =
      r.prodFiberTotal (G'.expectedCountsUnder (repricedMeasureAt cut' G' γ' m' s')) ∧
    (G.cutIf cut).IsGatedClosedShare (mergeBackAt G r cut' γ' m' cut γ m0) ∧
    PricesByMask G cut γ (mergeBackAt G r cut' γ' m' cut γ m0) ∧
    (∀ m : G.ProdFun, (G.cutIf cut).IsGatedClosedShare m →
      countScoreAt cut G γ (G.expectedCountsUnder (forgottenLaw r cut' γ' m')) m ≤
        countScoreAt cut G γ (G.expectedCountsUnder (forgottenLaw r cut' γ' m'))
          (mergeBackAt G r cut' γ' m' cut γ m0)) ∧
    ∀ m : G.ProdFun, (G.cutIf cut).IsGatedClosedShare m →
      (∀ R, ¬ 0 < G.ruleMass (G.expectedCountsUnder (forgottenLaw r cut' γ' m')) R →
        ∀ p : G.Production R, m R p = m0 R p) →
      countScoreAt cut G γ (G.expectedCountsUnder (forgottenLaw r cut' γ' m')) m =
        countScoreAt cut G γ (G.expectedCountsUnder (forgottenLaw r cut' γ' m'))
          (mergeBackAt G r cut' γ' m' cut γ m0) →
      m = mergeBackAt G r cut' γ' m' cut γ m0 := by
  exact ⟨(GrammarCoarsening.Refinement.forgotten_theory r hadm' cut' hm').1,
    (GrammarCoarsening.Refinement.forgotten_theory r hadm' cut' hm').2.1,
    (GrammarCoarsening.Refinement.forgotten_theory r hadm' cut' hm').2.2,
    (Skeleton.arm_mStep_theory hadm cut hm0 _
      (GrammarCoarsening.Refinement.forgotten_theory r hadm' cut' hm').1
      (GrammarCoarsening.Refinement.forgotten_theory r hadm' cut' hm').2.1).imp_right
      (And.imp_left fun h => ⟨_, h⟩)⟩

/-- **E-VI-35 (d), the closest pricing** (VI.35(d); either arm on each grammar).
The merge back is the closest pricing of `G` to the forgotten law:
`KL_s(μ ‖ P_{m^mb}) = min_m KL_s(μ ‖ P_m)`.

Reading: `KL_s` is `InformationTheory.discreteRelEntropy` on `Der(s)` (in `[0, ∞]`, as in
`countDivergence_eq_discreteRelEntropy_and_convexOn`); `P_m` is the law at `m` on the priced
skeleton (`repricedMeasureAt`); the minimum ranges over every gated closed share vector of `G`
(every share vector among them), and is attained at `m^mb`, itself one
(`forgottenLaw_mergeBackAt_theory`). -/
theorem mergeBack_closest {V V' : Type*} [Fintype V] [Fintype V'] [DecidableEq V]
    [DecidableEq V'] (G : Skeleton V) (s : V) (G' : Skeleton V') (s' : V')
    (r : GrammarCoarsening.Refinement G' s' G s) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (γ' : G'.ProdFun) (hadm' : G'.IsAdmissibleGrammar s' γ') (cut cut' : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (m' : G'.ProdFun) (hm' : (G'.cutIf cut').IsGatedClosedShare m') :
    ∀ m : G.ProdFun, (G.cutIf cut).IsGatedClosedShare m →
      InformationTheory.discreteRelEntropy (forgottenLaw r cut' γ' m')
          (repricedMeasureAt cut G γ (mergeBackAt G r cut' γ' m' cut γ m0) s) ≤
        InformationTheory.discreteRelEntropy (forgottenLaw r cut' γ' m')
          (repricedMeasureAt cut G γ m s) := by
  exact GrammarCoarsening.Refinement.mergeBack_closest r hadm hadm' cut cut' hm0 hm'

/-- **E-VI-35 (d)(i), exact when the copies agree** (VI.35(d)(i); either arm on each grammar). If
the copies `P♯_{m♯}` visits agree, the law of the merge back is the forgotten
law `μ` — nothing is lost — and the fit of the merge back on the data equals the fit of `m♯` on
the fibre data.

Reading: the visits are `treeLawVisitation` of the fine output `P♯ = (G'.cutIf cut').repricedOutput
γ' m'` from `s♯` (the visits of the law drawn on `G♯`, II.D4); "the copies it visits agree" is
`VisitedCopiesAgree` (copies of positive visit carry the same fibre totals; unvisited copies are
free). `μ`, `m^mb` as in `forgottenLaw_mergeBackAt_theory`; the fit is `emLikelihoodAt`. -/
theorem mergeBack_exact {V V' : Type*} [Fintype V] [Fintype V'] [DecidableEq V] [DecidableEq V']
    (G : Skeleton V) (s : V) (G' : Skeleton V') (s' : V')
    (r : GrammarCoarsening.Refinement G' s' G s) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (γ' : G'.ProdFun) (hadm' : G'.IsAdmissibleGrammar s' γ') (cut cut' : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (m' : G'.ProdFun) (hm' : (G'.cutIf cut').IsGatedClosedShare m')
    (hagree : VisitedCopiesAgree r ((G'.cutIf cut').repricedOutput γ' m')
      (G'.treeLawVisitation ((G'.cutIf cut').repricedOutput γ' m') s')) :
    repricedMeasureAt cut G γ (mergeBackAt G r cut' γ' m' cut γ m0) s = forgottenLaw r cut' γ' m' ∧
    ∀ d : G.ObservationData s,
      emLikelihoodAt cut G γ d (mergeBackAt G r cut' γ' m' cut γ m0) =
        emLikelihoodAt cut' G' γ' (r.fiberData d) m' := by
  exact GrammarCoarsening.Refinement.mergeBack_exact r hadm hadm' cut cut' hm0 hm' hagree

/-- **E-VI-35 (d)(ii), otherwise measured** (VI.35(d)(ii); either arm on each grammar). `0 ≤ KL_s(μ
‖ P_{m^mb}) ≤ 𝒮 := Σ_{R'} v♯_{s♯}(R')·KL(f_{R'} ‖ P_{m^mb}(·|φR'))`, the
spread of the copies, which is zero exactly when the visited copies agree.

Reading: `KL_s` as in `mergeBack_closest` (in `[0, ∞]`, so `0 ≤` is not a separate conjunct); `𝒮` is
`copySpread` of the fine output `P♯` at the visits `treeLawVisitation P♯ s♯`, against the output
`P_{m^mb}` of the merge back (row divergences `Σ_p klTerm`, which is `KL` for two proper rows); "the
visited copies agree" is `VisitedCopiesAgree`. The merge back can lower the fit:
`witness_splitMergeGrammar_mergeBack_fit_lt_of_complete`. -/
theorem mergeBack_spread {V V' : Type*} [Fintype V] [Fintype V'] [DecidableEq V]
    [DecidableEq V'] (G : Skeleton V) (s : V) (G' : Skeleton V') (s' : V')
    (r : GrammarCoarsening.Refinement G' s' G s) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (γ' : G'.ProdFun) (hadm' : G'.IsAdmissibleGrammar s' γ') (cut cut' : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (m' : G'.ProdFun) (hm' : (G'.cutIf cut').IsGatedClosedShare m') :
    InformationTheory.discreteRelEntropy (forgottenLaw r cut' γ' m')
        (repricedMeasureAt cut G γ (mergeBackAt G r cut' γ' m' cut γ m0) s) ≤
      copySpread r ((G'.cutIf cut').repricedOutput γ' m')
        (G'.treeLawVisitation ((G'.cutIf cut').repricedOutput γ' m') s')
        ((G.cutIf cut).repricedOutput γ (mergeBackAt G r cut' γ' m' cut γ m0)) ∧
    (copySpread r ((G'.cutIf cut').repricedOutput γ' m')
        (G'.treeLawVisitation ((G'.cutIf cut').repricedOutput γ' m') s')
        ((G.cutIf cut).repricedOutput γ (mergeBackAt G r cut' γ' m' cut γ m0)) = 0 ↔
      VisitedCopiesAgree r ((G'.cutIf cut').repricedOutput γ' m')
        (G'.treeLawVisitation ((G'.cutIf cut').repricedOutput γ' m') s')) := by
  exact GrammarCoarsening.Refinement.mergeBack_spread r hadm hadm' cut cut' hm0 hm'

/-- **E-VI-35 (d)(ii), what the spread measures** (VI.35(d)(ii); either arm on each grammar). There
is a fine law `Q♯` whose copies all forget to the row of `P_{m^mb}`, each splitting it over its
productions as `P♯_{m♯}` splits its own, such that the spread `𝒮` is `KL_{s♯}(P♯_{m♯} ‖ Q♯)`; and
`𝒮` is `KL_s(μ ‖ P_{m^mb})` plus the mean, over a derivation `τ` drawn from `μ`, of the divergence
between the laws of the copies given `τ` under `P♯_{m♯}` and under `Q♯`.

Reading: `Q♯` is a proper subcritical row assignment of `G♯`; "forgets to the row of `P_{m^mb}`" is
`fiberCount`, and the split is `Q♯(p'|R') = P_{m^mb}(p|φR')·P♯(p'|R')/f_{R'}(p)` at every `p'` over
a `p` with `f_{R'}(p) > 0`; the laws given `τ` are the conditional laws on the fibre `φ⁻¹(τ)`; the
sum over `τ` is in `[0, ∞]`. The bound of `mergeBack_spread` drops the second term. -/
theorem mergeBack_copySpread_eq {V V' : Type*} [Fintype V] [Fintype V'] [DecidableEq V]
    [DecidableEq V'] (G : Skeleton V) (s : V) (G' : Skeleton V') (s' : V')
    (r : GrammarCoarsening.Refinement G' s' G s) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (γ' : G'.ProdFun) (hadm' : G'.IsAdmissibleGrammar s' γ') (cut cut' : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (m' : G'.ProdFun) (hm' : (G'.cutIf cut').IsGatedClosedShare m') :
    ∃ Q' : G'.ProdFun, G'.IsProperLaw Q' ∧ G'.IsSubcriticalLaw Q' ∧
      (∀ R' (p : G.Production (r.vmap R')), r.fiberCount Q' R' p =
        (G.cutIf cut).repricedOutput γ (mergeBackAt G r cut' γ' m' cut γ m0) (r.vmap R') p) ∧
      (∀ R' (p' : G'.Production R'),
        0 < r.fiberCount ((G'.cutIf cut').repricedOutput γ' m') R' (r.emap R' p') →
        Q' R' p' =
          (G.cutIf cut).repricedOutput γ (mergeBackAt G r cut' γ' m' cut γ m0) (r.vmap R')
              (r.emap R' p') * (G'.cutIf cut').repricedOutput γ' m' R' p' /
            r.fiberCount ((G'.cutIf cut').repricedOutput γ' m') R' (r.emap R' p')) ∧
      copySpread r ((G'.cutIf cut').repricedOutput γ' m')
          (G'.treeLawVisitation ((G'.cutIf cut').repricedOutput γ' m') s')
          ((G.cutIf cut).repricedOutput γ (mergeBackAt G r cut' γ' m' cut γ m0)) =
        InformationTheory.discreteRelEntropy (repricedMeasureAt cut' G' γ' m' s')
          (G'.rowsMeasure Q' s') ∧
      copySpread r ((G'.cutIf cut').repricedOutput γ' m')
          (G'.treeLawVisitation ((G'.cutIf cut').repricedOutput γ' m') s')
          ((G.cutIf cut).repricedOutput γ (mergeBackAt G r cut' γ' m' cut γ m0)) =
        InformationTheory.discreteRelEntropy (forgottenLaw r cut' γ' m')
            (repricedMeasureAt cut G γ (mergeBackAt G r cut' γ' m' cut γ m0) s) +
          ∑' τ, forgottenLaw r cut' γ' m' {τ} *
            InformationTheory.discreteRelEntropy
              (ProbabilityTheory.cond (repricedMeasureAt cut' G' γ' m' s') (r.fiber τ))
              (ProbabilityTheory.cond (G'.rowsMeasure Q' s') (r.fiber τ)) := by
  exact GrammarCoarsening.Refinement.mergeBack_spread_eq r hadm hadm' cut cut' hm0 hm'

/-- **E-VI-35 (d)(iii), share mixtures** (VI.35(d)(iii); either arm on each grammar). Any share
mixture of the copies' rows of shares — each copy's row summed over the productions over each `p`
and rescaled to `n_R` — is a closed share vector of `G`, a share vector that prices safely when `m♯`
is a share vector (VI.15); when its support is productive it prices by its mask, its `KL_s(μ ‖ ·)`
is at least that of `m^mb`, and it is measured the same way: at most the spread of the copies
against its own output.

Reading: the mixture is `copyMixture` at weights `w` on the copies, nonnegative and summing to one
over the copies of every rule (`ruleFiber`); "safe by VI.15" is read as VI.15(a) reads it: a share
vector prices safely (`PricesSafely`), and a closed one prices by its mask when its support is
productive (`IsGatedClosedShare`). "Measured the same way" is the bound of `mergeBack_spread` with
the mixture's output in place of `P_{m^mb}`. Productive support is a hypothesis because a gated
closed `m♯` can give a mixture whose support is not productive
(`WholeCopyCutWitness.not_isGatedClosedShare_copyMixture`): on `s → ⟨A⟩`, `A → ⟨A⟩ | a` with `A`
copied into `A₀ → ⟨A₁⟩ | a` and `A₁ → ⟨A₁⟩ | a`, take `A₀` supported on `⟨A₁⟩` and `A₁` on `a`;
weight one on `A₀` gives `A` the shares `(2, 0)`, whose support is not productive. -/
theorem copyMixture_pricesByMask_le_copySpread {V V' : Type*} [Fintype V] [Fintype V'] [DecidableEq
    V]
    [DecidableEq V'] (G : Skeleton V) (s : V) (G' : Skeleton V') (s' : V')
    (r : GrammarCoarsening.Refinement G' s' G s) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (γ' : G'.ProdFun) (hadm' : G'.IsAdmissibleGrammar s' γ') (cut cut' : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (m' : G'.ProdFun) (hm' : (G'.cutIf cut').IsGatedClosedShare m')
    (w : V' → ℝ) (hw0 : ∀ R', 0 ≤ w R') (hw1 : ∀ R, ∑ R' ∈ r.ruleFiber R, w R' = 1) :
    (G.cutIf cut).IsClosedShare (copyMixture G r w m') ∧
    (G'.IsShareVector m' →
      G.IsShareVector (copyMixture G r w m') ∧ PricesSafely G cut γ (copyMixture G r w m')) ∧
    ((G.cutIf cut).IsGatedClosedShare (copyMixture G r w m') →
      PricesByMask G cut γ (copyMixture G r w m') ∧
      InformationTheory.discreteRelEntropy (forgottenLaw r cut' γ' m')
          (repricedMeasureAt cut G γ (mergeBackAt G r cut' γ' m' cut γ m0) s) ≤
        InformationTheory.discreteRelEntropy (forgottenLaw r cut' γ' m')
          (repricedMeasureAt cut G γ (copyMixture G r w m') s) ∧
      InformationTheory.discreteRelEntropy (forgottenLaw r cut' γ' m')
          (repricedMeasureAt cut G γ (copyMixture G r w m') s) ≤
        copySpread r ((G'.cutIf cut').repricedOutput γ' m')
          (G'.treeLawVisitation ((G'.cutIf cut').repricedOutput γ' m') s')
          ((G.cutIf cut).repricedOutput γ (copyMixture G r w m'))) := by
  exact ⟨(GrammarCoarsening.Refinement.copyMixture_theory r hadm hadm' cut cut' hm0 hm' hw0 hw1).1,
    (GrammarCoarsening.Refinement.copyMixture_theory r hadm hadm' cut cut' hm0 hm' hw0 hw1).2.1,
    fun hgc => ⟨⟨_, Skeleton.repricedOutput_pricing_of_isGatedClosedShare G hadm cut hgc⟩,
      (GrammarCoarsening.Refinement.copyMixture_theory r hadm hadm' cut cut' hm0 hm' hw0 hw1).2.2
        hgc⟩⟩

/-- **E-VI-35 (d)(iv), from the data** (VI.35(d)(iv); either arm on each grammar). For `m♯` fed by
the fibre data, VI.9(a)'s M-step at `q := φ_*` of the posterior of `m♯` given the fibre data is a
round on `G` from the posterior counts of the refinement: `q` is a probability law of finite mean
size whose expected counts are the fibre totals of the fine posterior counts (each production of `G`
counted as its copies' counts summed), and the M-step at `q` is a gated closed share vector of `G`
whose pricing is subcritical. Its fit can be below that of `m♯`:
`witness_splitMergeGrammar_mergeBack_fit_lt_of_complete`.

Reading: `q` is `forgottenPosterior`; the fine posterior counts are `emCounts` on `G♯` at the fibre
data; the M-step is `mStepAt` at `q` with base `m0`; "whose pricing is subcritical" is
`PricesByMask`. -/
theorem mStepAt_forgottenPosterior_pricesByMask {V V' : Type*} [Fintype V] [Fintype V'] [DecidableEq
    V] [DecidableEq V']
    (G : Skeleton V) (s : V) (G' : Skeleton V') (s' : V')
    (r : GrammarCoarsening.Refinement G' s' G s) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (γ' : G'.ProdFun) (hadm' : G'.IsAdmissibleGrammar s' γ') (cut cut' : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (d : G.ObservationData s) (m' : G'.ProdFun)
    (hfed : IsFedAt cut' G' γ' (r.fiberData d) m') :
    IsProbabilityMeasure (forgottenPosterior r cut' γ' d m') ∧
    G.HasFiniteMeanSize (forgottenPosterior r cut' γ' d m') ∧
    G.expectedCountsUnder (forgottenPosterior r cut' γ' d m') =
      r.prodFiberTotal (emCounts cut' G' γ' (r.fiberData d) m') ∧
    (G.cutIf cut).IsGatedClosedShare (mStepAt cut G γ m0 (forgottenPosterior r cut' γ' d m')) ∧
    PricesByMask G cut γ (mStepAt cut G γ m0 (forgottenPosterior r cut' γ' d m')) := by
  exact ⟨(GrammarCoarsening.Refinement.forgottenPosterior_theory r hadm' cut' d hfed).1,
    (GrammarCoarsening.Refinement.forgottenPosterior_theory r hadm' cut' d hfed).2.1,
    (GrammarCoarsening.Refinement.forgottenPosterior_theory r hadm' cut' d hfed).2.2,
    (Skeleton.arm_mStep_theory hadm cut hm0 _
      (GrammarCoarsening.Refinement.forgottenPosterior_theory r hadm' cut' d hfed).1
      (GrammarCoarsening.Refinement.forgottenPosterior_theory r hadm' cut' d hfed).2.1).1,
    ⟨_, (Skeleton.arm_mStep_theory hadm cut hm0 _
      (GrammarCoarsening.Refinement.forgottenPosterior_theory r hadm' cut' d hfed).1
      (GrammarCoarsening.Refinement.forgottenPosterior_theory r hadm' cut' d hfed).2.1).2.1⟩⟩

/-- **E-VI-35 (d)(iv), forgetting commutes with the posterior** (VI.35(d)(iv)). Along a refinement,
the law obtained by forgetting the posterior mixture of a law `ν` given the fibre data is the
posterior mixture, given the data, of the law obtained by forgetting `ν`.

Reading: the forgotten law is the push-forward `Measure.map r.forgetDerivation`; `ν` is any measure
on the annotated derivations. -/
theorem map_posteriorMix_fiberData {V V' : Type*} [Fintype V] [Fintype V'] {G : Skeleton V}
    {G' : Skeleton V'} {s : V} {s' : V'} (r : GrammarCoarsening.Refinement G' s' G s)
    (d : G.ObservationData s)
    (ν : Measure (G'.Derivation s')) :
    ((r.fiberData d).posteriorMix ν).map r.forgetDerivation =
      d.posteriorMix (ν.map r.forgetDerivation) := by
  exact GrammarCoarsening.Refinement.map_posteriorMix_fiberData r d ν

/-- **E-VI-35 (d)(iv), the fit on the fibre data** (VI.35(d)(iv)). Along a refinement, the observed
likelihood of a law on the fibre data is that of the forgotten law on the data.

Reading: as in `map_posteriorMix_fiberData`. So the fit of the refinement is the fit of its
forgotten law, which the round on `G` need not keep:
`witness_splitMergeGrammar_mergeBack_fit_lt_of_complete`. -/
theorem observationLikelihood_fiberData {V V' : Type*} [Fintype V] [Fintype V'] {G : Skeleton V}
    {G' : Skeleton V'} {s : V} {s' : V'} (r : GrammarCoarsening.Refinement G' s' G s)
    (d : G.ObservationData s)
    (ν : Measure (G'.Derivation s')) :
    (r.fiberData d).observationLikelihood ν =
      d.observationLikelihood (ν.map r.forgetDerivation) := by
  exact GrammarCoarsening.Refinement.observationLikelihood_fiberData r d ν

/-- **Witness skeleton** of VI.35(e) on `Bool` (`false` is the start `s`, `true` is `A`):
`s → ⟨A⟩⟨A⟩` (one production, `()`), `A → a | a′` (productions `false` is `a`, `true` is `a′`, both
terminal). -/
def splitMergeGrammar : Skeleton Bool where
  Production b := Bool.rec (motive := fun _ => Type) Unit Bool b
  eFin b := Bool.rec (motive := fun b => Fintype (Bool.rec (motive := fun _ => Type) Unit Bool b))
    (inferInstanceAs (Fintype Unit)) (inferInstanceAs (Fintype Bool)) b
  nonempty R := by cases R <;> infer_instance
  mult b _ c := Bool.rec (motive := fun _ => ℕ) (Bool.rec (motive := fun _ => ℕ) 0 2 c) 0 b
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The value sets of the witness annotation: one value at `s`, two at `A` (`false` is the value
`1`, `true` the value `2`). -/
abbrev splitMergeValues (b : Bool) : Type := Bool.rec (motive := fun _ => Type) Unit Bool b

/-- The witness value sets are finite. -/
instance splitMergeValuesFintype : ∀ b, Fintype (splitMergeValues b) := fun b =>
  Bool.rec (motive := fun b => Fintype (splitMergeValues b))
    (inferInstanceAs (Fintype Unit)) (inferInstanceAs (Fintype Bool)) b

/-- The witness value sets have decidable equality. -/
instance splitMergeValuesDecEq : ∀ b, DecidableEq (splitMergeValues b) := fun b =>
  Bool.rec (motive := fun b => DecidableEq (splitMergeValues b))
    (inferInstanceAs (DecidableEq Unit)) (inferInstanceAs (DecidableEq Bool)) b

/-- The witness value sets are nonempty. -/
instance splitMergeValuesNonempty : ∀ b, Nonempty (splitMergeValues b) := fun b =>
  Bool.rec (motive := fun b => Nonempty (splitMergeValues b))
    (inferInstanceAs (Nonempty Unit)) (inferInstanceAs (Nonempty Bool)) b

/-- The start carries a single value. -/
instance splitMergeValuesSubsingleton : Subsingleton (splitMergeValues false) :=
  inferInstanceAs (Subsingleton Unit)

/-- The annotated witness grammar `G♯`: `s → ⟨A₁⟩⟨A₁⟩ | ⟨A₁⟩⟨A₂⟩ | ⟨A₂⟩⟨A₁⟩ | ⟨A₂⟩⟨A₂⟩`,
`A_j → a | a′` (`ReplicatingDuplication.replicateGraph`). -/
abbrev splitMergeFine : Skeleton (Σ b : Bool, splitMergeValues b) :=
  ReplicatingDuplication.replicateGraph splitMergeGrammar splitMergeValues

/-- The witness refinement: the annotation by values with its single start value
(`ReplicatingAnnotation.eraseRefinement`). -/
noncomputable abbrev splitMergeRefinement :
    GrammarCoarsening.Refinement splitMergeFine ⟨false, ()⟩ splitMergeGrammar false :=
  ReplicatingAnnotation.eraseRefinement splitMergeGrammar splitMergeValues false ()

/-- The witness law of `G♯`: at `s`, `2/5` on the two productions whose children carry the same
value and `1/10` on the two others; at `A_j`, `9/10` on the production `a` (`A₁`) or `a′` (`A₂`)
matching the value and `1/10` on the other. -/
noncomputable def splitMergeFineRows : splitMergeFine.ProdFun := fun x e =>
  match x, e with
  | ⟨false, _⟩, e =>
    if e.2 ⟨true, ⟨0, Nat.zero_lt_two⟩⟩ = e.2 ⟨true, ⟨1, Nat.one_lt_two⟩⟩ then 2 / 5 else 1 / 10
  | ⟨true, v⟩, e => if (show Bool from e.1) = (show Bool from v) then 9 / 10 else 1 / 10

/-- The witness derivation `A → x` (`x = false` is `a`, `true` is `a′`). -/
def splitMergeLeaf (x : Bool) : splitMergeGrammar.Derivation true :=
  .node (show splitMergeGrammar.Production true from x) fun _ k => k.elim0

/-- The witness derivation `s → ⟨A⟩⟨A⟩` whose first `A` derives `x` and second `A` derives `y`. -/
def splitMergeTree (x y : Bool) : splitMergeGrammar.Derivation false :=
  .node (show splitMergeGrammar.Production false from ()) fun c =>
    Bool.rec (motive := fun c => Fin (splitMergeGrammar.mult false () c)
        → splitMergeGrammar.Derivation c)
      (fun k => k.elim0) (fun k => splitMergeLeaf (if k.val = 0 then x else y)) c

/-- **E-VI-35 (e), witness: copies that disagree forget to no pricing** (VI.35(e)).
`G`: `s → ⟨A⟩⟨A⟩`, `A → a | a′`; `G♯` gives `A` the values `{1, 2}`. The witness law of `G♯` —
`(2/5, 1/10, 1/10, 2/5)` at `s`, `(9/10, 1/10)` at `A₁`, `(1/10, 9/10)` at `A₂` — is proper,
strictly positive and subcritical, and is the output of a share vector at every positive charge,
on either arm. At any such share vector the forgotten law gives `(a,a), (a,a′), (a′,a), (a′,a′)`
the masses `173/500, 77/500, 77/500, 173/500`. Every pricing of `G` gives
`P(a,a)·P(a′,a′) = P(a,a′)·P(a′,a)`, and `173² ≠ 77²`: no gated closed share vector of `G` at any
positive charge, on either arm, prices the forgotten law. The merge back gives `A` the output
`(1/2, 1/2)`; `KL_s(μ ‖ P_{m^mb}) ≈ 0.0757` and `𝒮 = 2(0.9 ln 1.8 + 0.1 ln 0.2) ≈ 0.736`.

Reading: `splitMergeGrammar`, `splitMergeFine`, `splitMergeRefinement`,
`splitMergeFineRows`; the four derivations are `splitMergeTree x y` (`false` is `a`); the
forgotten law is `forgottenLaw` at a share vector whose output (`repricedOutput`) is the witness
law; the visits are `treeLawVisitation` of the witness law. `≈ 0.0757` is read as the bracket
`(0.075, 0.076)` and `≈ 0.736` as `(0.73, 0.74)`, in `ℝ≥0∞`; `𝒮 ≥ KL_s` follows. The identity
`173² ≠ 77²` is the reason the products differ and is not a separate conjunct. -/
theorem witness_splitMergeGrammar_repricedMeasureAt_ne_forgottenLaw :
    splitMergeFine.IsProperLaw splitMergeFineRows ∧
    splitMergeFine.IsPositiveLaw splitMergeFineRows ∧
    splitMergeFine.IsSubcriticalLaw splitMergeFineRows ∧
    (∀ (cut' : Bool) (γ' : splitMergeFine.ProdFun), splitMergeFine.IsPositiveCharge γ' →
      ∃ m' : splitMergeFine.ProdFun, splitMergeFine.IsShareVector m' ∧
        (splitMergeFine.cutIf cut').repricedOutput γ' m' = splitMergeFineRows) ∧
    ∀ (cut' : Bool) (γ' m' : splitMergeFine.ProdFun), splitMergeFine.IsPositiveCharge γ' →
      splitMergeFine.IsShareVector m' →
      (splitMergeFine.cutIf cut').repricedOutput γ' m' = splitMergeFineRows →
      (∀ x y : Bool, forgottenLaw splitMergeRefinement cut' γ' m' {splitMergeTree x y} =
        ENNReal.ofReal (if x = y then 173 / 500 else 77 / 500)) ∧
      (∀ (cut : Bool) (γ m : splitMergeGrammar.ProdFun), splitMergeGrammar.IsPositiveCharge γ →
        (splitMergeGrammar.cutIf cut).IsGatedClosedShare m →
        repricedMeasureAt cut splitMergeGrammar γ m false {splitMergeTree false false} *
            repricedMeasureAt cut splitMergeGrammar γ m false {splitMergeTree true true} =
          repricedMeasureAt cut splitMergeGrammar γ m false {splitMergeTree false true} *
            repricedMeasureAt cut splitMergeGrammar γ m false {splitMergeTree true false} ∧
        repricedMeasureAt cut splitMergeGrammar γ m false ≠
          forgottenLaw splitMergeRefinement cut' γ' m') ∧
      ∀ (cut : Bool) (γ m0 : splitMergeGrammar.ProdFun), splitMergeGrammar.IsPositiveCharge γ →
        splitMergeGrammar.IsShareVector m0 →
        (splitMergeGrammar.cutIf cut).repricedOutput γ
            (mergeBackAt splitMergeGrammar splitMergeRefinement cut' γ' m' cut γ m0) true =
          (fun _ => 1 / 2) ∧
        ENNReal.ofReal (75 / 1000) <
          InformationTheory.discreteRelEntropy (forgottenLaw splitMergeRefinement cut' γ' m')
            (repricedMeasureAt cut splitMergeGrammar γ
              (mergeBackAt splitMergeGrammar splitMergeRefinement cut' γ' m' cut γ m0) false) ∧
        InformationTheory.discreteRelEntropy (forgottenLaw splitMergeRefinement cut' γ' m')
            (repricedMeasureAt cut splitMergeGrammar γ
              (mergeBackAt splitMergeGrammar splitMergeRefinement cut' γ' m' cut γ m0) false) <
          ENNReal.ofReal (76 / 1000) ∧
        ENNReal.ofReal (73 / 100) <
          copySpread splitMergeRefinement splitMergeFineRows
            (splitMergeFine.treeLawVisitation splitMergeFineRows ⟨false, ()⟩)
            ((splitMergeGrammar.cutIf cut).repricedOutput γ
              (mergeBackAt splitMergeGrammar splitMergeRefinement cut' γ' m' cut γ m0)) ∧
        copySpread splitMergeRefinement splitMergeFineRows
            (splitMergeFine.treeLawVisitation splitMergeFineRows ⟨false, ()⟩)
            ((splitMergeGrammar.cutIf cut).repricedOutput γ
              (mergeBackAt splitMergeGrammar splitMergeRefinement cut' γ' m' cut γ m0)) <
          ENNReal.ofReal (74 / 100) := by
  exact SplitMergeWitness.split_merge_witness

/-- **E-VI-35 (e), witness: the two values** (VI.35(e)). On the grammars of
`witness_splitMergeGrammar_repricedMeasureAt_ne_forgottenLaw` and at the same share vectors,
`KL_s(μ ‖ P_{m^mb}) = (173/250) ln(173/125) + (77/250) ln(77/125)` and
`𝒮 = 2(0.9 ln 1.8 + 0.1 ln 0.2)`.

Reading: `𝒮` is `copySpread` at the fine rows `splitMergeFineRows` and their visits, against the
output of the merge back; its value is written `(9/5) ln(9/5) + (1/5) ln(1/5)`. -/
theorem witness_splitMergeGrammar_mergeBack_values (cut cut' : Bool)
    (γ' m' : splitMergeFine.ProdFun) (hγ' : splitMergeFine.IsPositiveCharge γ')
    (hm' : splitMergeFine.IsShareVector m')
    (hout : (splitMergeFine.cutIf cut').repricedOutput γ' m' = splitMergeFineRows)
    (γ m0 : splitMergeGrammar.ProdFun) (hγ : splitMergeGrammar.IsPositiveCharge γ)
    (hm0 : splitMergeGrammar.IsShareVector m0) :
    InformationTheory.discreteRelEntropy (forgottenLaw splitMergeRefinement cut' γ' m')
        (repricedMeasureAt cut splitMergeGrammar γ
          (mergeBackAt splitMergeGrammar splitMergeRefinement cut' γ' m' cut γ m0) false) =
      ENNReal.ofReal (173 / 250 * Real.log (173 / 125) + 77 / 250 * Real.log (77 / 125)) ∧
    copySpread splitMergeRefinement splitMergeFineRows
        (splitMergeFine.treeLawVisitation splitMergeFineRows ⟨false, ()⟩)
        ((splitMergeGrammar.cutIf cut).repricedOutput γ
          (mergeBackAt splitMergeGrammar splitMergeRefinement cut' γ' m' cut γ m0)) =
      ENNReal.ofReal (9 / 5 * Real.log (9 / 5) + 1 / 5 * Real.log (1 / 5)) := by
  exact ⟨SplitMergeWitness.discreteRelEntropy_mergeBack cut' hγ' hm' hout cut hγ hm0,
    SplitMergeWitness.spread_mergeBack cut' hγ' hm' hout cut hγ hm0⟩

open SplitMergeWitness in
/-- **E-VI-35 (e), witness: the merge back lowers the fit on derivations seen exactly** (VI.35(e),
with VI.35(d)(iv)). On the grammars of
`witness_splitMergeGrammar_repricedMeasureAt_ne_forgottenLaw`, let the output of a share vector `m♯`
of the annotated grammar be the witness law, and let the four derivations from `s` be observed
exactly, with weight `173/500` where the children agree and `77/500` where they differ. At every
positive charge of the coarse grammar, on either arm and at every base share vector, the round on
the coarse grammar at the forgotten posterior has the fit `1/4`, strictly below the fit of `m♯` on
the fibre data.

Reading: `tree x y` is the derivation whose children apply `x` and `y`; the output of `m♯` is a
hypothesis, and that EM on the annotated grammar reaches such an `m♯` is not stated. -/
theorem witness_splitMergeGrammar_mergeBack_fit_lt_of_complete (cut cut' : Bool)
    {γ' : splitMergeFine.ProdFun}
    (hγ' : splitMergeFine.IsPositiveCharge γ') {m' : splitMergeFine.ProdFun}
    (hm' : splitMergeFine.IsShareVector m')
    (hout : (splitMergeFine.cutIf cut').repricedOutput γ' m' = splitMergeFineRows)
    {γ : splitMergeGrammar.ProdFun}
    (hγ : splitMergeGrammar.IsPositiveCharge γ) {m0 : splitMergeGrammar.ProdFun}
    (hm0 : splitMergeGrammar.IsShareVector m0)
    (d : splitMergeGrammar.ObservationData false) (e : Fin d.size ≃ Bool × Bool)
    (hobs : ∀ i, (d.obs i).carrier = {tree (e i).1 (e i).2})
    (hw : ∀ i, d.weight i = if (e i).1 = (e i).2 then 173 / 500 else 77 / 500) :
    let q := ((splitMergeRefinement.fiberData d).posteriorMix (bif cut' then
      splitMergeFine.cutRepricedMeasure γ' m' ⟨false, ()⟩
        else splitMergeFine.repricedMeasure γ' m' ⟨false, ()⟩)).map
          splitMergeRefinement.forgetDerivation
    let mb := bif cut then splitMergeGrammar.cutMStep γ m0 q else splitMergeGrammar.mStep γ m0 q
    (bif cut then splitMergeGrammar.cutEmLikelihood γ d mb else splitMergeGrammar.emLikelihood γ d
    mb) = 1 / 4 ∧
      1 / 4 < bif cut' then splitMergeFine.cutEmLikelihood γ' (splitMergeRefinement.fiberData d) m'
        else splitMergeFine.emLikelihood γ' (splitMergeRefinement.fiberData d) m' := by
  exact SplitMergeWitness.mergeBack_fit_lt_of_complete cut cut' hγ' hm' hout hγ hm0 d e hobs hw

open SplitMergeWitness in
/-- **E-VI-35 (e), witness: the merge back can have the lowest fit of all** (VI.35(e), with
VI.35(d)(iv)). In the setting of `witness_splitMergeGrammar_mergeBack_fit_lt_of_complete`, let every
observation be "the children agree". The fit of `m♯` on the fibre data is `173/250`. The round on
the coarse grammar at the forgotten posterior gives `A` the output `(1/2, 1/2)` and has the fit
`1/2`; every gated closed share vector of the coarse grammar has a fit of at least `1/2`, with
equality only when its output at `A` is `(1/2, 1/2)`.

Reading: as there. -/
theorem witness_splitMergeGrammar_mergeBack_fit_lt_of_agree (cut cut' : Bool)
    {γ' : splitMergeFine.ProdFun}
    (hγ' : splitMergeFine.IsPositiveCharge γ') {m' : splitMergeFine.ProdFun}
    (hm' : splitMergeFine.IsShareVector m')
    (hout : (splitMergeFine.cutIf cut').repricedOutput γ' m' = splitMergeFineRows)
    {γ : splitMergeGrammar.ProdFun}
    (hγ : splitMergeGrammar.IsPositiveCharge γ) {m0 : splitMergeGrammar.ProdFun}
    (hm0 : splitMergeGrammar.IsShareVector m0)
    (d : splitMergeGrammar.ObservationData false)
    (hobs : ∀ i, (d.obs i).carrier = {tree false false, tree true true}) :
    let q := ((splitMergeRefinement.fiberData d).posteriorMix (bif cut' then
      splitMergeFine.cutRepricedMeasure γ' m' ⟨false, ()⟩
        else splitMergeFine.repricedMeasure γ' m' ⟨false, ()⟩)).map
          splitMergeRefinement.forgetDerivation
    let mb := bif cut then splitMergeGrammar.cutMStep γ m0 q else splitMergeGrammar.mStep γ m0 q
    (bif cut' then splitMergeFine.cutEmLikelihood γ' (splitMergeRefinement.fiberData d) m'
        else splitMergeFine.emLikelihood γ' (splitMergeRefinement.fiberData d) m') = 173 / 250 ∧
      (∀ x : Bool, (splitMergeGrammar.cutIf cut).repricedOutput γ mb true x = 1 / 2) ∧
      (bif cut then splitMergeGrammar.cutEmLikelihood γ d mb else splitMergeGrammar.emLikelihood γ d
        mb) = 1 / 2 ∧
      ∀ m : splitMergeGrammar.ProdFun, (splitMergeGrammar.cutIf cut).IsGatedClosedShare m →
        1 / 2 ≤ (bif cut then splitMergeGrammar.cutEmLikelihood γ d m else
          splitMergeGrammar.emLikelihood γ d m) ∧
        ((bif cut then splitMergeGrammar.cutEmLikelihood γ d m else splitMergeGrammar.emLikelihood γ
          d m) = 1 / 2 →
          ∀ x : Bool, (splitMergeGrammar.cutIf cut).repricedOutput γ m true x = 1 / 2) := by
  exact SplitMergeWitness.mergeBack_fit_lt_of_agree cut cut' hγ' hm' hout hγ hm0 d hobs

/-- **E-VI-35 (f), the split–merge row: exact on derivations** (VI.35(f)). Along every
refinement, forgetting is exact on derivations: every annotated derivation
forgets to one derivation of `G` (forgetting is a map), every derivation of `G` has a nonempty
fibre, and distinct derivations have disjoint fibres.

Reading: the rest of VI.35(f) reads its other clauses along forgetting and is not restated: EM on
the fibre observations from the refined shares is `refinement_le_arm_emLikelihood_emIterate` with
`refinedShares_theory`; that forgetting is exact on the pricing when the copies agree is
`mergeBack_exact`; otherwise the merge back or a share mixture, whose loss is measured, is
`forgottenLaw_mergeBackAt_theory`, `mergeBack_closest`, `mergeBack_spread`,
`copyMixture_pricesByMask_le_copySpread`. Annotating by values is the instance
`ReplicatingAnnotation.eraseRefinement`; forgetting only some values is any other refinement, and
every clause above is stated for every refinement. -/
theorem forgetDerivation_surjective_fiber_disjoint {V V' : Type*} [Fintype V] [Fintype V'] (G :
    Skeleton V) (s : V)
    (G' : Skeleton V') (s' : V') (r : GrammarCoarsening.Refinement G' s' G s) :
    Function.Surjective r.forgetDerivation ∧ (∀ τ : G.Derivation s, (r.fiber τ).Nonempty) ∧
      ∀ τ₁ τ₂ : G.Derivation s, τ₁ ≠ τ₂ → Disjoint (r.fiber τ₁) (r.fiber τ₂) := by
  exact ⟨r.forgetDerivation_surjective, r.fiber_nonempty, fun _ _ h => r.fiber_disjoint h⟩

/-! ### VI.35(g) — partial forgetting -/

section PartialForgetting

open ReplicatingDuplication ReplicatingAnnotation

/-- The annotation `G♯♯` of the annotation `G♯ := replicateGraph G Φ` by second values `Ψ` on its
rules `⟨R, a⟩` (the set of second values may depend on the first value): the rules of `G♯♯` are
`⟨⟨R, a⟩, b⟩` (`ReplicatingDuplication.replicateGraph` applied twice). -/
abbrev secondAnnotation {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (Φ : V → Type)
    [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] (Ψ : (Σ R, Φ R) → Type)
    [∀ x, Fintype (Ψ x)] [∀ x, DecidableEq (Ψ x)] [∀ x, Nonempty (Ψ x)] :
    Skeleton (Σ x : (Σ R, Φ R), Ψ x) :=
  replicateGraph (replicateGraph G Φ) Ψ

/-- The forgetting of the second values as a refinement of `G♯ := replicateGraph G Φ` with start
`⟨s, a⟩`, when the second value set at the start copy is a singleton `{b}`: the annotation
refinement of `G♯` by `Ψ` (`ReplicatingAnnotation.eraseRefinement`, whose coarsening is
`eraseCoarsening`: rule map `⟨⟨R, a⟩, b⟩ ↦ ⟨R, a⟩`, production map forgetting the second values
of the children). -/
noncomputable abbrev secondForgetting {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    (Ψ : (Σ R, Φ R) → Type) [∀ x, Fintype (Ψ x)] [∀ x, DecidableEq (Ψ x)] [∀ x, Nonempty (Ψ x)]
    (s : V) (a : Φ s)
    (b : Ψ ⟨s, a⟩) [Subsingleton (Ψ ⟨s, a⟩)] :
    GrammarCoarsening.Refinement (secondAnnotation G Φ Ψ) ⟨⟨s, a⟩, b⟩ (replicateGraph G Φ)
      ⟨s, a⟩ :=
  eraseRefinement (replicateGraph G Φ) Ψ ⟨s, a⟩ b

/-- **E-VI-35 (g), partial forgetting is a refinement** (VI.35(g)). Let `G♯` be the
annotation of `G` by values `Φ` and `G♯♯` the annotation of `G♯` by second values `Ψ` on its rules
`⟨R, a⟩`. When the second value set at the start copy `⟨s, a⟩` is a singleton `{b}`, the
forgetting of the second values is a refinement of `G♯` with start `⟨s, a⟩` (VI.D18): onto on the
rules and on the productions of every rule, and the only rule of `G♯♯` over `⟨s, a⟩` is
`⟨⟨s, a⟩, b⟩`.

Reading: the forgetting of the second values is the library value-erasing coarsening
`eraseCoarsening (replicateGraph G Φ) Ψ` (rule map `Sigma.fst`; the reference bijection respecting
the rule map is its `Coarsening` structure); the refinement it carries is `secondForgetting`
(`eraseRefinement`), used by the other (g) statements. `G♯♯` is the iterated annotation, the
annotation of `G♯`. The start value set of
`G♯` itself need not be a singleton: only the second value set at `⟨s, a⟩` matters. -/
theorem surjective_eraseCoarsening_vmap_emap {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    (a : Φ s)
    (Ψ : (Σ R, Φ R) → Type) [∀ x, Fintype (Ψ x)] [∀ x, DecidableEq (Ψ x)] [∀ x, Nonempty (Ψ x)]
    (b : Ψ ⟨s, a⟩) [Subsingleton (Ψ ⟨s, a⟩)] :
    Function.Surjective (eraseCoarsening (replicateGraph G Φ) Ψ).vmap ∧
    (∀ x, Function.Surjective ((eraseCoarsening (replicateGraph G Φ) Ψ).emap x)) ∧
    ∀ x, (eraseCoarsening (replicateGraph G Φ) Ψ).vmap x = ⟨s, a⟩ ↔ x = ⟨⟨s, a⟩, b⟩ := by
  exact ⟨(eraseRefinement (replicateGraph G Φ) Ψ ⟨s, a⟩ b).vmap_surjective,
    (eraseRefinement (replicateGraph G Φ) Ψ ⟨s, a⟩ b).emap_surjective,
    (eraseRefinement (replicateGraph G Φ) Ψ ⟨s, a⟩ b).vmap_eq_start_iff⟩

/-- **E-VI-D18, forgetting only some of the values is a refinement** (VI.D18, "giving every node a
value from a finite set per rule with the start's set a singleton … are refinements, as is
forgetting only some of the values"). Give every node of a derivation of `G` a value from a finite
set `Φ R` per rule, the start's set a singleton `{j}`, and keep of the value at `R` its image
`π_R` in `Ψ R`, every `π_R` onto. The annotation of `G` by `Φ` refines the annotation of `G` by `Ψ`:
the copy `(R, i)` goes to `(R, π_R(i))`, the production `(p, c)` to `(p, π ∘ c)`, and a derivation
and its image forget to the same derivation of `G`.

Reading: the annotations are `replicateGraph G Φ` and `replicateGraph G Ψ`, with starts `⟨s, j⟩` and
`⟨s, π_s(j)⟩`; a refinement is `GrammarCoarsening.Refinement`; forgetting all values is
`eraseValues`. Some coordinates of the values are forgotten when `Φ R` is a product and `π_R` a
projection; the values at some rules only are forgotten when `Ψ R` has one element there and `π_R`
is the identity elsewhere. `surjective_eraseCoarsening_vmap_emap` is the case of a second
annotation, forgotten whole. -/
theorem exists_refinement_mapValues {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    {Φ Ψ : V → Type} [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    [∀ R, Fintype (Ψ R)] [∀ R, DecidableEq (Ψ R)] [∀ R, Nonempty (Ψ R)]
    (π : ∀ R, Φ R → Ψ R) (hπ : ∀ R, Function.Surjective (π R)) (s : V) (j : Φ s)
    [Subsingleton (Φ s)] :
    ∃ φ : GrammarCoarsening.Refinement (replicateGraph G Φ) ⟨s, j⟩ (replicateGraph G Ψ) ⟨s, π s j⟩,
      (∀ (x : Σ R, Φ R) (e : (replicateGraph G Φ).Production x),
        (⟨φ.vmap x, φ.emap x e⟩ : Σ y, (replicateGraph G Ψ).Production y) =
          ⟨⟨x.1, π x.1 x.2⟩, ⟨e.1, fun o => π o.1 (e.2 o)⟩⟩) ∧
      ∀ u : (replicateGraph G Φ).Derivation ⟨s, j⟩,
        eraseValues (φ.forgetDerivation u) = eraseValues u := by
  exact ReplicatingAnnotation.exists_refinement_mapValues G π hπ s j

/-- **E-VI-35 (g), partial forgetting erases the second values** (VI.35(g)). The
forgetting of derivations along the refinement of `surjective_eraseCoarsening_vmap_emap` erases the
second values: every derivation of `G♯♯` from `⟨⟨s, a⟩, b⟩` forgets to the derivation of `G♯` from
`⟨s, a⟩` of the same shape carrying the first values only.

Reading: forgetting is `Refinement.forgetDerivation` of `secondForgetting`; erasing the second
values is `ReplicatingAnnotation.eraseValues`. -/
theorem secondForgetting_forgetDerivation_eq_eraseValues {V : Type} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    (a : Φ s)
    (Ψ : (Σ R, Φ R) → Type) [∀ x, Fintype (Ψ x)] [∀ x, DecidableEq (Ψ x)] [∀ x, Nonempty (Ψ x)]
    (b : Ψ ⟨s, a⟩) [Subsingleton (Ψ ⟨s, a⟩)] :
    ∀ u : (secondAnnotation G Φ Ψ).Derivation ⟨⟨s, a⟩, b⟩,
      (secondForgetting G Φ Ψ s a b).forgetDerivation u = eraseValues u := by
  exact fun u => eraseRefinement_forgetDerivation (replicateGraph G Φ) Ψ ⟨s, a⟩ b u

/-- **E-VI-35 (g), the two-step forgetting is the forgetting of both values** (VI.35(g)). Composed
with `G♯`'s forgetting, the forgetting of the second values is the forgetting of
both values at once: the composite coarsening of `G♯♯` onto `G` forgets a derivation from the
start `⟨⟨s, a⟩, b⟩` to what the refinement's forgetting followed by `G♯`'s forgetting gives, and at
every rule of `G♯♯` it erases both values of every node in one pass.

Reading: `G♯`'s forgetting is the coarsening `eraseCoarsening G Φ` (a refinement only when `Φ s` is
a singleton, which is not required here); the composite is `Coarsening.comp` of the refinement's
coarsening and `eraseCoarsening G Φ`, whose `forget` relabels every node `⟨⟨R, a⟩, b⟩` to `R` in one
pass ("the forgetting of the pair"); erasing both values is `eraseValues` applied twice. -/
theorem secondForgetting_comp_forget_eq_eraseValues {V : Type} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    (a : Φ s) (Ψ : (Σ R, Φ R) → Type) [∀ x, Fintype (Ψ x)] [∀ x, DecidableEq (Ψ x)]
    [∀ x, Nonempty (Ψ x)] (b : Ψ ⟨s, a⟩) [Subsingleton (Ψ ⟨s, a⟩)] :
    (∀ u : (secondAnnotation G Φ Ψ).Derivation ⟨⟨s, a⟩, b⟩,
      ((secondForgetting G Φ Ψ s a b).toCoarsening.comp (eraseCoarsening G Φ)).forget
          ⟨⟨s, a⟩, b⟩ u =
        (eraseCoarsening G Φ).forget ⟨s, a⟩ ((secondForgetting G Φ Ψ s a b).forgetDerivation u)) ∧
    ∀ (x : Σ y : (Σ R, Φ R), Ψ y) (u : (secondAnnotation G Φ Ψ).Derivation x),
      ((secondForgetting G Φ Ψ s a b).toCoarsening.comp (eraseCoarsening G Φ)).forget x u =
        eraseValues (eraseValues u) := by
  exact ⟨fun u => GrammarCoarsening.Coarsening.forget_comp _ _ _ u,
    forget_comp_eraseCoarsening G Φ Ψ⟩

/-- **E-VI-35 (g), clause (a) along partial forgetting** (VI.35(g) with VI.35(a); either arm of
`G♯♯` by clause (C)). With `G♯` as the base and the forgetting of the second values
as the refinement: if the pricing output `P♯♯` of a gated closed share vector of `G♯♯` has copies
that agree, with forgotten rows `f`, then `f` is a proper subcritical law of `G♯` and forgetting the
second values carries the law of `P♯♯` from `⟨⟨s, a⟩, b⟩` onto the law of the rows `f` from
`⟨s, a⟩`.

Reading: `forgetRows_repricedOutput_law` at `G := replicateGraph G Φ`, `s := ⟨s, a⟩`, `G' :=
secondAnnotation G Φ Ψ`, `s' := ⟨⟨s, a⟩, b⟩`, `r := secondForgetting G Φ Ψ s a b`; every reading of
`forgetRows_repricedOutput_law` carries. The admissibility of `G♯♯` is the hypothesis of
`forgetRows_repricedOutput_law`. -/
theorem forgetRows_repricedOutput_law_secondForgetting {V : Type} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    (a : Φ s)
    (Ψ : (Σ R, Φ R) → Type) [∀ x, Fintype (Ψ x)] [∀ x, DecidableEq (Ψ x)] [∀ x, Nonempty (Ψ x)]
    (b : Ψ ⟨s, a⟩) [Subsingleton (Ψ ⟨s, a⟩)] (γ' : (secondAnnotation G Φ Ψ).ProdFun)
    (hadm' : (secondAnnotation G Φ Ψ).IsAdmissibleGrammar ⟨⟨s, a⟩, b⟩ γ') (cut' : Bool)
    (m' : (secondAnnotation G Φ Ψ).ProdFun)
    (hm' : ((secondAnnotation G Φ Ψ).cutIf cut').IsGatedClosedShare m')
    (hagree : ∀ R, (secondForgetting G Φ Ψ s a b).AgreesAt
      ((secondForgetting G Φ Ψ s a b).fiberTotal
        (((secondAnnotation G Φ Ψ).cutIf cut').repricedOutput γ' m')) R) :
    (replicateGraph G Φ).IsProperLaw ((secondForgetting G Φ Ψ s a b).forgetRows
      (((secondAnnotation G Φ Ψ).cutIf cut').repricedOutput γ' m')) ∧
    (replicateGraph G Φ).IsSubcriticalLaw ((secondForgetting G Φ Ψ s a b).forgetRows
      (((secondAnnotation G Φ Ψ).cutIf cut').repricedOutput γ' m')) ∧
    forgottenLaw (secondForgetting G Φ Ψ s a b) cut' γ' m' =
      (replicateGraph G Φ).rowsMeasure ((secondForgetting G Φ Ψ s a b).forgetRows
        (((secondAnnotation G Φ Ψ).cutIf cut').repricedOutput γ' m')) ⟨s, a⟩ ∧
    ∀ τ : (replicateGraph G Φ).Derivation ⟨s, a⟩,
      repricedMeasureAt cut' (secondAnnotation G Φ Ψ) γ' m' ⟨⟨s, a⟩, b⟩
          ((secondForgetting G Φ Ψ s a b).fiber τ) =
        ENNReal.ofReal (τ.prob ((secondForgetting G Φ Ψ s a b).forgetRows
          (((secondAnnotation G Φ Ψ).cutIf cut').repricedOutput γ' m'))) := by
  exact GrammarCoarsening.Refinement.forgetRows_repricedOutput_law _ hadm' cut' hm'
    hagree

/-- **E-VI-35 (g), clause (a) at the carried charge along partial forgetting** (VI.35(g) with
VI.35(a); either arm by clause (C)). The forgetting of the second values is an
annotation by values of `G♯`: under the charge carried along it (`γ♯♯ = γ♯∘φ`), for a production
function of `G♯♯` whose copies of a rule `⟨R, a⟩` of `G♯` carry the same row, the
copies of `⟨R, a⟩` agree on the re-priced output.

Reading: `agreesAt_repricedOutput_of_row_eq` at `G := replicateGraph G Φ`, `s := ⟨s, a⟩`, `Φ := Ψ`,
`j₀ := b` (`eraseRefinement (replicateGraph G Φ) Ψ ⟨s, a⟩ b` is `secondForgetting G Φ Ψ s a b`);
as there, `m'` is any production function of `G♯♯` and no property of it other than the equal rows
is used. -/
theorem agreesAt_repricedOutput_of_row_eq_secondForgetting {V : Type} [Fintype V] [DecidableEq V] (G
    : Skeleton V) (s : V)
    (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    (a : Φ s)
    (Ψ : (Σ R, Φ R) → Type) [∀ x, Fintype (Ψ x)] [∀ x, DecidableEq (Ψ x)] [∀ x, Nonempty (Ψ x)]
    (b : Ψ ⟨s, a⟩) [Subsingleton (Ψ ⟨s, a⟩)] (γ : (replicateGraph G Φ).ProdFun) (cut : Bool)
    (m' : (secondAnnotation G Φ Ψ).ProdFun) (x : Σ R, Φ R)
    (hrow : ∀ (j j' : Ψ x)
      (e : Σ p : (replicateGraph G Φ).Production x, ValueTuple (replicateGraph G Φ) Ψ p),
      m' ⟨x, j⟩ e = m' ⟨x, j'⟩ e) :
    (secondForgetting G Φ Ψ s a b).AgreesAt ((secondForgetting G Φ Ψ s a b).fiberTotal
      (((secondAnnotation G Φ Ψ).cutIf cut).repricedOutput
        ((secondForgetting G Φ Ψ s a b).pullProdFun γ) m')) x := by
  exact ReplicatingAnnotation.agreesAt_repricedOutput_of_row_eq (replicateGraph G Φ) ⟨s, a⟩ Ψ b γ
      cut x hrow

/-- **E-VI-35 (g), clause (b) along partial forgetting** (VI.35(g) with VI.35(b); either arm on
each grammar by clause (C)). With `G♯` as the base and the forgetting of the second
values as the refinement: for a gated closed share vector `m` of `G♯`, the uniform refinement of
its output is proper, strictly positive exactly on `m`'s support and subcritical; at every charge
of `G♯♯` exactly one gated closed share vector `m♯♯` (the refined shares) prices to it, a share
vector when `m` is; it gives every fibre observation the mass `m` gives the observation, `m` is
fed by data exactly when `m♯♯` is fed by the fibre data, and the two fits are equal.

Reading: `refinedShares_theory` at `G := replicateGraph G Φ`, `s := ⟨s, a⟩`,
`G' := secondAnnotation G Φ Ψ`, `s' := ⟨⟨s, a⟩, b⟩`, `r := secondForgetting G Φ Ψ s a b`. -/
theorem refinedShares_theory_secondForgetting {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton
    V) (s : V)
    (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    (a : Φ s)
    (Ψ : (Σ R, Φ R) → Type) [∀ x, Fintype (Ψ x)] [∀ x, DecidableEq (Ψ x)] [∀ x, Nonempty (Ψ x)]
    (b : Ψ ⟨s, a⟩) [Subsingleton (Ψ ⟨s, a⟩)] (γ : (replicateGraph G Φ).ProdFun)
    (hadm : (replicateGraph G Φ).IsAdmissibleGrammar ⟨s, a⟩ γ)
    (γ' : (secondAnnotation G Φ Ψ).ProdFun)
    (hadm' : (secondAnnotation G Φ Ψ).IsAdmissibleGrammar ⟨⟨s, a⟩, b⟩ γ') (cut cut' : Bool)
    (m : (replicateGraph G Φ).ProdFun)
    (hm : ((replicateGraph G Φ).cutIf cut).IsGatedClosedShare m) :
    (secondAnnotation G Φ Ψ).IsProperLaw ((secondForgetting G Φ Ψ s a b).spreadRows
      (((replicateGraph G Φ).cutIf cut).repricedOutput γ m)) ∧
    (∀ (x' : Σ y : (Σ R, Φ R), Ψ y) (p' : (secondAnnotation G Φ Ψ).Production x'),
      0 < (secondForgetting G Φ Ψ s a b).spreadRows
          (((replicateGraph G Φ).cutIf cut).repricedOutput γ m) x' p' ↔
        0 < m ((secondForgetting G Φ Ψ s a b).vmap x')
          ((secondForgetting G Φ Ψ s a b).emap x' p')) ∧
    (secondAnnotation G Φ Ψ).IsSubcriticalLaw ((secondForgetting G Φ Ψ s a b).spreadRows
      (((replicateGraph G Φ).cutIf cut).repricedOutput γ m)) ∧
    ∃ msharp : (secondAnnotation G Φ Ψ).ProdFun,
      ((secondAnnotation G Φ Ψ).cutIf cut').IsGatedClosedShare msharp ∧
      ((secondAnnotation G Φ Ψ).cutIf cut').repricedOutput γ' msharp =
        (secondForgetting G Φ Ψ s a b).spreadRows
          (((replicateGraph G Φ).cutIf cut).repricedOutput γ m) ∧
      (∀ m'' : (secondAnnotation G Φ Ψ).ProdFun,
        ((secondAnnotation G Φ Ψ).cutIf cut').IsGatedClosedShare m'' →
        ((secondAnnotation G Φ Ψ).cutIf cut').repricedOutput γ' m'' =
          (secondForgetting G Φ Ψ s a b).spreadRows
            (((replicateGraph G Φ).cutIf cut).repricedOutput γ m) →
        m'' = msharp) ∧
      ((replicateGraph G Φ).IsShareVector m → (secondAnnotation G Φ Ψ).IsShareVector msharp) ∧
      (∀ O : (replicateGraph G Φ).PartialObservation ⟨s, a⟩,
        repricedMeasureAt cut' (secondAnnotation G Φ Ψ) γ' msharp ⟨⟨s, a⟩, b⟩
            ((secondForgetting G Φ Ψ s a b).fiberObservation O).carrier =
          repricedMeasureAt cut (replicateGraph G Φ) γ m ⟨s, a⟩ O.carrier) ∧
      ∀ d : (replicateGraph G Φ).ObservationData ⟨s, a⟩,
        (IsFedAt cut (replicateGraph G Φ) γ d m ↔
          IsFedAt cut' (secondAnnotation G Φ Ψ) γ' ((secondForgetting G Φ Ψ s a b).fiberData d)
            msharp) ∧
        emLikelihoodAt cut' (secondAnnotation G Φ Ψ) γ'
            ((secondForgetting G Φ Ψ s a b).fiberData d) msharp =
          emLikelihoodAt cut (replicateGraph G Φ) γ d m := by
  exact GrammarCoarsening.Refinement.refinedShares_theory _ hadm hadm' cut cut' hm

/-- **E-VI-35 (g), clause (b) at the carried charge along partial forgetting** (VI.35(g) with
VI.35(b); the full arm). At the charge carried along the forgetting of the second
values, `γ♯♯ = γ♯∘φ`, the refined shares of a gated closed share vector `m` of `G♯` read
`m♯♯_{p'} = m_p·n_{R'}/(n_R·k_{R'}(p))`: a gated closed share vector of `G♯♯` (a share vector when
`m` is) whose pricing output is the uniform refinement of `P_{γ♯,m}`.

Reading: `tiedShareLift_spreadRows` at `G := replicateGraph G Φ`, `s := ⟨s, a⟩`,
`G' := secondAnnotation G Φ Ψ`, `s' := ⟨⟨s, a⟩, b⟩`, `r := secondForgetting G Φ Ψ s a b`; both
arms for this refinement are `tiedShareLift_theory_secondForgetting`. -/
theorem tiedShareLift_spreadRows_secondForgetting {V : Type} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    (a : Φ s)
    (Ψ : (Σ R, Φ R) → Type) [∀ x, Fintype (Ψ x)] [∀ x, DecidableEq (Ψ x)] [∀ x, Nonempty (Ψ x)]
    (b : Ψ ⟨s, a⟩) [Subsingleton (Ψ ⟨s, a⟩)] (γ m : (replicateGraph G Φ).ProdFun)
    (hm : (replicateGraph G Φ).IsGatedClosedShare m) :
    (secondAnnotation G Φ Ψ).IsGatedClosedShare ((secondForgetting G Φ Ψ s a b).tiedShareLift m) ∧
    (secondAnnotation G Φ Ψ).repricedOutput ((secondForgetting G Φ Ψ s a b).pullProdFun γ)
        ((secondForgetting G Φ Ψ s a b).tiedShareLift m) =
      (secondForgetting G Φ Ψ s a b).spreadRows ((replicateGraph G Φ).repricedOutput γ m) ∧
    ((replicateGraph G Φ).IsShareVector m →
      (secondAnnotation G Φ Ψ).IsShareVector ((secondForgetting G Φ Ψ s a b).tiedShareLift m)) := by
  exact ⟨GrammarCoarsening.Coarsening.isGatedClosedShare_tiedShareLift _
      (eraseRefinement (replicateGraph G Φ) Ψ ⟨s, a⟩ b).emap_surjective hm,
    GrammarCoarsening.Coarsening.repricedOutput_tiedShareLift _
      (eraseRefinement (replicateGraph G Φ) Ψ ⟨s, a⟩ b).emap_surjective γ,
    GrammarCoarsening.Coarsening.isShareVector_tiedShareLift _
      (eraseRefinement (replicateGraph G Φ) Ψ ⟨s, a⟩ b).emap_surjective⟩

/-- **E-VI-35 (g), the refined shares of the second annotation, either arm** (VI.35(g) with
VI.35(b); either arm by clause (C)). The forgetting of the second values is an annotation
by values of `G♯`: at the carried charge `γ♯♯ = γ♯∘φ`, the refined shares of a gated closed share
vector `m` of `G♯` are a gated closed share vector of `G♯♯` (a share vector when `m` is) whose
pricing output is the uniform refinement of `P_{γ♯,m}`, on either arm.

Reading: `tiedShareLift_theory` at `G := replicateGraph G Φ`, `s := ⟨s, a⟩`, `Φ := Ψ`,
`j₀ := b`. -/
theorem tiedShareLift_theory_secondForgetting {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton
    V) (s : V)
    (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    (a : Φ s)
    (Ψ : (Σ R, Φ R) → Type) [∀ x, Fintype (Ψ x)] [∀ x, DecidableEq (Ψ x)] [∀ x, Nonempty (Ψ x)]
    (b : Ψ ⟨s, a⟩) [Subsingleton (Ψ ⟨s, a⟩)] (γ : (replicateGraph G Φ).ProdFun) (cut : Bool)
    (m : (replicateGraph G Φ).ProdFun)
    (hm : ((replicateGraph G Φ).cutIf cut).IsGatedClosedShare m) :
    ((secondAnnotation G Φ Ψ).cutIf cut).IsGatedClosedShare
      ((secondForgetting G Φ Ψ s a b).tiedShareLift m) ∧
    ((secondAnnotation G Φ Ψ).cutIf cut).repricedOutput
        ((secondForgetting G Φ Ψ s a b).pullProdFun γ)
        ((secondForgetting G Φ Ψ s a b).tiedShareLift m) =
      (secondForgetting G Φ Ψ s a b).spreadRows
        (((replicateGraph G Φ).cutIf cut).repricedOutput γ m) ∧
    ((replicateGraph G Φ).IsShareVector m →
      (secondAnnotation G Φ Ψ).IsShareVector ((secondForgetting G Φ Ψ s a b).tiedShareLift m)) := by
  exact ReplicatingAnnotation.tiedShareLift_theory (replicateGraph G Φ) ⟨s, a⟩ Ψ b γ cut hm

/-- **E-VI-35 (g), the best fits along partial forgetting** (VI.35(g) with VI.35(b); either arm on
each grammar). The best fit over the share vectors of `G♯♯` on the fibre data is at
least the best fit over the share vectors of `G♯` on the data, at every pair of charges.

Reading: `refinement_sSup_arm_emLikelihood_le` at `G := replicateGraph G Φ`, `s := ⟨s, a⟩`,
`G' := secondAnnotation G Φ Ψ`, `s' := ⟨⟨s, a⟩, b⟩`, `r := secondForgetting G Φ Ψ s a b`. -/
theorem refinement_sSup_arm_emLikelihood_le_secondForgetting {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V)
    (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    (a : Φ s)
    (Ψ : (Σ R, Φ R) → Type) [∀ x, Fintype (Ψ x)] [∀ x, DecidableEq (Ψ x)] [∀ x, Nonempty (Ψ x)]
    (b : Ψ ⟨s, a⟩) [Subsingleton (Ψ ⟨s, a⟩)] (γ : (replicateGraph G Φ).ProdFun)
    (hadm : (replicateGraph G Φ).IsAdmissibleGrammar ⟨s, a⟩ γ)
    (γ' : (secondAnnotation G Φ Ψ).ProdFun)
    (hadm' : (secondAnnotation G Φ Ψ).IsAdmissibleGrammar ⟨⟨s, a⟩, b⟩ γ') (cut cut' : Bool)
    (d : (replicateGraph G Φ).ObservationData ⟨s, a⟩) :
    sSup ((fun m => emLikelihoodAt cut (replicateGraph G Φ) γ d m) ''
        {m : (replicateGraph G Φ).ProdFun | (replicateGraph G Φ).IsShareVector m}) ≤
      sSup ((fun m => emLikelihoodAt cut' (secondAnnotation G Φ Ψ) γ'
          ((secondForgetting G Φ Ψ s a b).fiberData d) m) ''
        {m : (secondAnnotation G Φ Ψ).ProdFun | (secondAnnotation G Φ Ψ).IsShareVector m}) := by
  exact GrammarCoarsening.Refinement.sSup_arm_emLikelihood_le _ hadm hadm' cut cut' d

/-- **E-VI-35 (g), clause (c) along partial forgetting** (VI.35(g) with VI.35(c); either arm on
each grammar). From the refined shares `m♯♯` of a fed `m` of `G♯`, every EM iterate on
`G♯♯` on the fibre data has a fit at least the fit of `m` on the original data.

Reading: `refinement_le_arm_emLikelihood_emIterate` at `G := replicateGraph G Φ`, `s := ⟨s, a⟩`,
`G' := secondAnnotation G Φ Ψ`, `s' := ⟨⟨s, a⟩, b⟩`, `r := secondForgetting G Φ Ψ s a b`. -/
theorem refinement_le_arm_emLikelihood_emIterate_secondForgetting {V : Type} [Fintype V]
    [DecidableEq V] (G : Skeleton V) (s : V)
    (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    (a : Φ s)
    (Ψ : (Σ R, Φ R) → Type) [∀ x, Fintype (Ψ x)] [∀ x, DecidableEq (Ψ x)] [∀ x, Nonempty (Ψ x)]
    (b : Ψ ⟨s, a⟩) [Subsingleton (Ψ ⟨s, a⟩)] (γ : (replicateGraph G Φ).ProdFun)
    (hadm : (replicateGraph G Φ).IsAdmissibleGrammar ⟨s, a⟩ γ)
    (γ' : (secondAnnotation G Φ Ψ).ProdFun)
    (hadm' : (secondAnnotation G Φ Ψ).IsAdmissibleGrammar ⟨⟨s, a⟩, b⟩ γ') (cut cut' : Bool)
    (m0' : (secondAnnotation G Φ Ψ).ProdFun) (hm0' : (secondAnnotation G Φ Ψ).IsShareVector m0')
    (d : (replicateGraph G Φ).ObservationData ⟨s, a⟩) (m : (replicateGraph G Φ).ProdFun)
    (hfed : IsFedAt cut (replicateGraph G Φ) γ d m) (msharp : (secondAnnotation G Φ Ψ).ProdFun)
    (hmsharp : ((secondAnnotation G Φ Ψ).cutIf cut').IsGatedClosedShare msharp)
    (hout : ((secondAnnotation G Φ Ψ).cutIf cut').repricedOutput γ' msharp =
      (secondForgetting G Φ Ψ s a b).spreadRows
        (((replicateGraph G Φ).cutIf cut).repricedOutput γ m)) :
    ∀ k : ℕ, emLikelihoodAt cut (replicateGraph G Φ) γ d m ≤
      emLikelihoodAt cut' (secondAnnotation G Φ Ψ) γ' ((secondForgetting G Φ Ψ s a b).fiberData d)
        (emIterateAt cut' (secondAnnotation G Φ Ψ) γ' m0'
          ((secondForgetting G Φ Ψ s a b).fiberData d) msharp k) := by
  exact GrammarCoarsening.Refinement.le_arm_emLikelihood_emIterate _ hadm hadm' cut cut'
    hm0' d hfed hmsharp hout

/-- **E-VI-35 (g), clause (d) along partial forgetting: the merge back** (VI.35(g) with VI.35(d);
either arm on each grammar). With `G♯` as the base and the forgetting of the
second values as the refinement: for a gated closed share vector `m♯♯` of `G♯♯`, the law
`μ := φ_*P♯♯_{m♯♯}` with the second values forgotten is a probability law on the derivations of `G♯`
of finite mean size whose expected uses are the fibre totals of the fine ones; the merge back
(the M-step of `G♯` at `μ`) is a gated closed share vector of `G♯` whose pricing is subcritical, and
the unique one, with `m⁰` on the rules `μ` never visits, of greatest expected complete-data score.

Reading: `forgottenLaw_mergeBackAt_theory` at `G := replicateGraph G Φ`, `s := ⟨s, a⟩`,
`G' := secondAnnotation G Φ Ψ`, `s' := ⟨⟨s, a⟩, b⟩`, `r := secondForgetting G Φ Ψ s a b`. -/
theorem forgottenLaw_mergeBackAt_theory_secondForgetting {V : Type} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    (a : Φ s)
    (Ψ : (Σ R, Φ R) → Type) [∀ x, Fintype (Ψ x)] [∀ x, DecidableEq (Ψ x)] [∀ x, Nonempty (Ψ x)]
    (b : Ψ ⟨s, a⟩) [Subsingleton (Ψ ⟨s, a⟩)] (γ : (replicateGraph G Φ).ProdFun)
    (hadm : (replicateGraph G Φ).IsAdmissibleGrammar ⟨s, a⟩ γ)
    (γ' : (secondAnnotation G Φ Ψ).ProdFun)
    (hadm' : (secondAnnotation G Φ Ψ).IsAdmissibleGrammar ⟨⟨s, a⟩, b⟩ γ') (cut cut' : Bool)
    (m0 : (replicateGraph G Φ).ProdFun) (hm0 : (replicateGraph G Φ).IsShareVector m0)
    (m' : (secondAnnotation G Φ Ψ).ProdFun)
    (hm' : ((secondAnnotation G Φ Ψ).cutIf cut').IsGatedClosedShare m') :
    IsProbabilityMeasure (forgottenLaw (secondForgetting G Φ Ψ s a b) cut' γ' m') ∧
    (replicateGraph G Φ).HasFiniteMeanSize
      (forgottenLaw (secondForgetting G Φ Ψ s a b) cut' γ' m') ∧
    (replicateGraph G Φ).expectedCountsUnder
        (forgottenLaw (secondForgetting G Φ Ψ s a b) cut' γ' m') =
      (secondForgetting G Φ Ψ s a b).prodFiberTotal ((secondAnnotation G Φ Ψ).expectedCountsUnder
        (repricedMeasureAt cut' (secondAnnotation G Φ Ψ) γ' m' ⟨⟨s, a⟩, b⟩)) ∧
    ((replicateGraph G Φ).cutIf cut).IsGatedClosedShare
      (mergeBackAt (replicateGraph G Φ) (secondForgetting G Φ Ψ s a b) cut' γ' m' cut γ m0) ∧
    PricesByMask (replicateGraph G Φ) cut γ
      (mergeBackAt (replicateGraph G Φ) (secondForgetting G Φ Ψ s a b) cut' γ' m' cut γ m0) ∧
    (∀ m : (replicateGraph G Φ).ProdFun, ((replicateGraph G Φ).cutIf cut).IsGatedClosedShare m →
      countScoreAt cut (replicateGraph G Φ) γ ((replicateGraph G Φ).expectedCountsUnder
          (forgottenLaw (secondForgetting G Φ Ψ s a b) cut' γ' m')) m ≤
        countScoreAt cut (replicateGraph G Φ) γ ((replicateGraph G Φ).expectedCountsUnder
            (forgottenLaw (secondForgetting G Φ Ψ s a b) cut' γ' m'))
          (mergeBackAt (replicateGraph G Φ) (secondForgetting G Φ Ψ s a b) cut' γ' m' cut γ m0)) ∧
    ∀ m : (replicateGraph G Φ).ProdFun, ((replicateGraph G Φ).cutIf cut).IsGatedClosedShare m →
      (∀ R, ¬ 0 < (replicateGraph G Φ).ruleMass ((replicateGraph G Φ).expectedCountsUnder
          (forgottenLaw (secondForgetting G Φ Ψ s a b) cut' γ' m')) R →
        ∀ p : (replicateGraph G Φ).Production R, m R p = m0 R p) →
      countScoreAt cut (replicateGraph G Φ) γ ((replicateGraph G Φ).expectedCountsUnder
          (forgottenLaw (secondForgetting G Φ Ψ s a b) cut' γ' m')) m =
        countScoreAt cut (replicateGraph G Φ) γ ((replicateGraph G Φ).expectedCountsUnder
            (forgottenLaw (secondForgetting G Φ Ψ s a b) cut' γ' m'))
          (mergeBackAt (replicateGraph G Φ) (secondForgetting G Φ Ψ s a b) cut' γ' m' cut γ m0) →
      m = mergeBackAt (replicateGraph G Φ) (secondForgetting G Φ Ψ s a b) cut' γ' m' cut γ m0 := by
  exact ⟨(GrammarCoarsening.Refinement.forgotten_theory _ hadm' cut' hm').1,
    (GrammarCoarsening.Refinement.forgotten_theory _ hadm' cut' hm').2.1,
    (GrammarCoarsening.Refinement.forgotten_theory _ hadm' cut' hm').2.2,
    (Skeleton.arm_mStep_theory hadm cut hm0 _
      (GrammarCoarsening.Refinement.forgotten_theory _ hadm' cut' hm').1
      (GrammarCoarsening.Refinement.forgotten_theory _ hadm' cut' hm').2.1).imp_right
      (And.imp_left fun h => ⟨_, h⟩)⟩

/-- **E-VI-35 (g), clause (d) along partial forgetting: the closest pricing** (VI.35(g) with
VI.35(d); either arm on each grammar). The merge back is the closest pricing of `G♯` to the
law with the second values forgotten: `KL(μ ‖ P_{m^mb}) = min_m KL(μ ‖ P_m)` over the gated closed
share vectors of `G♯`.

Reading: `mergeBack_closest` at `G := replicateGraph G Φ`, `s := ⟨s, a⟩`,
`G' := secondAnnotation G Φ Ψ`, `s' := ⟨⟨s, a⟩, b⟩`, `r := secondForgetting G Φ Ψ s a b`. -/
theorem mergeBack_closest_secondForgetting {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    (a : Φ s)
    (Ψ : (Σ R, Φ R) → Type) [∀ x, Fintype (Ψ x)] [∀ x, DecidableEq (Ψ x)] [∀ x, Nonempty (Ψ x)]
    (b : Ψ ⟨s, a⟩) [Subsingleton (Ψ ⟨s, a⟩)] (γ : (replicateGraph G Φ).ProdFun)
    (hadm : (replicateGraph G Φ).IsAdmissibleGrammar ⟨s, a⟩ γ)
    (γ' : (secondAnnotation G Φ Ψ).ProdFun)
    (hadm' : (secondAnnotation G Φ Ψ).IsAdmissibleGrammar ⟨⟨s, a⟩, b⟩ γ') (cut cut' : Bool)
    (m0 : (replicateGraph G Φ).ProdFun) (hm0 : (replicateGraph G Φ).IsShareVector m0)
    (m' : (secondAnnotation G Φ Ψ).ProdFun)
    (hm' : ((secondAnnotation G Φ Ψ).cutIf cut').IsGatedClosedShare m') :
    ∀ m : (replicateGraph G Φ).ProdFun, ((replicateGraph G Φ).cutIf cut).IsGatedClosedShare m →
      InformationTheory.discreteRelEntropy (forgottenLaw (secondForgetting G Φ Ψ s a b) cut' γ' m')
          (repricedMeasureAt cut (replicateGraph G Φ) γ
            (mergeBackAt (replicateGraph G Φ) (secondForgetting G Φ Ψ s a b) cut' γ' m' cut γ m0)
            ⟨s, a⟩) ≤
        InformationTheory.discreteRelEntropy
          (forgottenLaw (secondForgetting G Φ Ψ s a b) cut' γ' m')
          (repricedMeasureAt cut (replicateGraph G Φ) γ m ⟨s, a⟩) := by
  exact GrammarCoarsening.Refinement.mergeBack_closest _ hadm hadm' cut cut' hm0 hm'

/-- **E-VI-35 (g), clause (d)(i) along partial forgetting: exact when the copies agree** (VI.35(g)
with VI.35(d)(i); either arm on each grammar). If the copies `P♯♯_{m♯♯}` visits
agree, the law of the merge back on `G♯` is the law with the second values forgotten, and the fit
of the merge back on the data equals the fit of `m♯♯` on the fibre data.

Reading: `mergeBack_exact` at `G := replicateGraph G Φ`, `s := ⟨s, a⟩`,
`G' := secondAnnotation G Φ Ψ`, `s' := ⟨⟨s, a⟩, b⟩`, `r := secondForgetting G Φ Ψ s a b`. -/
theorem mergeBack_exact_secondForgetting {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (s
    : V)
    (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    (a : Φ s)
    (Ψ : (Σ R, Φ R) → Type) [∀ x, Fintype (Ψ x)] [∀ x, DecidableEq (Ψ x)] [∀ x, Nonempty (Ψ x)]
    (b : Ψ ⟨s, a⟩) [Subsingleton (Ψ ⟨s, a⟩)] (γ : (replicateGraph G Φ).ProdFun)
    (hadm : (replicateGraph G Φ).IsAdmissibleGrammar ⟨s, a⟩ γ)
    (γ' : (secondAnnotation G Φ Ψ).ProdFun)
    (hadm' : (secondAnnotation G Φ Ψ).IsAdmissibleGrammar ⟨⟨s, a⟩, b⟩ γ') (cut cut' : Bool)
    (m0 : (replicateGraph G Φ).ProdFun) (hm0 : (replicateGraph G Φ).IsShareVector m0)
    (m' : (secondAnnotation G Φ Ψ).ProdFun)
    (hm' : ((secondAnnotation G Φ Ψ).cutIf cut').IsGatedClosedShare m')
    (hagree : VisitedCopiesAgree (secondForgetting G Φ Ψ s a b)
      (((secondAnnotation G Φ Ψ).cutIf cut').repricedOutput γ' m')
      ((secondAnnotation G Φ Ψ).treeLawVisitation
        (((secondAnnotation G Φ Ψ).cutIf cut').repricedOutput γ' m') ⟨⟨s, a⟩, b⟩)) :
    repricedMeasureAt cut (replicateGraph G Φ) γ
        (mergeBackAt (replicateGraph G Φ) (secondForgetting G Φ Ψ s a b) cut' γ' m' cut γ m0)
        ⟨s, a⟩ =
      forgottenLaw (secondForgetting G Φ Ψ s a b) cut' γ' m' ∧
    ∀ d : (replicateGraph G Φ).ObservationData ⟨s, a⟩,
      emLikelihoodAt cut (replicateGraph G Φ) γ d
          (mergeBackAt (replicateGraph G Φ) (secondForgetting G Φ Ψ s a b) cut' γ' m' cut γ m0) =
        emLikelihoodAt cut' (secondAnnotation G Φ Ψ) γ'
          ((secondForgetting G Φ Ψ s a b).fiberData d) m' := by
  exact GrammarCoarsening.Refinement.mergeBack_exact _ hadm hadm' cut cut' hm0 hm'
    hagree

/-- **E-VI-35 (g), clause (d)(ii) along partial forgetting: otherwise measured** (VI.35(g) with
VI.35(d)(ii); either arm on each grammar). `KL(μ ‖ P_{m^mb})` is at most the spread
of the copies of `G♯`'s rules in `G♯♯`, which is zero exactly when the visited copies agree.

Reading: `mergeBack_spread` at `G := replicateGraph G Φ`, `s := ⟨s, a⟩`,
`G' := secondAnnotation G Φ Ψ`, `s' := ⟨⟨s, a⟩, b⟩`, `r := secondForgetting G Φ Ψ s a b`. -/
theorem mergeBack_spread_secondForgetting {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (s
    : V)
    (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    (a : Φ s)
    (Ψ : (Σ R, Φ R) → Type) [∀ x, Fintype (Ψ x)] [∀ x, DecidableEq (Ψ x)] [∀ x, Nonempty (Ψ x)]
    (b : Ψ ⟨s, a⟩) [Subsingleton (Ψ ⟨s, a⟩)] (γ : (replicateGraph G Φ).ProdFun)
    (hadm : (replicateGraph G Φ).IsAdmissibleGrammar ⟨s, a⟩ γ)
    (γ' : (secondAnnotation G Φ Ψ).ProdFun)
    (hadm' : (secondAnnotation G Φ Ψ).IsAdmissibleGrammar ⟨⟨s, a⟩, b⟩ γ') (cut cut' : Bool)
    (m0 : (replicateGraph G Φ).ProdFun) (hm0 : (replicateGraph G Φ).IsShareVector m0)
    (m' : (secondAnnotation G Φ Ψ).ProdFun)
    (hm' : ((secondAnnotation G Φ Ψ).cutIf cut').IsGatedClosedShare m') :
    InformationTheory.discreteRelEntropy (forgottenLaw (secondForgetting G Φ Ψ s a b) cut' γ' m')
        (repricedMeasureAt cut (replicateGraph G Φ) γ
          (mergeBackAt (replicateGraph G Φ) (secondForgetting G Φ Ψ s a b) cut' γ' m' cut γ m0)
          ⟨s, a⟩) ≤
      copySpread (secondForgetting G Φ Ψ s a b)
        (((secondAnnotation G Φ Ψ).cutIf cut').repricedOutput γ' m')
        ((secondAnnotation G Φ Ψ).treeLawVisitation
          (((secondAnnotation G Φ Ψ).cutIf cut').repricedOutput γ' m') ⟨⟨s, a⟩, b⟩)
        (((replicateGraph G Φ).cutIf cut).repricedOutput γ
          (mergeBackAt (replicateGraph G Φ) (secondForgetting G Φ Ψ s a b) cut' γ' m' cut γ m0)) ∧
    (copySpread (secondForgetting G Φ Ψ s a b)
        (((secondAnnotation G Φ Ψ).cutIf cut').repricedOutput γ' m')
        ((secondAnnotation G Φ Ψ).treeLawVisitation
          (((secondAnnotation G Φ Ψ).cutIf cut').repricedOutput γ' m') ⟨⟨s, a⟩, b⟩)
        (((replicateGraph G Φ).cutIf cut).repricedOutput γ
          (mergeBackAt (replicateGraph G Φ) (secondForgetting G Φ Ψ s a b) cut' γ' m' cut γ m0)) =
        0 ↔
      VisitedCopiesAgree (secondForgetting G Φ Ψ s a b)
        (((secondAnnotation G Φ Ψ).cutIf cut').repricedOutput γ' m')
        ((secondAnnotation G Φ Ψ).treeLawVisitation
          (((secondAnnotation G Φ Ψ).cutIf cut').repricedOutput γ' m') ⟨⟨s, a⟩, b⟩)) := by
  exact GrammarCoarsening.Refinement.mergeBack_spread _ hadm hadm' cut cut' hm0 hm'

/-- **E-VI-35 (g), clause (d)(iii) along partial forgetting: share mixtures** (VI.35(g) with
VI.35(d)(iii); either arm on each grammar). Any share mixture of the copies' rows of shares of `G♯♯`
is a closed share vector of `G♯`, a share vector that prices safely when `m♯♯` is a share vector;
when its support is productive it prices by its mask, its `KL(μ ‖ ·)` is at least that of the merge
back, and it is at most the spread of the copies against its own output.

Reading: `copyMixture_pricesByMask_le_copySpread` at `G := replicateGraph G Φ`, `s := ⟨s, a⟩`,
`G' := secondAnnotation G Φ Ψ`, `s' := ⟨⟨s, a⟩, b⟩`, `r := secondForgetting G Φ Ψ s a b`; the
weights `w` are on the rules `⟨⟨R, a⟩, b⟩` of `G♯♯`. -/
theorem copyMixture_pricesByMask_le_copySpread_secondForgetting {V : Type} [Fintype V] [DecidableEq
    V] (G : Skeleton V) (s : V)
    (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    (a : Φ s)
    (Ψ : (Σ R, Φ R) → Type) [∀ x, Fintype (Ψ x)] [∀ x, DecidableEq (Ψ x)] [∀ x, Nonempty (Ψ x)]
    (b : Ψ ⟨s, a⟩) [Subsingleton (Ψ ⟨s, a⟩)] (γ : (replicateGraph G Φ).ProdFun)
    (hadm : (replicateGraph G Φ).IsAdmissibleGrammar ⟨s, a⟩ γ)
    (γ' : (secondAnnotation G Φ Ψ).ProdFun)
    (hadm' : (secondAnnotation G Φ Ψ).IsAdmissibleGrammar ⟨⟨s, a⟩, b⟩ γ') (cut cut' : Bool)
    (m0 : (replicateGraph G Φ).ProdFun) (hm0 : (replicateGraph G Φ).IsShareVector m0)
    (m' : (secondAnnotation G Φ Ψ).ProdFun)
    (hm' : ((secondAnnotation G Φ Ψ).cutIf cut').IsGatedClosedShare m')
    (w : (Σ x : (Σ R, Φ R), Ψ x) → ℝ) (hw0 : ∀ x', 0 ≤ w x')
    (hw1 : ∀ x, ∑ x' ∈ (secondForgetting G Φ Ψ s a b).ruleFiber x, w x' = 1) :
    ((replicateGraph G Φ).cutIf cut).IsClosedShare
      (copyMixture (replicateGraph G Φ) (secondForgetting G Φ Ψ s a b) w m') ∧
    ((secondAnnotation G Φ Ψ).IsShareVector m' →
      (replicateGraph G Φ).IsShareVector
        (copyMixture (replicateGraph G Φ) (secondForgetting G Φ Ψ s a b) w m') ∧
      PricesSafely (replicateGraph G Φ) cut γ
        (copyMixture (replicateGraph G Φ) (secondForgetting G Φ Ψ s a b) w m')) ∧
    (((replicateGraph G Φ).cutIf cut).IsGatedClosedShare
        (copyMixture (replicateGraph G Φ) (secondForgetting G Φ Ψ s a b) w m') →
      PricesByMask (replicateGraph G Φ) cut γ
        (copyMixture (replicateGraph G Φ) (secondForgetting G Φ Ψ s a b) w m') ∧
      InformationTheory.discreteRelEntropy (forgottenLaw (secondForgetting G Φ Ψ s a b) cut' γ' m')
          (repricedMeasureAt cut (replicateGraph G Φ) γ
            (mergeBackAt (replicateGraph G Φ) (secondForgetting G Φ Ψ s a b) cut' γ' m' cut γ m0)
            ⟨s, a⟩) ≤
        InformationTheory.discreteRelEntropy
          (forgottenLaw (secondForgetting G Φ Ψ s a b) cut' γ' m')
          (repricedMeasureAt cut (replicateGraph G Φ) γ
            (copyMixture (replicateGraph G Φ) (secondForgetting G Φ Ψ s a b) w m') ⟨s, a⟩) ∧
      InformationTheory.discreteRelEntropy (forgottenLaw (secondForgetting G Φ Ψ s a b) cut' γ' m')
          (repricedMeasureAt cut (replicateGraph G Φ) γ
            (copyMixture (replicateGraph G Φ) (secondForgetting G Φ Ψ s a b) w m') ⟨s, a⟩) ≤
        copySpread (secondForgetting G Φ Ψ s a b)
          (((secondAnnotation G Φ Ψ).cutIf cut').repricedOutput γ' m')
          ((secondAnnotation G Φ Ψ).treeLawVisitation
            (((secondAnnotation G Φ Ψ).cutIf cut').repricedOutput γ' m') ⟨⟨s, a⟩, b⟩)
          (((replicateGraph G Φ).cutIf cut).repricedOutput γ
            (copyMixture (replicateGraph G Φ) (secondForgetting G Φ Ψ s a b) w m'))) := by
  exact ⟨(GrammarCoarsening.Refinement.copyMixture_theory _ hadm hadm' cut cut' hm0 hm'
      hw0 hw1).1,
    (GrammarCoarsening.Refinement.copyMixture_theory _ hadm hadm' cut cut' hm0 hm'
      hw0 hw1).2.1,
    fun hgc => ⟨⟨_, Skeleton.repricedOutput_pricing_of_isGatedClosedShare (replicateGraph G Φ)
      hadm cut hgc⟩,
      (GrammarCoarsening.Refinement.copyMixture_theory _ hadm hadm' cut cut' hm0 hm'
        hw0 hw1).2.2 hgc⟩⟩

/-- **E-VI-35 (g), clause (d)(iv) along partial forgetting: from the data** (VI.35(g) with
VI.35(d)(iv); either arm on each grammar). For `m♯♯` fed by the fibre data, the M-step of `G♯` at
the posterior of `m♯♯` given the fibre data with the second values forgotten is a round on `G♯` from
the posterior counts of `G♯♯`: that law is a probability law of finite mean size whose expected
counts are the fibre totals of the fine posterior counts, and the M-step is a gated closed share
vector of `G♯` whose pricing is subcritical. The statement does not compare fits; for one forgetting
the round can lower the fit (`witness_splitMergeGrammar_mergeBack_fit_lt_of_complete`).

Reading: `mStepAt_forgottenPosterior_pricesByMask` at `G := replicateGraph G Φ`, `s := ⟨s, a⟩`,
`G' := secondAnnotation G Φ Ψ`, `s' := ⟨⟨s, a⟩, b⟩`, `r := secondForgetting G Φ Ψ s a b`. -/
theorem mStepAt_forgottenPosterior_pricesByMask_secondForgetting {V : Type} [Fintype V] [DecidableEq
    V] (G : Skeleton V) (s : V)
    (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    (a : Φ s)
    (Ψ : (Σ R, Φ R) → Type) [∀ x, Fintype (Ψ x)] [∀ x, DecidableEq (Ψ x)] [∀ x, Nonempty (Ψ x)]
    (b : Ψ ⟨s, a⟩) [Subsingleton (Ψ ⟨s, a⟩)] (γ : (replicateGraph G Φ).ProdFun)
    (hadm : (replicateGraph G Φ).IsAdmissibleGrammar ⟨s, a⟩ γ)
    (γ' : (secondAnnotation G Φ Ψ).ProdFun)
    (hadm' : (secondAnnotation G Φ Ψ).IsAdmissibleGrammar ⟨⟨s, a⟩, b⟩ γ') (cut cut' : Bool)
    (m0 : (replicateGraph G Φ).ProdFun) (hm0 : (replicateGraph G Φ).IsShareVector m0)
    (d : (replicateGraph G Φ).ObservationData ⟨s, a⟩) (m' : (secondAnnotation G Φ Ψ).ProdFun)
    (hfed : IsFedAt cut' (secondAnnotation G Φ Ψ) γ'
      ((secondForgetting G Φ Ψ s a b).fiberData d) m') :
    IsProbabilityMeasure (forgottenPosterior (secondForgetting G Φ Ψ s a b) cut' γ' d m') ∧
    (replicateGraph G Φ).HasFiniteMeanSize
      (forgottenPosterior (secondForgetting G Φ Ψ s a b) cut' γ' d m') ∧
    (replicateGraph G Φ).expectedCountsUnder
        (forgottenPosterior (secondForgetting G Φ Ψ s a b) cut' γ' d m') =
      (secondForgetting G Φ Ψ s a b).prodFiberTotal (emCounts cut' (secondAnnotation G Φ Ψ) γ'
        ((secondForgetting G Φ Ψ s a b).fiberData d) m') ∧
    ((replicateGraph G Φ).cutIf cut).IsGatedClosedShare (mStepAt cut (replicateGraph G Φ) γ m0
      (forgottenPosterior (secondForgetting G Φ Ψ s a b) cut' γ' d m')) ∧
    PricesByMask (replicateGraph G Φ) cut γ (mStepAt cut (replicateGraph G Φ) γ m0
      (forgottenPosterior (secondForgetting G Φ Ψ s a b) cut' γ' d m')) := by
  exact ⟨(GrammarCoarsening.Refinement.forgottenPosterior_theory _ hadm' cut' d hfed).1,
    (GrammarCoarsening.Refinement.forgottenPosterior_theory _ hadm' cut' d hfed).2.1,
    (GrammarCoarsening.Refinement.forgottenPosterior_theory _ hadm' cut' d hfed).2.2,
    (Skeleton.arm_mStep_theory hadm cut hm0 _
      (GrammarCoarsening.Refinement.forgottenPosterior_theory _ hadm' cut' d hfed).1
      (GrammarCoarsening.Refinement.forgottenPosterior_theory _ hadm' cut' d hfed).2.1).1,
    ⟨_, (Skeleton.arm_mStep_theory hadm cut hm0 _
      (GrammarCoarsening.Refinement.forgottenPosterior_theory _ hadm' cut' d hfed).1
      (GrammarCoarsening.Refinement.forgottenPosterior_theory _ hadm' cut' d hfed).2.1).2.1⟩⟩

/-- **E-VI-35 (g), clause (f) along partial forgetting: exact on derivations** (VI.35(g) with
VI.35(f)). Forgetting the second values is exact on derivations: every derivation of
`G♯♯` from `⟨⟨s, a⟩, b⟩` forgets to one derivation of `G♯` from `⟨s, a⟩`, every derivation of `G♯`
has a nonempty fibre, and distinct derivations have disjoint fibres.

Reading: `forgetDerivation_surjective_fiber_disjoint` at `G := replicateGraph G Φ`, `s := ⟨s, a⟩`,
`G' := secondAnnotation G Φ Ψ`, `s' := ⟨⟨s, a⟩, b⟩`, `r := secondForgetting G Φ Ψ s a b`. It is
VI.35(f)'s derivation clause with the coarser annotation in the place of `G`. -/
theorem forgetDerivation_surjective_fiber_disjoint_secondForgetting {V : Type} [Fintype V]
    [DecidableEq V] (G : Skeleton V) (s : V)
    (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    (a : Φ s)
    (Ψ : (Σ R, Φ R) → Type) [∀ x, Fintype (Ψ x)] [∀ x, DecidableEq (Ψ x)] [∀ x, Nonempty (Ψ x)]
    (b : Ψ ⟨s, a⟩) [Subsingleton (Ψ ⟨s, a⟩)] :
    Function.Surjective (secondForgetting G Φ Ψ s a b).forgetDerivation ∧
    (∀ τ : (replicateGraph G Φ).Derivation ⟨s, a⟩,
      ((secondForgetting G Φ Ψ s a b).fiber τ).Nonempty) ∧
    ∀ τ₁ τ₂ : (replicateGraph G Φ).Derivation ⟨s, a⟩, τ₁ ≠ τ₂ →
      Disjoint ((secondForgetting G Φ Ψ s a b).fiber τ₁)
        ((secondForgetting G Φ Ψ s a b).fiber τ₂) := by
  exact ⟨(eraseRefinement (replicateGraph G Φ) Ψ ⟨s, a⟩ b).forgetDerivation_surjective,
    (eraseRefinement (replicateGraph G Φ) Ψ ⟨s, a⟩ b).fiber_nonempty,
    fun _ _ h => (eraseRefinement (replicateGraph G Φ) Ψ ⟨s, a⟩ b).fiber_disjoint h⟩

end PartialForgetting

/-! ### VI.35′ — the cut-arm witness for copies made whole -/

/-- **Witness skeleton** of the cut-arm witness on `Bool` (`false` is the start `s`, `true` is
`A`): `s → ⟨A⟩` (one production, `()`), `A → ⟨A⟩ | a` (production `false` is `⟨A⟩`, production
`true` is the terminal `a`). -/
def wholeCopyCutGrammar : Skeleton Bool where
  Production b := Bool.rec (motive := fun _ => Type) Unit Bool b
  eFin b := Bool.rec (motive := fun b => Fintype (Bool.rec (motive := fun _ => Type) Unit Bool b))
    (inferInstanceAs (Fintype Unit)) (inferInstanceAs (Fintype Bool)) b
  nonempty _ := inferInstance
  mult b := Bool.rec
    (motive := fun b => Bool.rec (motive := fun _ => Type) Unit Bool b → Bool → ℕ)
    (fun _ c => Bool.rec (motive := fun _ => ℕ) 0 1 c)
    (fun p c => Bool.rec (motive := fun _ => ℕ) 0 (Bool.rec (motive := fun _ => ℕ) 1 0 p) c) b
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The witness's copy of an occurrence of `A` outside `A`: the occurrence in `s` goes to the copy
`A₀` (`false`). -/
def wholeCopyCutFeatOut : ∀ (R : Bool) (p : wholeCopyCutGrammar.Production R),
    (Σ S : Bool, Fin (wholeCopyCutGrammar.mult R p S)) → Bool := fun _ _ _ => false

/-- The witness's copy of an occurrence of `A` inside a copy of `A`: every copy sends its
occurrence to `A₁` (`true`). -/
def wholeCopyCutFeatSelf : ∀ p : wholeCopyCutGrammar.Production true,
    (Σ S : Bool, Fin (wholeCopyCutGrammar.mult true p S)) → Bool → Bool := fun _ _ _ => true

/-- The copied witness grammar `G♯` (`Skeleton.duplicate`): `s → ⟨A₀⟩`, `A₀ → ⟨A₁⟩ | a`,
`A₁ → ⟨A₁⟩ | a` (the copies are `Sum.inr false` = `A₀` and `Sum.inr true` = `A₁`). -/
noncomputable abbrev wholeCopyCutCopied :
    Skeleton (SplitGrammar.SplitRule Bool true Bool) :=
  wholeCopyCutGrammar.duplicate true Bool wholeCopyCutFeatOut wholeCopyCutFeatSelf

/-- The witness refinement: `A` copied whole into `A₀`, `A₁`
(`Skeleton.duplicationRefinement`; the start `s` is not copied). -/
noncomputable abbrev wholeCopyCutRefinement :
    GrammarCoarsening.Refinement wholeCopyCutCopied
      (Skeleton.dupStart true Bool Bool.false_ne_true) wholeCopyCutGrammar false :=
  wholeCopyCutGrammar.duplicationRefinement true wholeCopyCutFeatOut
    wholeCopyCutFeatSelf Bool.false_ne_true

/-- **E-VI-35′, the cut-arm witness: the copies' outputs differ** (VI.35′, for VI.35(a)'s
restriction "on the cut arm for copies made by values only"; a witness grammar). `G`:
`s → ⟨A⟩`, `A → ⟨A⟩ | a`, with `A` copied whole into `A₀ → ⟨A₁⟩ | a` (the occurrence in `s`) and
`A₁ → ⟨A₁⟩ | a`. For every positive charge `γ` of `G` both grammars are admissible (the copied one
at `γ∘φ`), and at every share vector of the copied grammar whose two copies carry the same row of
shares — a gated closed share vector on both arms — the copies agree on the full arm but not on the
cut arm: on the cut skeleton `A₀`'s reference to `A₁` leaves its component and is cut while `A₁`'s
reference to itself is kept, so the rows are `∝ (m_p/γ_p, m_a/γ_a)` at `A₀` and
`∝ (m_p/(γ_p + Γ̄), m_a/γ_a)` at `A₁`, with `Γ̄ > 0` the solved charge of the cut pricing at `A₁`.

Reading: the witness is `wholeCopyCutGrammar` (`false` is `s`, `true` is `A`; production `false` of
`A` is `⟨A⟩`, `true` is `a`), the copied grammar `wholeCopyCutCopied` and the refinement
`wholeCopyCutRefinement`; `γ∘φ` is `pullProdFun γ`; "the same row of shares" and "agree" are
read as in `agreesAt_duplicate_repricedOutput`, whose conclusion holds here on the full arm and
fails at `A` on the cut arm (`cutIf true`). The share vector (positive) is what makes both rows'
entries positive; at a closed share vector with `m_p = 0` both rows are `(0, 1)`. -/
theorem witness_wholeCopyCutGrammar_not_agreesAt_cut :
    ∀ γ : wholeCopyCutGrammar.ProdFun, wholeCopyCutGrammar.IsPositiveCharge γ →
      wholeCopyCutGrammar.IsAdmissibleGrammar false γ ∧
      wholeCopyCutCopied.IsAdmissibleGrammar (Skeleton.dupStart true Bool Bool.false_ne_true)
        (wholeCopyCutRefinement.pullProdFun γ) ∧
      ∀ m' : wholeCopyCutCopied.ProdFun, wholeCopyCutCopied.IsShareVector m' →
        (∀ (j j' : Bool) (p : wholeCopyCutGrammar.Production true),
          m' (Sum.inr j) p = m' (Sum.inr j') p) →
        wholeCopyCutCopied.IsGatedClosedShare m' ∧
        (wholeCopyCutCopied.cutIf true).IsGatedClosedShare m' ∧
        wholeCopyCutRefinement.AgreesAt (wholeCopyCutRefinement.fiberTotal
          (wholeCopyCutCopied.repricedOutput
            (wholeCopyCutRefinement.pullProdFun γ) m')) true ∧
        ¬ wholeCopyCutRefinement.AgreesAt (wholeCopyCutRefinement.fiberTotal
          ((wholeCopyCutCopied.cutIf true).repricedOutput
            (wholeCopyCutRefinement.pullProdFun γ) m')) true := by
  exact WholeCopyCutWitness.copies_cut_witness

/-- **E-VI-35′, the cut-arm witness: the tied refinement does not price to the uniform
refinement** (VI.35′, for VI.35(b)'s restriction of the refined shares' closed form at `γ∘φ` to the
full arm for copies made whole; a witness grammar). On the witness of
`witness_wholeCopyCutGrammar_not_agreesAt_cut`, for every positive charge `γ` of `G` and every share
vector `m` of `G` (a gated closed share vector of the cut skeleton), the refined shares in closed
form, `m♯_{p'} = m_p·n_{R'}/(n_R·k_{R'}(p))` (here `m` itself at both copies), are a gated closed
share vector of the cut skeleton of the copied grammar, but at `γ∘φ` its cut pricing output is not
the uniform refinement of `P_{γ,m}` on the cut arm: at `A₀` it is `∝ (m_p/γ_p, m_a/γ_a)` while the
uniform refinement carries `A`'s row `∝ (m_p/(γ_p + Γ̄), m_a/γ_a)`, `Γ̄ > 0` the solved charge of
the cut pricing of `G` at `A`.

Reading: the closed form is `Coarsening.tiedShareLift`, the uniform refinement `spreadRows`, the
output `repricedOutput` of the priced skeleton `cutIf true` of each grammar;
`tiedShareLift_spreadRows`'s equation holds on the full arm and fails here on the cut arm. By the
uniqueness in `refinedShares_theory`, the refined shares at `γ∘φ` on the cut arm are therefore not
the closed form. -/
theorem witness_wholeCopyCutGrammar_tiedShareLift_ne_spreadRows :
    ∀ γ : wholeCopyCutGrammar.ProdFun, wholeCopyCutGrammar.IsPositiveCharge γ →
      ∀ m : wholeCopyCutGrammar.ProdFun, wholeCopyCutGrammar.IsShareVector m →
        (wholeCopyCutGrammar.cutIf true).IsGatedClosedShare m ∧
        (wholeCopyCutCopied.cutIf true).IsGatedClosedShare
          (wholeCopyCutRefinement.tiedShareLift m) ∧
        (wholeCopyCutCopied.cutIf true).repricedOutput
            (wholeCopyCutRefinement.pullProdFun γ)
            (wholeCopyCutRefinement.tiedShareLift m) ≠
          wholeCopyCutRefinement.spreadRows
            ((wholeCopyCutGrammar.cutIf true).repricedOutput γ m) := by
  exact WholeCopyCutWitness.tied_cut_witness

/-! ### VI.36 — the wall: the pricing at a non-productive face -/

/-- **E-VI-36 (a), the charges diverge** (VI.36(a); either arm by clause (C)). Let
`G` be admissible at `s` with charge `γ`, `m^cl` a closed share vector whose support is not
productive on the priced skeleton, and `m^{(t)}` share vectors converging to `m^cl`.
Then `max_R Γ̄_t(R) → ∞`.

Reading: `Γ̄_t` is `(G.cutIf cut).chargedLfp γ (m t)` (the from-zero solve of the priced skeleton:
`G` on the full arm, `G_cut` with `γ` the cut charge on the cut arm); `max_R` is `⨆ R`; "the support
is not productive" is non-productivity of the masked skeleton `maskSub` of `supportMask m^cl` on the
priced skeleton: this is I.24(c)'s condition on the whole skeleton, not the gate of I.23, which can
pass such a face when its unproductive rules are not reached from the start; non-productivity on
`G_cut` and on `G` agree. Sequences are indexed by `ℕ`. -/
theorem tendsto_iSup_chargedLfp_cutIf_of_not_productive_maskSub {V : Type*} [Fintype V] [DecidableEq
    V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mbar : G.ProdFun)
    (hmbar : G.IsClosedShare mbar)
    (hface : ¬ ((G.cutIf cut).maskSub
      ((G.cutIf cut).supportOf mbar hmbar.2.isKeptSet_supportMask)).Productive)
    (m : ℕ → G.ProdFun) (hm : ∀ t, G.IsShareVector (m t)) (hlim : Tendsto m atTop (𝓝 mbar)) :
    Tendsto (fun t => ⨆ R, (G.cutIf cut).chargedLfp γ (m t) R) atTop atTop := by
  exact (G.cutIf cut).tendsto_iSup_chargedLfp_atTop_of_not_productive_maskSub
    (G.cutIf_productive cut hadm.productive) γ
    (fun R p => hadm.charge_pos R p) mbar hmbar (fun t => (hm t).1) hlim hface

/-- **E-VI-36 (b), limit points exist** (VI.36(b), first sentence; either arm by clause (C)). The
tables `P_t` have at least one limit point.

Reading: `P_t` is the drawn rows `G.drawnChart cut γ (m t)` (the pricing output of the priced
skeleton, read on the productions of `G`); a limit point of the sequence is a cluster point
`MapClusterPt Q atTop`, in the product topology on `G.ProdFun` (equivalently, in this first
countable space, the limit of a subsequence).

Widened: the closed share vector `m^cl`, the convergence `m^{(t)} → m^cl` and the support that
is not productive are not needed: the tables of every sequence of share vectors of an admissible
grammar have a limit point. -/
theorem exists_mapClusterPt_drawnChart {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s :
    V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    (m : ℕ → G.ProdFun) (hm : ∀ t, G.IsShareVector (m t)) :
    ∃ Q : G.ProdFun, MapClusterPt Q atTop (fun t => G.drawnChart cut γ (m t)) := by
  exact Skeleton.exists_mapClusterPt_drawnChart hadm cut hm

/-- **E-VI-36 (b), every limit point is a proper table** (VI.36(b); either arm by clause (C)).
Every limit point `Q` of the tables `P_t` is a proper table: nonnegative rows summing
to one.

Reading: `P_t`, limit points as in `exists_mapClusterPt_drawnChart`; "proper table" is
`G.IsProperLaw Q` (on `G`, a skeleton, every row sums to one).

Widened: the closed share vector `m^cl`, the convergence `m^{(t)} → m^cl` and the support that
is not productive are not needed: every limit point of the tables of any sequence of share vectors
is proper. -/
theorem isProperLaw_of_mapClusterPt_drawnChart {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    (m : ℕ → G.ProdFun) (hm : ∀ t, G.IsShareVector (m t)) (Q : G.ProdFun)
    (hQ : MapClusterPt Q atTop (fun t => G.drawnChart cut γ (m t))) :
    G.IsProperLaw Q := by
  exact Skeleton.isProperLaw_of_mapClusterPt_drawnChart hadm cut hm hQ

/-- **E-VI-36 (b), every limit point is critical** (VI.36(b); either arm by clause (C)). Under the
hypotheses of `tendsto_iSup_chargedLfp_cutIf_of_not_productive_maskSub`, every limit point `Q` of
the tables `P_t` has `ρ(M_Q) = 1`: neither subcritical nor supercritical.

Reading: `P_t`, limit points as in `exists_mapClusterPt_drawnChart`; `M_Q(R,S) = Σ_p Q(p|R) c_p(S)`
is `G.meanMatrix Q` and `ρ` is `Matrix.realRadius` (the real spectral radius through the
complexification). The radius is read on `G` on both arms (clause (C3) through I.22: `ρ` on `G` is
the largest component radius, which is the radius of the cut mean matrix). -/
theorem realRadius_meanMatrix_eq_one_of_mapClusterPt_drawnChart {V : Type*} [Fintype V] [DecidableEq
    V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mbar : G.ProdFun)
    (hmbar : G.IsClosedShare mbar)
    (hface : ¬ ((G.cutIf cut).maskSub
      ((G.cutIf cut).supportOf mbar hmbar.2.isKeptSet_supportMask)).Productive)
    (m : ℕ → G.ProdFun) (hm : ∀ t, G.IsShareVector (m t)) (hlim : Tendsto m atTop (𝓝 mbar))
    (Q : G.ProdFun) (hQ : MapClusterPt Q atTop (fun t => G.drawnChart cut γ (m t))) :
    Matrix.realRadius (G.meanMatrix Q) = 1 := by
  exact Skeleton.realRadius_meanMatrix_eq_one_of_mapClusterPt_drawnChart hadm cut hmbar hface hm
    hlim hQ

/-- **E-VI-36 (b), no limit point is a pricing output** (VI.36(b), "in particular"). Under the
hypotheses of `tendsto_iSup_chargedLfp_cutIf_of_not_productive_maskSub`, no limit point `Q` of the
tables `P_t` is a pricing output of any share vector at any charge.

Reading: `P_t`, limit points as in `exists_mapClusterPt_drawnChart`; "a pricing output of a share
vector `m'` at a charge `γ'`" is `pricingOutput γ' m' Γ` of a priced skeleton `G.cutIf cut'` at a
fixed point `Γ` of its charged operator (`IsNonnegFixedPoint`), the form of
`pricingOutput_ne_of_not_isSubcriticalLaw`.

Widened: the arm `cut'` of the pricing output is quantified independently of the arm `cut` of the
approach (both readings of "any pricing", a full one and a cut one), and every fixed point is
covered, not only the from-zero one. -/
theorem pricingOutput_ne_of_mapClusterPt_drawnChart {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mbar : G.ProdFun)
    (hmbar : G.IsClosedShare mbar)
    (hface : ¬ ((G.cutIf cut).maskSub
      ((G.cutIf cut).supportOf mbar hmbar.2.isKeptSet_supportMask)).Productive)
    (m : ℕ → G.ProdFun) (hm : ∀ t, G.IsShareVector (m t)) (hlim : Tendsto m atTop (𝓝 mbar))
    (Q : G.ProdFun) (hQ : MapClusterPt Q atTop (fun t => G.drawnChart cut γ (m t))) :
    ∀ (cut' : Bool) (γ' m' : G.ProdFun), G.IsPositiveCharge γ' → G.IsShareVector m' →
      ∀ Γ : V → ℝ, (G.cutIf cut').IsNonnegFixedPoint γ' m' Γ →
        (G.cutIf cut').pricingOutput γ' m' Γ ≠ Q := by
  exact Skeleton.pricingOutput_ne_of_mapClusterPt_drawnChart hadm cut hmbar hface hm hlim hQ

/-- **E-VI-36 (c), witness: share zero is not probability zero** (VI.36(c), witness; a witness
grammar). On `S → ⟨S⟩⟨S⟩ | a` at the unit charge (admissible), the closed share vector `(2, 0)` has
a support `{⟨S⟩⟨S⟩}` that is not productive; along every sequence of share vectors with `m_a → 0`
(so `m^{(t)} → (2, 0)`, `m_{⟨S⟩⟨S⟩} → 2`) the rows converge to `(P(⟨S⟩⟨S⟩|S), P(a|S)) = (1/2, 1/2)`,
the critical table (`ρ(M_Q) = 1`): the vanished production `a` keeps probability `1/2` in the limit.
What a limit point has to satisfy in general is E-VI-37 (a); it is not determined by the closed
share vector alone, since two sequences with the same limit can have different limit tables
(`witness_wallTwoTablesGrammar_isWallLimitPair`).

Reading: the skeleton is the library `DiversityDivergence.doubleStayExitGraph` on `Fin 1`
(production `0` the stay `⟨S⟩⟨S⟩`, production `1` the exit `a`); the unit charge is `unitCharge`
(both productions charged `1`); `(2, 0)` is `DiversityDivergence.doubleStayShares 0`; the rows are
`chart` at the unit charge (full arm: a one-rule skeleton is its own cut); the critical table is
`fun _ _ => 1/2`, its radius `Matrix.realRadius` of `meanMatrix`. -/
theorem witness_doubleStayExitGraph_critical_limit :
    DiversityDivergence.doubleStayExitGraph.IsAdmissibleGrammar 0
      DiversityDivergence.doubleStayExitGraph.unitCharge ∧
    DiversityDivergence.doubleStayExitGraph.IsClosedShare
      (DiversityDivergence.doubleStayShares 0) ∧
    ¬ (DiversityDivergence.doubleStayExitGraph.maskSub
      DiversityDivergence.isClosedShare_doubleStayShares_zero.support).Productive ∧
    Matrix.realRadius (DiversityDivergence.doubleStayExitGraph.meanMatrix
      (fun _ _ => (1 / 2 : ℝ))) = 1 ∧
    ∀ m : ℕ → DiversityDivergence.doubleStayExitGraph.ProdFun,
      (∀ t, DiversityDivergence.doubleStayExitGraph.IsShareVector (m t)) →
      Tendsto (fun t => m t 0 1) atTop (𝓝 0) →
      Tendsto m atTop (𝓝 (DiversityDivergence.doubleStayShares 0)) ∧
      Tendsto (fun t => DiversityDivergence.doubleStayExitGraph.chart
        DiversityDivergence.doubleStayExitGraph.unitCharge (m t) 0 0) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun t => DiversityDivergence.doubleStayExitGraph.chart
        DiversityDivergence.doubleStayExitGraph.unitCharge (m t) 0 1) atTop (𝓝 (1 / 2)) := by
  exact DiversityDivergence.doubleStayExitGraph_critical_limit

open WallOutputOscillationWitness in
/-- **E-VI-36(c), witness: the pricing outputs in closed form** (VI.36(c); a witness grammar). On
`S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩ | a`, `B → ⟨B⟩ | b` at the unit charge, with the shares at which `A` has
solved charge `x > 1` and `B` has solved charge `y > 1`, equal at `S`: `S → ⟨A⟩` has probability
`(1 + y)/(2 + x + y)`, `S → ⟨B⟩` has `(1 + x)/(2 + x + y)`, `a` has `1/x` and `b` has `1/y`.

Reading: the shares are `WallOutputOscillationWitness.shares x y`, `(2 − 2/x², 2/x²)` at `A` and
`(2 − 2/y², 2/y²)` at `B`; the rules `S, A, B` are `0, 1, 2`, the production `true` of `S` is `⟨A⟩`.
-/
theorem witness_twoLoopSkeleton_chart_shares {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    twoLoopSkeleton.chart twoLoopSkeleton.unitCharge (shares x y) 0 (true : Bool) =
        (1 + y) / (2 + x + y) ∧
      twoLoopSkeleton.chart twoLoopSkeleton.unitCharge (shares x y) 0 (false : Bool) =
        (1 + x) / (2 + x + y) ∧
      twoLoopSkeleton.chart twoLoopSkeleton.unitCharge (shares x y) 1 (false : Bool) = 1 / x ∧
      twoLoopSkeleton.chart twoLoopSkeleton.unitCharge (shares x y) 2 (false : Bool) = 1 / y := by
  exact chart_shares hx hy

open WallOutputOscillationWitness in
/-- **E-VI-36(c), witness: shares that converge, outputs that do not** (VI.36(c); a witness
grammar). On the same skeleton at the unit charge there are a closed share vector whose support is
not productive and share vectors tending to it along which the pricing outputs converge to no table:
the probability of `S → ⟨A⟩` tends to `1/2` along the even indices and to `1/3` along the odd ones.
The probabilities of `a` and `b` tend to zero, so every limit point has a zero. A limit point is
therefore not a function of the closed share vector.

Reading: as in `witness_twoLoopSkeleton_chart_shares`. -/
theorem witness_twoLoopSkeleton_tendsto_and_not_tendsto_chart :
    ∃ (mbar : twoLoopSkeleton.ProdFun) (hmbar : twoLoopSkeleton.IsClosedShare mbar)
      (m : ℕ → twoLoopSkeleton.ProdFun),
      ¬ (twoLoopSkeleton.maskSub hmbar.support).Productive ∧
      (∀ t, twoLoopSkeleton.IsShareVector (m t)) ∧ Tendsto m atTop (𝓝 mbar) ∧
      Tendsto (fun k => twoLoopSkeleton.chart twoLoopSkeleton.unitCharge (m (2 * k)) 0
        (true : Bool)) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun k => twoLoopSkeleton.chart twoLoopSkeleton.unitCharge (m (2 * k + 1)) 0
        (true : Bool)) atTop (𝓝 (1 / 3)) ∧
      Tendsto (fun t => twoLoopSkeleton.chart twoLoopSkeleton.unitCharge (m t) 1
        (false : Bool)) atTop (𝓝 0) ∧
      Tendsto (fun t => twoLoopSkeleton.chart twoLoopSkeleton.unitCharge (m t) 2
        (false : Bool)) atTop (𝓝 0) ∧
      ¬ ∃ Q : twoLoopSkeleton.ProdFun,
        Tendsto (fun t => twoLoopSkeleton.chart twoLoopSkeleton.unitCharge (m t)) atTop
          (𝓝 Q) := by
  exact exists_shares_tendsto_and_not_tendsto_chart

/-! ### Definitions for VI.37 and VI.38: directions, wall limit pairs, masks on a set of rules -/

section WallDirections

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The direction `Γ/|Γ|` of a vector on rules, `|Γ| := Σ_R Γ(R)`. JUNK VALUE: `0` when `|Γ| = 0`.
-/
noncomputable def chargeDirection (Γ : V → ℝ) : V → ℝ := fun R => Γ R / ∑ S, Γ S

/-- **A wall limit pair** `(Q, y)` at the wall point `m^cl` (the conclusion of VI.37(a)): `y ≥ 0`,
`|y| = 1`, `M_Q y = y`, and `m^cl_p = n_R Q(p|R) (Σ_S c_p(S) y(S)) / y(R)` at every rule with
`y(R) > 0`. -/
def IsWallLimitPair (G : Skeleton V) (mbar Q : G.ProdFun) (y : V → ℝ) : Prop :=
  (∀ R, 0 ≤ y R) ∧ ∑ R, y R = 1 ∧ G.meanMatrix Q *ᵥ y = y ∧
    ∀ R, 0 < y R → ∀ p : G.Production R, mbar R p = wallShare G Q y R p

/-- The mask of a share vector `m` restricted to the rules of `C`: its support at the rules of
`C`, every production elsewhere. -/
noncomputable def supportMaskOn (G : Skeleton V) (m : G.ProdFun) (C : Finset V) :
    (R : V) → Finset (G.Production R) :=
  fun R => if R ∈ C then G.supportMask m R else Finset.univ

end WallDirections

/-! ### VI.37 — every limit table at a wall point has the wall point as its size-biased law -/

/-- **E-VI-37 (a), the pairs have limit points** (VI.37(a), first clause; either arm by clause
(C)). Under the hypotheses of `tendsto_iSup_chargedLfp_cutIf_of_not_productive_maskSub`, the pairs
`(P_t, Γ̄_t/|Γ̄_t|)` have a limit point.

Reading: `P_t` is `G.drawnChart cut γ (m t)`, `Γ̄_t` the from-zero solve of the priced
skeleton, `Γ̄_t/|Γ̄_t|` is `chargeDirection`; a limit point is a cluster point in
`G.ProdFun × (V → ℝ)`.

Widened: the closed share vector, the convergence and the support that is not productive are
not needed: the tables lie in a product of simplices and the directions in a simplex. -/
theorem exists_mapClusterPt_drawnChart_direction {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    (m : ℕ → G.ProdFun) (hm : ∀ t, G.IsShareVector (m t)) :
    ∃ Qy : G.ProdFun × (V → ℝ), MapClusterPt Qy atTop (fun t => (G.drawnChart cut γ (m t),
      chargeDirection ((G.cutIf cut).chargedLfp γ (m t)))) := by
  exact Skeleton.exists_mapClusterPt_drawnChart_direction hadm cut hm

/-- **E-VI-37 (a), every limit point is a wall limit pair** (VI.37(a); either arm by clause (C)).
Let `G`, `γ`, `m^cl`, `m^{(t)}` be as in `tendsto_iSup_chargedLfp_cutIf_of_not_productive_maskSub`.
At every limit point `(Q, y)` of the pairs `(P_t, Γ̄_t/|Γ̄_t|)`: `y ≥ 0`, `|y| = 1`, `M_Q y = y`,
and at every rule `R` with `y(R) > 0` and every `p ∈ out(R)`, `m^cl_p = n_R Q(p|R) (Σ_S c_p(S) y(S))
/ y(R)`; and `m^cl` vanishes at every production of such a rule that references no rule where `y` is
positive.

Reading: limit points as in `exists_mapClusterPt_drawnChart_direction`; the conclusion is
`IsWallLimitPair` of the priced skeleton (clause (C3): on the cut arm `M_Q` and `c_p(S)` are those
of `G_cut`, since the share map `m_p = n_R P_t(p|R) Γ̄_t(p)/Γ̄_t(R)` and the fixed point `Γ̄_t = d_t
+ M_{P_t} Γ̄_t` are those of the priced skeleton). "The share vector of `Q`'s size-biased production
law in the direction `y`" is `wallShare`; its identification with I.D25 when `y` is a Perron vector
of a block is `eq_sizeBiasedShares_of_mapClusterPt_wall`. No uniqueness of a Perron vector is
assumed: reducible faces included. -/
theorem isWallLimitPair_of_mapClusterPt {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s
    : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mbar : G.ProdFun)
    (hmbar : G.IsClosedShare mbar)
    (hface : ¬ ((G.cutIf cut).maskSub
      ((G.cutIf cut).supportOf mbar hmbar.2.isKeptSet_supportMask)).Productive)
    (m : ℕ → G.ProdFun) (hm : ∀ t, G.IsShareVector (m t)) (hlim : Tendsto m atTop (𝓝 mbar))
    (Q : G.ProdFun) (y : V → ℝ)
    (hQy : MapClusterPt (Q, y) atTop (fun t => (G.drawnChart cut γ (m t),
      chargeDirection ((G.cutIf cut).chargedLfp γ (m t))))) :
    IsWallLimitPair (G.cutIf cut) mbar Q y ∧
    ∀ R, 0 < y R → ∀ p : G.Production R, (∀ S, (G.cutIf cut).mult R p S ≠ 0 → y S = 0) →
      mbar R p = 0 := by
  exact Skeleton.isWallLimitPair_of_mapClusterPt hadm cut hmbar hface hm hlim hQy

/-- **E-VI-37 (a), the size-biased reading** (VI.37(a), "I.D25 when `y` is a Perron vector of a
block of `Q`"; either arm by clause (C)). Under the hypotheses of `isWallLimitPair_of_mapClusterPt`,
if the limit table `Q` is strictly positive and the limit direction `y` is a right Perron vector of
the block of `M_Q` on a cyclic component `C` and vanishes off `C`, then at the rules of `C` the wall
point is the share vector of the size-biased production law of `Q` at `C`: `m^cl = m^sb_C(Q)` there.

Reading: `m^sb_C(Q)` is `Skeleton.sizeBiasedShares` (I.D25) of the priced skeleton; "a Perron vector
of a block" is `IsRightPerronVectorOn` on `C` together with `y = 0` off `C` (a vector positive below
`C` would add references out of `C` to the wall share, which I.D25 does not read). I.D25 asks `Q`
strictly positive (`IsPositiveLaw`); a limit table need not be. -/
theorem eq_sizeBiasedShares_of_mapClusterPt_wall {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mbar : G.ProdFun)
    (hmbar : G.IsClosedShare mbar)
    (hface : ¬ ((G.cutIf cut).maskSub
      ((G.cutIf cut).supportOf mbar hmbar.2.isKeptSet_supportMask)).Productive)
    (m : ℕ → G.ProdFun) (hm : ∀ t, G.IsShareVector (m t)) (hlim : Tendsto m atTop (𝓝 mbar))
    (Q : G.ProdFun) (y : V → ℝ)
    (hQy : MapClusterPt (Q, y) atTop (fun t => (G.drawnChart cut γ (m t),
      chargeDirection ((G.cutIf cut).chargedLfp γ (m t)))))
    (hQ : G.IsPositiveLaw Q) (C : Finset V) (hC : C ∈ Condensation.cycComponents (G.cutIf cut))
    (hy : (G.cutIf cut).IsRightPerronVectorOn Q C y) (hyC : ∀ R, R ∉ C → y R = 0) :
    ∀ R ∈ C, ∀ p : G.Production R, mbar R p = (G.cutIf cut).sizeBiasedShares Q C R p := by
  exact Skeleton.eq_sizeBiasedShares_of_mapClusterPt_wall hadm cut hmbar hface hm hlim hQy hQ hC hy
    hyC

/-- **E-VI-37 (b), what a wall point and a direction fix** (VI.37(b); either arm by clause (C)).
Under the hypotheses of `isWallLimitPair_of_mapClusterPt`, given the limit direction `y`, the rows
of the limit table `Q` at the productions that reference a rule where `y` is positive are determined
by `m^cl`: `Q(p|R) = m^cl_p y(R) / (n_R Σ_S c_p(S) y(S))`. That the mass `Q` puts on the other
productions, and `y` itself, are not determined by `m^cl` is the witness
`witness_wallTwoTablesGrammar_isWallLimitPair` (two limit tables at one wall point, with different
exits and directions).

Reading: limit points, the arm and `c_p(S)` as in `isWallLimitPair_of_mapClusterPt`; "determined by
`m^cl`" is the explicit formula in `m^cl` and `y`. -/
theorem eq_div_of_mapClusterPt_wall {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mbar : G.ProdFun)
    (hmbar : G.IsClosedShare mbar)
    (hface : ¬ ((G.cutIf cut).maskSub
      ((G.cutIf cut).supportOf mbar hmbar.2.isKeptSet_supportMask)).Productive)
    (m : ℕ → G.ProdFun) (hm : ∀ t, G.IsShareVector (m t)) (hlim : Tendsto m atTop (𝓝 mbar))
    (Q : G.ProdFun) (y : V → ℝ)
    (hQy : MapClusterPt (Q, y) atTop (fun t => (G.drawnChart cut γ (m t),
      chargeDirection ((G.cutIf cut).chargedLfp γ (m t))))) :
    ∀ R, ∀ p : G.Production R, (∃ S, (G.cutIf cut).mult R p S ≠ 0 ∧ 0 < y S) →
      Q R p = mbar R p * y R / (G.n R * ∑ S, ((G.cutIf cut).mult R p S : ℝ) * y S) := by
  exact Skeleton.eq_div_of_mapClusterPt_wall hadm cut hmbar hface hm hlim hQy

/-- **Witness skeleton** `A → ⟨A⟩⟨B⟩ | ⟨B⟩ | a`, `B → ⟨A⟩ | b` on `Fin 2` (`A = 0`, `B = 1`): at `A`
production `0` is `⟨A⟩⟨B⟩`, `1` is `⟨B⟩`, `2` is `a`; at `B` production `0` is `⟨A⟩`, `1` is `b`.
The statements named `witness_wallTwoTablesGrammar_…` are about it. -/
def wallTwoTablesGrammar : Skeleton (Fin 2) where
  Production R := Fin (if R = 0 then 3 else 2)
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S :=
    if R = 0 then (if p.val = 0 then 1 else if p.val = 1 then (if S = 1 then 1 else 0) else 0)
    else (if p.val = 0 ∧ S = 0 then 1 else 0)
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The wall point `A (21/10, 9/10, 0)`, `B (2, 0)` on `wallTwoTablesGrammar`. -/
noncomputable def wallTwoTablesWall : wallTwoTablesGrammar.ProdFun := fun R p =>
  if R = 0 then (if p.val = 0 then 21 / 10 else if p.val = 1 then 9 / 10 else 0)
  else (if p.val = 0 then 2 else 0)

/-- The first critical table `A (21/50, 9/20, 13/100)`, `B (2/3, 1/3)` on `wallTwoTablesGrammar`. -/
noncomputable def wallTwoTablesFirstTable : wallTwoTablesGrammar.ProdFun := fun R p =>
  if R = 0 then (if p.val = 0 then 21 / 50 else if p.val = 1 then 9 / 20 else 13 / 100)
  else (if p.val = 0 then 2 / 3 else 1 / 3)

/-- The second critical table `A (7/18, 3/8, 17/72)`, `B (4/5, 1/5)` on `wallTwoTablesGrammar`. -/
noncomputable def wallTwoTablesSecondTable : wallTwoTablesGrammar.ProdFun := fun R p =>
  if R = 0 then (if p.val = 0 then 7 / 18 else if p.val = 1 then 3 / 8 else 17 / 72)
  else (if p.val = 0 then 4 / 5 else 1 / 5)

/-- **E-VI-37 (c), witness: two critical tables at one wall point** (VI.37(c); a witness grammar).
On `A → ⟨A⟩⟨B⟩ | ⟨B⟩ | a`, `B → ⟨A⟩ | b`, the wall point `A (21/10, 9/10, 0)`, `B (2, 0)` is a
closed share vector whose support is not productive, and the two critical tables `A (21/50, 9/20,
13/100)`, `B (2/3, 1/3)` (`y ∝ (1, 2/3)`) and `A (7/18, 3/8, 17/72)`, `B (4/5, 1/5)` (`y ∝ (1,
4/5)`) both meet VI.37(a) at this wall point, with different exits. Each is reached, at every
positive charge, by the share vectors of its own size tilts: as `x ↑ 1` those share vectors converge
to the wall point while the pairs `(Q^{(x)}, Γ̄_x/|Γ̄_x|)` converge to `(Q, y)` (VI.38(b)).

Reading: the skeleton is `wallTwoTablesGrammar`, the wall point `wallTwoTablesWall`, the tables
`wallTwoTablesFirstTable`, `wallTwoTablesSecondTable`; `y` is normalised to `|y| = 1`: `(3/5, 2/5)`
and `(5/9, 4/9)`. VI.37(a)'s conditions are `IsWallLimitPair`; the size tilt is `sizeTiltRows`, its
share vector `chartInv γ`, and the pair is read at that share vector (`chart`,
`chargedLfp`); the full arm (the witness is one component). "Different exits" is the exit
`a` (production `2` of `A`). -/
theorem witness_wallTwoTablesGrammar_isWallLimitPair :
    wallTwoTablesGrammar.IsClosedShare wallTwoTablesWall ∧
    ¬ (wallTwoTablesGrammar.maskSub WallTwoTablesWitness.isClosedShare_wall.support).Productive ∧
    IsWallLimitPair wallTwoTablesGrammar wallTwoTablesWall wallTwoTablesFirstTable ![3 / 5, 2 / 5] ∧
    IsWallLimitPair wallTwoTablesGrammar wallTwoTablesWall wallTwoTablesSecondTable ![5 / 9, 4 / 9]
        ∧
    (∀ p : wallTwoTablesGrammar.Production 0, p.val = 2 →
      wallTwoTablesFirstTable 0 p ≠ wallTwoTablesSecondTable 0 p) ∧
    ∀ γ : wallTwoTablesGrammar.ProdFun, wallTwoTablesGrammar.IsPositiveCharge γ →
      wallTwoTablesGrammar.IsAdmissibleGrammar 0 γ ∧
      Tendsto (fun x => wallTwoTablesGrammar.chartInv γ
          (wallTwoTablesGrammar.sizeTiltRows wallTwoTablesFirstTable x)) (𝓝[<] 1) (𝓝
              wallTwoTablesWall) ∧
      Tendsto (fun x => (wallTwoTablesGrammar.chart γ (wallTwoTablesGrammar.chartInv γ
          (wallTwoTablesGrammar.sizeTiltRows wallTwoTablesFirstTable x)),
          chargeDirection (wallTwoTablesGrammar.chargedLfp γ (wallTwoTablesGrammar.chartInv γ
            (wallTwoTablesGrammar.sizeTiltRows wallTwoTablesFirstTable x)))))
        (𝓝[<] 1) (𝓝 (wallTwoTablesFirstTable, ![3 / 5, 2 / 5])) ∧
      Tendsto (fun x => wallTwoTablesGrammar.chartInv γ
          (wallTwoTablesGrammar.sizeTiltRows wallTwoTablesSecondTable x)) (𝓝[<] 1) (𝓝
              wallTwoTablesWall) ∧
      Tendsto (fun x => (wallTwoTablesGrammar.chart γ (wallTwoTablesGrammar.chartInv γ
          (wallTwoTablesGrammar.sizeTiltRows wallTwoTablesSecondTable x)),
          chargeDirection (wallTwoTablesGrammar.chargedLfp γ (wallTwoTablesGrammar.chartInv γ
            (wallTwoTablesGrammar.sizeTiltRows wallTwoTablesSecondTable x)))))
        (𝓝[<] 1) (𝓝 (wallTwoTablesSecondTable, ![5 / 9, 4 / 9])) := by
  exact WallTwoTablesWitness.wall_two_tables_witness

/-! ### VI.38 — every critical law sits on the wall; the closure of the chart's image -/

/-- **E-VI-38 (a), the wall points** (VI.38(a)). At every cyclic component `C` of a strictly
positive table `Q`, `m^sb_C(Q)` is a closed share vector of the rules of `C` (nonnegative, summing
to `n_R` at every `R ∈ C`), free of the charge, whose support is not productive: a point of the
wall.

Reading: `m^sb_C(Q)` is `Skeleton.sizeBiasedShares` (I.D25), a production function read at the
rules of `C`; "free of the charge" is that its definition takes no charge; "its support is not
productive" is non-productivity of the masked skeleton `maskSub (supportMaskOn …)` that keeps the
support of `m^sb_C(Q)` at the rules of `C` and every production elsewhere (the rules of `C` are not
productive).

Widened: in the chapter's usual setting `C` is a critical component of a proper, strictly positive,
critical law on an admissible grammar; the statement holds at every cyclic component of every
strictly positive table on every skeleton (I.44(a)'s setting): properness, criticality and
admissibility are not assumed. -/
theorem not_productive_maskSub_supportMaskOn_sizeBiasedShares {V : Type*} [Fintype V] [DecidableEq
    V] (G : Skeleton V) (Q : G.ProdFun)
    (hQ : G.IsPositiveLaw Q) (C : Finset V) (hC : C ∈ Condensation.cycComponents G) :
    (∀ R ∈ C, ∀ p : G.Production R, 0 ≤ G.sizeBiasedShares Q C R p) ∧
    (∀ R ∈ C, ∑ p : G.Production R, G.sizeBiasedShares Q C R p = G.n R) ∧
    ¬ (G.maskSub ⟨supportMaskOn G (G.sizeBiasedShares Q C) C,
      Skeleton.isKeptSet_ite_supportMask_sizeBiasedShares hQ hC⟩).Productive := by
  exact ⟨fun _ hR p => Skeleton.sizeBiasedShares_nonneg hQ hC hR p,
    fun _ hR => Skeleton.sum_sizeBiasedShares hQ hC hR,
    Skeleton.not_productive_maskSub_ite_supportMask_sizeBiasedShares hQ hC⟩

/-- **E-VI-38 (b), the safe tilts and their rows** (VI.38, preamble and (b), first clause; either
arm by clause (C)). Let `G` be admissible at `s` with charge `γ` and `Q` proper, strictly positive
and critical on `G`. Its size tilts `Q^{(x)}`, `0 < x < 1`, are safe (proper, strictly positive,
subcritical), and as `x ↑ 1`, `Q^{(x)} → Q` row by row.

Reading: critical is `ρ(M_Q) = 1` (`Matrix.realRadius`; I.42(b)); the size tilt is
`G.sizeTiltRows Q x` (I.38); `x ↑ 1` is the filter `𝓝[<] 1`. The rows do not depend on the charge
or the arm. -/
theorem sizeTiltRows_safe_and_tendsto_nhdsLT_one {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (Q : G.ProdFun) (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) (hcrit : Matrix.realRadius (G.meanMatrix Q) = 1) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, G.IsProperLaw (G.sizeTiltRows Q x) ∧
      G.IsPositiveLaw (G.sizeTiltRows Q x) ∧ G.IsSubcriticalLaw (G.sizeTiltRows Q x)) ∧
    ∀ R (p : G.Production R), Tendsto (fun x => G.sizeTiltRows Q x R p) (𝓝[<] 1) (𝓝 (Q R p)) := by
  exact ⟨fun _ hx => Skeleton.sizeTiltRows_safe_of_realRadius_le_one hadm.productive
    hQp hQ hcrit.le hx.1 hx.2, fun R p => tendsto_pi_nhds.1 (tendsto_pi_nhds.1
    (Skeleton.tendsto_sizeTiltRows_nhdsLT_one hadm.productive hQp hQ hcrit.le) R) p⟩

/-- **E-VI-38 (b)(i), no critical component below** (VI.38(b)(i); either arm by clause (C)). Under
the hypotheses of `sizeTiltRows_safe_and_tendsto_nhdsLT_one`, at every charge, at a rule `R` from
which no critical component of `Q` is reachable, `Q` is subcritical on the sub-skeleton reachable
from `R`, and the share vectors `m_x := χ_γ⁻¹(Q^{(x)})` converge at `R` to the chart's read-off of
`Q` on that sub-skeleton.

Reading: `m_x` is `(G.cutIf cut).chartInv γ (G.sizeTiltRows Q x)` (the read-off of the priced
skeleton, clause (C)); reachability, components and critical components are those of the priced
skeleton (`ReachesRule`, `IsCriticalComponent`); "subcritical on the sub-skeleton reachable from
`R`" is `ρ(M_Q|_A) < 1` on the component `A` of every rule reachable from `R`. The read-off of `Q`
on the sub-skeleton reachable from `R` is `(G.cutIf cut).chartInv γ Q` read at `R`: the Neumann
series of `Γ̄^γ_Q` is summed coordinate by coordinate (`Matrix.neumannSolve`), and its coordinates
at `R` and at the rules referenced from `R` involve only the rules reachable from `R`. -/
theorem cutIf_tendsto_chartInv_sizeTiltRows_of_not_reach_critical {V : Type*} [Fintype V]
    [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (Q : G.ProdFun)
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q)
    (hcrit : Matrix.realRadius (G.meanMatrix Q) = 1) (R : V)
    (hR : ∀ C, IsCriticalComponent (G.cutIf cut) Q C → ¬ ReachesComponent (G.cutIf cut) R C) :
    (∀ T, ReachesRule (G.cutIf cut) R T →
      ((G.cutIf cut).meanMatrix Q).componentRadius (Condensation.component (G.cutIf cut) T) < 1) ∧
    ∀ p : G.Production R, Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R p)
      (𝓝[<] 1) (𝓝 ((G.cutIf cut).chartInv γ Q R p)) := by
  exact Skeleton.cutIf_tendsto_chartInv_sizeTiltRows_of_not_reach_critical hadm cut hQp hQ hcrit hR

/-- **E-VI-38 (b)(ii), one maximal critical component** (VI.38(b)(ii); either arm by clause (C)).
Under the hypotheses of `sizeTiltRows_safe_and_tendsto_nhdsLT_one`, at every charge, at a rule `R`
for which exactly one critical component `C` of `Q` is maximal: there is a direction `y` with `y =
v^pf_C` on `C`, `y = 0` on the rules reachable from `R` from which `C` is not reachable, and `y|_A =
(I − M_Q|_A)⁻¹ Σ_{S below A} M_Q(·,S) y(S)` on every other component `A` reachable from `R` from
which `C` is reachable; for every such `y`, `m_x → n_R Q(p|R) (Σ_S c_p(S) y(S)) / y(R)` at every `p
∈ out(R)`; at the rules of `C` this limit is `m^sb_C(Q)`.

Reading: `m_x`, reachability and components as in
`cutIf_tendsto_chartInv_sizeTiltRows_of_not_reach_critical`; `y` is `IsWallDirection` (the resolvent
solve on `A` is written as the equation `y = M_Q y` it solves at the rules of `A`, which determines
`y` there because `A` is subcritical); the limit is `wallShare`; `m^sb_C(Q)` is `sizeBiasedShares`
of the priced skeleton. "For every such `y`" covers every scale of `v^pf_C`.

Kept, though the proof does not read it: that `C` is itself maximal. The hypothesis says that `C` is
the maximal critical component `R` reaches, and there is no other; that `C` is maximal follows from
there being no other. -/
theorem cutIf_wallDirection_limits {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (Q : G.ProdFun)
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q)
    (hcrit : Matrix.realRadius (G.meanMatrix Q) = 1) (R : V) (C : Finset V)
    (hC : IsUniqueMaximalCritical (G.cutIf cut) Q R C) :
    (∃ y : V → ℝ, IsWallDirection (G.cutIf cut) Q C R y) ∧
    (∀ y : V → ℝ, IsWallDirection (G.cutIf cut) Q C R y → ∀ p : G.Production R,
      Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] 1)
        (𝓝 (wallShare (G.cutIf cut) Q y R p))) ∧
    (R ∈ C → ∀ p : G.Production R,
      Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] 1)
        (𝓝 ((G.cutIf cut).sizeBiasedShares Q C R p))) := by
  exact Skeleton.cutIf_wallDirection_limits hadm cut hQp hQ hcrit hC

/-- **E-VI-38 (b)(iii), the share vectors converge to a closed share vector** (VI.38(b)(iii); either
arm by clause (C)). Under the hypotheses of `sizeTiltRows_safe_and_tendsto_nhdsLT_one`, at every
charge, `m_x` converges at every rule as `x ↑ 1`, whatever the number and the arrangement of the
critical components, and the limit is a closed share vector.

Reading: `m_x` as in `cutIf_tendsto_chartInv_sizeTiltRows_of_not_reach_critical`; the convergence is
in the product topology on `G.ProdFun`, that is, at every production. The value of the limit is
`cutIf_tendsto_chartInv_sizeTiltRows_of_not_reach_critical` where no critical component is
reachable, `cutIf_wallDirection_limits` where exactly one is maximal, and
`tendsto_chartInv_cutIf_sizeTiltRows_value` at every rule that reaches a critical component when no
critical component reaches another. It is not stated at a rule with two or more maximal critical
components when one critical component reaches another. -/
theorem exists_isClosedShare_tendsto_chartInv_cutIf_sizeTiltRows {V : Type*} [Fintype V]
    [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (Q : G.ProdFun)
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q)
    (hcrit : Matrix.realRadius (G.meanMatrix Q) = 1) :
    ∃ mbar : G.ProdFun, G.IsClosedShare mbar ∧
      Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x)) (𝓝[<] 1) (𝓝 mbar) := by
  exact Skeleton.exists_isClosedShare_tendsto_chartInv_cutIf_sizeTiltRows cut hadm.productive
    hadm.charge_pos hQp hQ hcrit.le

/-- **E-VI-38 (b)(iii), the limit when no critical component reaches another** (VI.38(b)(iii),
second part). It adds to `exists_isClosedShare_tendsto_chartInv_cutIf_sizeTiltRows` the value of
the limit.
Let `G` be the priced skeleton at the pricing on `G` (`cut = false`, `Skeleton.cutIf_false`;
the cut arm of clause (C) is `tendsto_chartInv_cutIf_sizeTiltRows_value`) and `Q` a critical law
(proper, strictly positive, `ρ(M_Q) = 1`) such that no critical component of `Q` reaches another.
There are strictly positive left and right Perron vectors `ℓ, v` of `M_Q` at eigenvalue one on every
critical component `C`; exactly one `β` on the rules has `β_S = ½·a_C·c̄_C·v_C(S)` on every critical
component `C`, `β_S = 0` at every rule that reaches no critical component, and
`β_R = Σ_p Q(p|R) Σ_S c_p(S) β_S` at every other rule; the second moment `B_C` is positive on every
critical component; and at every rule `R` that reaches a critical component, `β_R > 0` and for every
production `p` of `R`, `lim_{x↑1} m_x(p) = n_R Q(p|R) Σ_S c_p(S) β_S / β_R`.

Reading: `IsPerronData` is the strict positivity and the two eigen-equations of `ℓ, v` on each
critical component; `IsTiltSolvedChargeAmplitude` is the three displayed equations of `β`, where
`a_C = amplitude`, `c̄_C = meanChargePerNode` and `B_C = secondMoment` (with `d^γ` the
`outsideCharge`); "no critical component reaches another" is the hypothesis `hgen`; `m_x` is the
share read from the size tilt, `chartInv γ (sizeTiltRows Q x)`; "reaches a critical component" is
`ReachesCritical`; `n_R` is `G.n R`, `c_p(S)` is `G.mult R p S`. -/
theorem tendsto_chartInv_sizeTiltRows_generic_value_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (Q : G.ProdFun)
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q)
    (hcrit : (G.meanMatrix Q).realRadius = 1)
    (hgen : ∀ C C', IsCriticalComponent G Q C → IsCriticalComponent G Q C' → C ≠ C' →
      ¬ ∃ T ∈ C, ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T') :
    ∃ ℓ v β : V → ℝ, IsPerronData G Q ℓ v ∧ IsTiltSolvedChargeAmplitude G γ Q ℓ v β ∧
      (∀ β', IsTiltSolvedChargeAmplitude G γ Q ℓ v β' → β' = β) ∧
      (∀ C, IsCriticalComponent G Q C → 0 < G.secondMoment Q C ℓ v) ∧
      ∀ {R : V}, G.ReachesCritical Q R → 0 < β R ∧ ∀ p : G.Production R,
          Tendsto (fun x => G.chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] 1)
            (𝓝 ((G.n R : ℝ) * Q R p * (∑ S, (G.mult R p S : ℝ) * β S) / β R)) := by
  exact Skeleton.tendsto_chartInv_sizeTiltRows_generic_value_pos hadm hQp hQ hcrit hgen

open Filter Topology in
open scoped Matrix in
/-- **E-VI-38 (b)(iii), the limit when no critical component reaches another, cut arm**
(VI.38(b)(iii)). Let `G` be admissible at `s` with charge `γ`, `Q` proper, strictly positive and
critical on `G`, and `cut` the cut flag. Everything is read on the priced skeleton `G.cutIf cut`
(the Perron vectors `ℓ, v`, the weights `β`, the second moments, the rules reaching a critical
component and the multiplicities `c_p(S)`), with the size tilt of `Q` on `G`. At `cut = true` no
critical component reaches another (a reference of the cut skeleton stays in its rule's component),
so no hypothesis is needed; at `cut = false` it is the hypothesis `hgen`. Then the data exist, `β`
is the only solution, the second moments are positive, and at every rule `R` reaching a critical
component, `β_R > 0` and every share read from the size tilt tends to
`n_R Q(p|R) Σ_S c_p(S) β_S / β_R`. -/
theorem tendsto_chartInv_cutIf_sizeTiltRows_value {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (cut : Bool) (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (Q : G.ProdFun) (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q)
    (hcrit : (G.meanMatrix Q).realRadius = 1)
    (hgen : cut = false → ∀ C C', IsCriticalComponent G Q C → IsCriticalComponent G Q C' →
      C ≠ C' → ¬ ∃ T ∈ C, ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T') :
    ∃ ℓ v β : V → ℝ, IsPerronData (G.cutIf cut) Q ℓ v ∧
      IsTiltSolvedChargeAmplitude (G.cutIf cut) γ Q ℓ v β ∧
      (∀ β', IsTiltSolvedChargeAmplitude (G.cutIf cut) γ Q ℓ v β' → β' = β) ∧
      (∀ C, IsCriticalComponent (G.cutIf cut) Q C → 0 < (G.cutIf cut).secondMoment Q C ℓ v) ∧
      ∀ {R : V}, (G.cutIf cut).ReachesCritical Q R → 0 < β R ∧ ∀ p : G.Production R,
          Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] 1)
            (𝓝 (((G.cutIf cut).n R : ℝ) * Q R p *
              (∑ S, ((G.cutIf cut).mult R p S : ℝ) * β S) / β R)) := by
  exact Skeleton.tendsto_chartInv_cutIf_sizeTiltRows_value cut hadm hQp hQ hcrit hgen

/-- **E-VI-38 (c), the root choice** (VI.38(c); either arm by clause (C)). Under the hypotheses of
`sizeTiltRows_safe_and_tendsto_nhdsLT_one`, at every charge and every rule `R` of a critical
component `C` of `Q`: the read-off of `Q` at share scale `𝔰` tends to `m^sb_C(Q)` as `𝔰 ↓ 1`
(I.44(e)(ii)), and the root choice of the spine of `Q^{(x)}` (II.51), `(m_x)_p / n_R`, tends to
`Q^sb_C(p|R)` as `x ↑ 1`: the size-biased production law is the limit of the spine's root choice as
the expected charges diverge.

Reading: the read-off at share scale `𝔰` is `shareScaleReadOff γ 𝔰 Q` (I.D23) of the priced
skeleton; `𝔰 ↓ 1` is `𝓝[>] 1`; `m_x` as in
`cutIf_tendsto_chartInv_sizeTiltRows_of_not_reach_critical`; `Q^sb_C` is `sizeBiasedLaw` (I.D25). -/
theorem cutIf_critical_component_root_choice {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (Q : G.ProdFun)
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q)
    (hcrit : Matrix.realRadius (G.meanMatrix Q) = 1) (C : Finset V)
    (hC : IsCriticalComponent (G.cutIf cut) Q C) :
    ∀ R ∈ C, ∀ p : G.Production R,
      Tendsto (fun σ => (G.cutIf cut).shareScaleReadOff γ σ Q R p) (𝓝[>] 1)
        (𝓝 ((G.cutIf cut).sizeBiasedShares Q C R p)) ∧
      Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R p / G.n R) (𝓝[<] 1)
        (𝓝 ((G.cutIf cut).sizeBiasedLaw Q C R p)) := by
  exact Skeleton.cutIf_critical_component_root_choice hadm cut hQp hQ hcrit hC

/-- **E-VI-38 (d), the closure of the chart's image** (VI.38(d)). Among the proper strictly
positive laws on `G`, the closure (row by row) of the safe laws is exactly the laws with
`ρ(M_Q) ≤ 1`; every supercritical law has a neighbourhood of rows all of spectral radius above one,
none of them safe. (Every critical law is the limit of its safe tilts:
`sizeTiltRows_safe_and_tendsto_nhdsLT_one`.)

Reading: the safe laws are the proper, strictly positive, subcritical rows (the chart's image at
every charge, I.21(a)); the closure is in the product topology of `G.ProdFun`; `ρ` is
`Matrix.realRadius` of `meanMatrix`. -/
theorem mem_closure_safe_iff_and_supercritical_nhds {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) :
    (∀ Q : G.ProdFun, G.IsProperLaw Q → G.IsPositiveLaw Q →
      (Q ∈ closure {P : G.ProdFun | G.IsProperLaw P ∧ G.IsPositiveLaw P ∧ G.IsSubcriticalLaw P} ↔
        Matrix.realRadius (G.meanMatrix Q) ≤ 1)) ∧
    ∀ Q : G.ProdFun, 1 < Matrix.realRadius (G.meanMatrix Q) →
      ∃ U ∈ 𝓝 Q, ∀ P ∈ U, 1 < Matrix.realRadius (G.meanMatrix P) := by
  exact Skeleton.mem_closure_safe_iff_and_supercritical_nhds hadm

/-- **E-VI-38 (e), the size tilt of every safe law ends on the wall** (VI.38(e), first sentence;
either arm by clause (C)). Let `P` be a safe law on `G` with infinitely many derivations from `s`
(`x_P < ∞`). At every charge, every limit point of `χ_γ⁻¹(P^{(x)})` as `x ↑ x_P` is a closed share
vector whose support is not productive, and every limit point of the rows `P^{(x)}` is a proper
table of spectral radius one.

Reading: safe is proper, strictly positive, subcritical; `x_P` is the radius of convergence
`G.sizeWall P s` (finite exactly when `Der(s)` is infinite), read in `ℝ` by `toReal`; `P^{(x)}` is
`G.sizeTiltRows P x`, `χ_γ⁻¹` the read-off of the priced skeleton; "support not productive" is read
on the priced skeleton as in `tendsto_iSup_chargedLfp_cutIf_of_not_productive_maskSub`; limit points
are cluster points along `𝓝[<] x_P`. -/
theorem cutIf_sizeTilt_wall_limit_points {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s
    : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (P : G.ProdFun)
    (hP : G.IsProperLaw P ∧ G.IsPositiveLaw P ∧ G.IsSubcriticalLaw P)
    (hinf : G.sizeWall P s < ⊤) :
    (∀ mbar : G.ProdFun, MapClusterPt mbar (𝓝[<] (G.sizeWall P s).toReal)
        (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows P x)) →
      ∃ hcl : G.IsClosedShare mbar,
        ¬ ((G.cutIf cut).maskSub
          ((G.cutIf cut).supportOf mbar hcl.2.isKeptSet_supportMask)).Productive) ∧
    ∀ Q : G.ProdFun, MapClusterPt Q (𝓝[<] (G.sizeWall P s).toReal) (fun x => G.sizeTiltRows P x) →
      G.IsProperLaw Q ∧ Matrix.realRadius (G.meanMatrix Q) = 1 := by
  exact Skeleton.cutIf_sizeTilt_wall_limit_points hadm cut hP hinf

/-- **E-VI-38 (e)(i), a finite normaliser at the radius** (VI.38(e)(i)). Under the hypotheses of
`cutIf_sizeTilt_wall_limit_points`, if `Z^{x_P}_s < ∞` the tilt `P^{(x_P)}` is a proper, strictly
positive, critical law (I.30(d)) and `P^{(x)}` is its tilt at `x/x_P` for `0 < x < x_P`; so (a)–(c)
apply to it.

Reading: `Z^x_s` is `BranchingGap.sizeTransform G P x s`; `x_P` as in
`cutIf_sizeTilt_wall_limit_points`. The clause reads rows only, so it carries no arm. -/
theorem sizeTiltRows_sizeWall_critical_of_ne_top {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (P : G.ProdFun)
    (hP : G.IsProperLaw P ∧ G.IsPositiveLaw P ∧ G.IsSubcriticalLaw P)
    (hinf : G.sizeWall P s < ⊤)
    (hZ : BranchingGap.sizeTransform G P (G.sizeWall P s).toReal s ≠ ⊤) :
    G.IsProperLaw (G.sizeTiltRows P (G.sizeWall P s).toReal) ∧
    G.IsPositiveLaw (G.sizeTiltRows P (G.sizeWall P s).toReal) ∧
    Matrix.realRadius (G.meanMatrix (G.sizeTiltRows P (G.sizeWall P s).toReal)) = 1 ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) (G.sizeWall P s).toReal,
      G.sizeTiltRows P x =
        G.sizeTiltRows (G.sizeTiltRows P (G.sizeWall P s).toReal)
          (x / (G.sizeWall P s).toReal) := by
  exact Skeleton.sizeTiltRows_sizeWall_critical_of_ne_top hadm.productive
    hadm.preconditioned hP hinf hZ

/-- **E-VI-38 (e)(ii), a divergent normaliser at the radius: the linear component** (VI.38(e)(ii),
first two sentences; either arm by clause (C)). Under the hypotheses of
`cutIf_sizeTilt_wall_limit_points`, let `C` be a component on which the tilt's normaliser diverges
at `x_P` while it stays finite at every rule below `C`. Then `C` is linear, and at the rules
of `C`, as `x ↑ x_P`, the rows `P^{(x)}` converge to a proper table that vanishes exactly at the
exits of `C`, is positive at its stays and is stochastic on `C`, and the shares converge to `n_R`
times that table's rows: an exitless wall point. It is carried by no strictly positive law: the
read-off of a proper, strictly positive, subcritical law is positive at an exit of `C`, where the
limit is zero.

Reading: `C` is the component `Condensation.component G R₀` of a rule `R₀` with `Z^{x_P}_{R₀} = ∞`
(`Z^{x_P}_s = ∞` then follows, `R₀` being reachable from `s`, and is not asked);
"below `C`" is `Condensation.StrictlyBelow`; exits and stays are `Condensation.IsExit`,
`Condensation.IsStay`; "stochastic on `C`" is `Σ_{S∈C} M_L(R, S) = 1` at every `R ∈ C`; the shares
are `χ_γ⁻¹(P^{(x)})` of the priced skeleton. At a rule outside such components that reaches one the
shares converge too (`tiltWall_eq_sizeWall_and_safe_limits`); the value of that limit is not stated.
-/
theorem cutIf_linear_wall_limits_of_sizeTransform_eq_top {V : Type*} [Fintype V] [DecidableEq V] (G
    : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (P : G.ProdFun)
    (hP : G.IsProperLaw P ∧ G.IsPositiveLaw P ∧ G.IsSubcriticalLaw P)
    (hinf : G.sizeWall P s < ⊤)
    (R₀ : V)
    (hR₀ : BranchingGap.sizeTransform G P (G.sizeWall P s).toReal R₀ = ⊤)
    (hbelow : ∀ T, Condensation.StrictlyBelow G T R₀ →
      BranchingGap.sizeTransform G P (G.sizeWall P s).toReal T ≠ ⊤) :
    Condensation.IsLinearComponent G R₀ ∧
    ∃ L : G.ProdFun,
      (∀ R ∈ Condensation.component G R₀, ∀ p : G.Production R,
        Tendsto (fun x => G.sizeTiltRows P x R p) (𝓝[<] (G.sizeWall P s).toReal)
          (𝓝 (L R p))) ∧
      (∀ R ∈ Condensation.component G R₀, ∑ p : G.Production R, L R p = 1) ∧
      (∀ R ∈ Condensation.component G R₀, ∀ p : G.Production R,
        (L R p = 0 ↔ Condensation.IsExit G R p)) ∧
      (∀ R ∈ Condensation.component G R₀, ∀ p : G.Production R,
        Condensation.IsStay G R p → 0 < L R p) ∧
      (∀ R ∈ Condensation.component G R₀,
        ∑ S ∈ Condensation.component G R₀, G.meanMatrix L R S = 1) ∧
      (∀ R ∈ Condensation.component G R₀, ∀ p : G.Production R,
        Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows P x) R p)
          (𝓝[<] (G.sizeWall P s).toReal) (𝓝 (G.n R * L R p))) ∧
      ∀ Q : G.ProdFun, G.IsProperLaw Q → G.IsPositiveLaw Q → G.IsSubcriticalLaw Q →
        ∃ R ∈ Condensation.component G R₀, ∃ p : G.Production R,
          G.n R * L R p = 0 ∧ 0 < (G.cutIf cut).chartInv γ Q R p := by
  exact Skeleton.cutIf_linear_wall_limits hadm cut hP hinf hR₀ hbelow

/-- **E-VI-38 (e)(ii), a rule whose normaliser stays finite** (VI.38(e)(ii), third sentence; either
arm by clause (C)). Under the hypotheses of `cutIf_linear_wall_limits_of_sizeTransform_eq_top`
without the component, at a rule `R` whose normaliser stays finite at `x_P`, the tilt restricted to
the rules `R` reaches is a proper law at `x_P`, and `P^{(x)}` is its tilt at `x/x_P` there; where it
is subcritical the shares converge to its read-off; where it is critical (b) applies to it: at `R`,
when exactly one critical component `C` of the tilt at `x_P` is maximal for `R`, there is a wall
direction `y` and, for every such `y`, the shares converge to `n_R P^{(x_P)}(p|R) (Σ_S c_p(S) y(S))
/ y(R)`, which is `m^sb_C(P^{(x_P)})` when `R ∈ C` ((b)(ii)); the case with no critical component
reachable from `R` is the subcritical case ((b)(i)).

Reading: "the rules `R` reaches" is `ReachesRule G R`; "proper at `x_P`" is finiteness of the
normaliser and rows summing to one at every such rule; "where it is subcritical" is `ρ(M|_A) < 1` on
the component of every rule reachable from `R` in the priced skeleton, and its read-off at `R` is
`(G.cutIf cut).chartInv γ` of the tilt at `x_P`, read at `R` (summed coordinate by coordinate, as in
`cutIf_tendsto_chartInv_sizeTiltRows_of_not_reach_critical`); the critical case reads critical
components, maximality, the wall direction and the wall share of the tilt at `x_P` as in
`cutIf_wallDirection_limits`, on the priced skeleton (only the rules reachable from `R` enter them).
-/
theorem cutIf_sizeWall_finite_normaliser_limits {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (P : G.ProdFun)
    (hP : G.IsProperLaw P ∧ G.IsPositiveLaw P ∧ G.IsSubcriticalLaw P)
    (hinf : G.sizeWall P s < ⊤) (R : V)
    (hR : BranchingGap.sizeTransform G P (G.sizeWall P s).toReal R ≠ ⊤) :
    (∀ T, ReachesRule G R T →
      BranchingGap.sizeTransform G P (G.sizeWall P s).toReal T ≠ ⊤ ∧
      ∑ p : G.Production T, G.sizeTiltRows P (G.sizeWall P s).toReal T p = 1) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) (G.sizeWall P s).toReal, ∀ T, ReachesRule G R T →
      ∀ p : G.Production T, G.sizeTiltRows P x T p =
        G.sizeTiltRows (G.sizeTiltRows P (G.sizeWall P s).toReal)
          (x / (G.sizeWall P s).toReal) T p) ∧
    ((∀ T, ReachesRule (G.cutIf cut) R T →
        ((G.cutIf cut).meanMatrix (G.sizeTiltRows P (G.sizeWall P s).toReal)).componentRadius
          (Condensation.component (G.cutIf cut) T) < 1) →
      ∀ p : G.Production R,
        Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows P x) R p)
          (𝓝[<] (G.sizeWall P s).toReal)
          (𝓝 ((G.cutIf cut).chartInv γ (G.sizeTiltRows P (G.sizeWall P s).toReal) R p))) ∧
    ∀ C : Finset V,
      IsUniqueMaximalCritical (G.cutIf cut) (G.sizeTiltRows P (G.sizeWall P s).toReal) R C →
      (∃ y : V → ℝ,
        IsWallDirection (G.cutIf cut) (G.sizeTiltRows P (G.sizeWall P s).toReal) C R y) ∧
      (∀ y : V → ℝ,
        IsWallDirection (G.cutIf cut) (G.sizeTiltRows P (G.sizeWall P s).toReal) C R y →
        ∀ p : G.Production R,
          Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows P x) R p)
            (𝓝[<] (G.sizeWall P s).toReal)
            (𝓝 (wallShare (G.cutIf cut) (G.sizeTiltRows P (G.sizeWall P s).toReal) y R p))) ∧
      (R ∈ C → ∀ p : G.Production R,
        Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows P x) R p)
          (𝓝[<] (G.sizeWall P s).toReal)
          (𝓝 ((G.cutIf cut).sizeBiasedShares (G.sizeTiltRows P (G.sizeWall P s).toReal)
            C R p))) := by
  exact Skeleton.cutIf_sizeWall_finite_normaliser_limits hadm cut hP hinf hR

open Filter Topology in
open scoped Matrix ENNReal NNReal in
/-- **E-VI-38 (e)(ii), the wall is the radius at the start, and the shares converge there**
(VI.38(e)(ii), last sentence). At a safe law `P` (proper, strictly positive, subcritical) on an
admissible grammar, the least radius of the size series over the rules is the radius from `s`; and
at either value of the cut flag, at every rule, the shares read from the size tilts converge as
`x ↑ x_P` (when `x_P < ∞`) or as `x → ∞` (when `x_P = ∞`), `x_P` the radius from `s`. -/
theorem tiltWall_eq_sizeWall_and_safe_limits {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (P : G.ProdFun) (hP : G.IsProperLaw P) (hpos : G.IsPositiveLaw P)
    (hsub : G.IsSubcriticalLaw P) :
    G.tiltWall P = G.sizeWall P s ∧ ∀ (cut : Bool) (R : V) (p : G.Production R),
      (∀ w : ℝ, G.sizeWall P s = ENNReal.ofReal w →
        ∃ L, Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows P x) R p) (𝓝[<] w)
          (𝓝 L)) ∧
      (G.sizeWall P s = ⊤ →
        ∃ L, Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows P x) R p) atTop
          (𝓝 L)) := by
  exact ⟨Skeleton.tiltWall_eq_sizeWall hadm.productive hpos hadm.preconditioned,
    fun cut R p =>
      Skeleton.exists_tendsto_chartInv_cutIf_sizeTiltRows_safe hadm cut hP hpos hsub R p⟩

open Filter Topology in
/-- **E-VI-38 (e)(ii), the value of the limit at a rule whose normaliser stays finite**
(VI.38(e)(ii), third sentence, with (b)(iii)'s value; either arm by clause (C)). Under the
hypotheses of `cutIf_sizeWall_finite_normaliser_limits`, at a rule `R` whose normaliser stays
finite at `x_P`, where the tilt `Pt` at `x_P` restricted to the rules `R` reaches is critical (a
cyclic component reachable from `R` has block radius one), and, on the uncut arm, no critical
component of `Pt` reachable from `R` reaches another, (b)(iii) applies to it: `Pt` extends to a
proper strictly positive law `Q` with `ρ(M_Q) = 1`, equal to `Pt` on the rules `R` reaches and
with every critical component meeting them; strictly positive left and right Perron vectors `ℓ, v`
at every critical component of `G.cutIf cut`; exactly one weight `β` (`β_S = ½·a_C·c̄_C·v_C(S)` on
a critical component, `0` at a rule reaching none, `β_R = Σ_p Q(p|R) Σ_S c_p(S) β_S` elsewhere),
with positive second moments `B_C`; and at every rule `R'` reached from `R` that reaches a
critical component of `G.cutIf cut`, `β_{R'} > 0` and for every `p` the shares read from the tilts
`P^{(x)}` tend, as `x ↑ x_P`, to `n_{R'} Pt(p|R') Σ_S c_p(S) β_S / β_{R'}`.
First, at every rule `T` that `R` reaches the rows of the tilts converge,
`P^{(x)}(·|T) → Pt(·|T)` as `x ↑ x_P` ((b)'s opening sentence).

Reading: "the rules `R` reaches" is `Relation.ReflTransGen (Condensation.Refs G) R`; the data
`ℓ, v, β` and the second moment are those of `Skeleton.IsPerronData`, `IsTiltSolvedChargeAmplitude`
and
`secondMoment` of `G.cutIf cut`, with `Q` the extension (the tilt at `x_P` is a proper law only
on the rules `R` reaches; the value of the limit at `R'` reads `β` only on the rules `R'` reaches,
where `Q = Pt`). -/
theorem cutIf_sizeWall_finite_normaliser_value_limits {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    (P : G.ProdFun) (hP : G.IsProperLaw P ∧ G.IsPositiveLaw P ∧ G.IsSubcriticalLaw P)
    (hinf : G.sizeWall P s < ⊤) (R : V)
    (hR : BranchingGap.sizeTransform G P (G.sizeWall P s).toReal R ≠ ⊤)
    (hcrit : ∃ C, Skeleton.IsCriticalComponent G (G.sizeTiltRows P (G.sizeWall P s).toReal) C ∧
      ∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) R T)
    (hgen : cut = false → ∀ C C',
      Skeleton.IsCriticalComponent G (G.sizeTiltRows P (G.sizeWall P s).toReal) C →
      Skeleton.IsCriticalComponent G (G.sizeTiltRows P (G.sizeWall P s).toReal) C' →
      (∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) R T) →
      (∃ T ∈ C', Relation.ReflTransGen (Condensation.Refs G) R T) → C ≠ C' →
      ¬ ∃ T ∈ C, ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T') :
    (∀ T, Relation.ReflTransGen (Condensation.Refs G) R T → ∀ p : G.Production T,
      Tendsto (fun x => G.sizeTiltRows P x T p) (𝓝[<] (G.sizeWall P s).toReal)
        (𝓝 (G.sizeTiltRows P (G.sizeWall P s).toReal T p))) ∧
    ∃ Q : G.ProdFun, G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ (G.meanMatrix Q).realRadius = 1 ∧
      (∀ T, Relation.ReflTransGen (Condensation.Refs G) R T → ∀ p : G.Production T,
        Q T p = G.sizeTiltRows P (G.sizeWall P s).toReal T p) ∧
      (∀ C, Skeleton.IsCriticalComponent G Q C →
        ∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) R T) ∧
      ∃ ℓ v β : V → ℝ, Skeleton.IsPerronData (G.cutIf cut) Q ℓ v ∧
        Skeleton.IsTiltSolvedChargeAmplitude (G.cutIf cut) γ Q ℓ v β ∧
        (∀ β', Skeleton.IsTiltSolvedChargeAmplitude (G.cutIf cut) γ Q ℓ v β' → β' = β) ∧
        (∀ C, Skeleton.IsCriticalComponent (G.cutIf cut) Q C →
          0 < (G.cutIf cut).secondMoment Q C ℓ v) ∧
        ∀ {R' : V}, Relation.ReflTransGen (Condensation.Refs G) R R' →
          (G.cutIf cut).ReachesCritical Q R' → 0 < β R' ∧ ∀ p : G.Production R',
            Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows P x) R' p)
              (𝓝[<] (G.sizeWall P s).toReal)
              (𝓝 (((G.cutIf cut).n R' : ℝ) * G.sizeTiltRows P (G.sizeWall P s).toReal R' p *
                (∑ S, ((G.cutIf cut).mult R' p S : ℝ) * β S) / β R')) := by
  exact ⟨fun T hT p =>
      Skeleton.tendsto_sizeTiltRows_wall_of_reach hadm.productive hP hinf hR hT p,
    Skeleton.cutIf_sizeWall_finite_normaliser_value hadm cut hP hinf hR hcrit hgen⟩

/-- **E-VI-38 (f)(i), witness: the binary grammar** (VI.38(f)(i); a witness grammar). On
`S → ⟨S⟩⟨S⟩ | ε` at `Q = (1/2, 1/2)`, the one rule is a cyclic component and `m^sb(Q) = (2, 0)`,
VI.36(c)'s face.

Reading: the skeleton is `DiversityDivergence.doubleStayExitGraph` (production `0` the stay
`⟨S⟩⟨S⟩`, `1` the exit); `(2, 0)` is `DiversityDivergence.doubleStayShares 0`; the component is
`Finset.univ`. -/
theorem witness_doubleStayExitGraph_sizeBiasedShares_half :
    (Finset.univ : Finset (Fin 1)) ∈
      Condensation.cycComponents DiversityDivergence.doubleStayExitGraph ∧
    DiversityDivergence.doubleStayExitGraph.sizeBiasedShares (fun _ _ => (1 / 2 : ℝ))
        Finset.univ = DiversityDivergence.doubleStayShares 0 := by
  exact CriticalTiltWallWitness.binary_sizeBiasedShares_half

/-- The critical table `A (2/5, 3/10, 3/10)`, `B (6/7, 1/7)` on `wallTwoTablesGrammar`
(VI.38(f)(ii)). -/
noncomputable def wallTwoTablesCriticalLaw : wallTwoTablesGrammar.ProdFun := fun R p =>
  if R = 0 then (if p.val = 0 then 2 / 5 else 3 / 10) else (if p.val = 0 then 6 / 7 else 1 / 7)

/-- The size-biased shares `A (78/35, 27/35, 0)`, `B (2, 0)` on `wallTwoTablesGrammar`
(VI.38(f)(ii)). -/
noncomputable def wallTwoTablesSizeBiasedShares : wallTwoTablesGrammar.ProdFun := fun R p =>
  if R = 0 then (if p.val = 0 then 78 / 35 else if p.val = 1 then 27 / 35 else 0)
  else (if p.val = 0 then 2 else 0)

/-- **E-VI-38 (f)(ii), witness: a two-rule critical law** (VI.38(f)(ii); a witness grammar). On
`A → ⟨A⟩⟨B⟩ | ⟨B⟩ | a`, `B → ⟨A⟩ | b` at `A (0.4, 0.3, 0.3)`, `B (6/7, 1/7)` (critical, irreducible,
`v^pf = (1, 6/7)`): `m^sb(Q) = A (78/35, 27/35, 0)`, `B (2, 0)`, and at the unit charge the share
vectors `m_x` of the size tilts converge to it as `x ↑ 1`.

Reading: the skeleton is `wallTwoTablesGrammar`, the table `wallTwoTablesCriticalLaw`, `m^sb(Q)`
`wallTwoTablesSizeBiasedShares`; the one cyclic component is `Finset.univ`; `v^pf` is
`IsRightPerronVectorOn` at `(1, 6/7)`. -/
theorem witness_wallTwoTablesGrammar_critical_pair_sizeBiased :
    wallTwoTablesGrammar.IsProperLaw wallTwoTablesCriticalLaw ∧
    wallTwoTablesGrammar.IsPositiveLaw wallTwoTablesCriticalLaw ∧
    Matrix.realRadius (wallTwoTablesGrammar.meanMatrix wallTwoTablesCriticalLaw) = 1 ∧
    (Finset.univ : Finset (Fin 2)) ∈ Condensation.cycComponents wallTwoTablesGrammar ∧
    wallTwoTablesGrammar.IsRightPerronVectorOn wallTwoTablesCriticalLaw Finset.univ ![1, 6 / 7] ∧
    wallTwoTablesGrammar.sizeBiasedShares wallTwoTablesCriticalLaw Finset.univ
        = wallTwoTablesSizeBiasedShares ∧
    Tendsto (fun x => wallTwoTablesGrammar.chartInv wallTwoTablesGrammar.unitCharge
        (wallTwoTablesGrammar.sizeTiltRows wallTwoTablesCriticalLaw x)) (𝓝[<] 1)
      (𝓝 wallTwoTablesSizeBiasedShares) := by
  exact CriticalTiltWallWitness.critical_pair_sizeBiased

/-- **E-VI-38 (f)(ii), witness: the size tilt at `x = 0.9999`** (VI.38(f)(ii); a witness grammar).
For the critical table of `witness_wallTwoTablesGrammar_critical_pair_sizeBiased` and its size tilt
`Q^{(x)}` at `x = 0.9999`, at the unit charge: `ρ(M_{Q^{(x)}}) ≈ 0.9904` and `m_x ≈ A (2.2041,
0.7876, 0.0083)`, `B (1.9970, 0.0030)`.

Reading: `≈` is a distance below `10⁻⁴`, for the radius and for each share. -/
theorem witness_wallTwoTablesGrammar_sizeTilt_near_one :
    |Matrix.realRadius (wallTwoTablesGrammar.meanMatrix
        (wallTwoTablesGrammar.sizeTiltRows wallTwoTablesCriticalLaw 0.9999)) - 0.9904| <
      1 / 10000 ∧
    ∀ R (p : wallTwoTablesGrammar.Production R),
      |wallTwoTablesGrammar.chartInv wallTwoTablesGrammar.unitCharge
          (wallTwoTablesGrammar.sizeTiltRows wallTwoTablesCriticalLaw 0.9999) R p -
        (if R = 0 then (if p.val = 0 then 2.2041 else if p.val = 1 then 0.7876 else 0.0083)
          else (if p.val = 0 then 1.9970 else 0.0030))| < 1 / 10000 := by
  exact CriticalTiltWallWitness.critical_pair_sizeTilt_near_one

/-- The rows `(stay, exit) = (q, 1 − q)` on the one-rule grammar `S → a⟨S⟩ | b`
(`ChainTruncationWitness.skeleton`, production `0` the stay). The statements named
`witness_chainTruncationGrammar_…` are about it. -/
noncomputable def chainTruncationRows (q : ℝ) : ChainTruncationWitness.skeleton.ProdFun :=
  fun _ p => if p.val = 0 then q else 1 - q

/-- **E-VI-38 (f)(iii), witness: an exitless wall point** (VI.38(f)(iii), for (e)(ii); a witness
grammar). On `S → a⟨S⟩ | b` at `P = (1/2, 1/2)`: `x_P = 2`, `Z^x_S = (x/2)/(1 − x/2)` for
`0 < x < 2`, the tilt's rows are `(x/2, 1 − x/2) → (1, 0)` and its shares at the unit charge are
`(x(2 − x/2), 2(1 − x/2)²) → (2, 0)` as `x ↑ 2`.

Reading: the skeleton is `ChainTruncationWitness.skeleton` (production `0` the stay `a⟨S⟩`, `1` the
exit `b`); rows `(q, 1 − q)` are `chainTruncationRows q`; `x_P` is `sizeWall`, `Z_S` is
`BranchingGap.sizeTransform`; the shares are `chartInv` at `unitCharge`. -/
theorem witness_chainTruncationGrammar_exitless_wall :
    ChainTruncationWitness.skeleton.sizeWall (chainTruncationRows (1 / 2)) 0 = 2 ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 2,
      BranchingGap.sizeTransform ChainTruncationWitness.skeleton (chainTruncationRows (1 / 2))
          x 0 = ENNReal.ofReal ((x / 2) / (1 - x / 2)) ∧
      ChainTruncationWitness.skeleton.sizeTiltRows (chainTruncationRows (1 / 2)) x =
        chainTruncationRows (x / 2) ∧
      ChainTruncationWitness.skeleton.chartInv ChainTruncationWitness.skeleton.unitCharge
          (chainTruncationRows (x / 2)) =
        fun _ p => if p.val = 0 then x * (2 - x / 2) else 2 * (1 - x / 2) ^ 2) ∧
    Tendsto (fun x =>
        ChainTruncationWitness.skeleton.sizeTiltRows (chainTruncationRows (1 / 2)) x)
      (𝓝[<] 2) (𝓝 (chainTruncationRows 1)) ∧
    Tendsto (fun x => ChainTruncationWitness.skeleton.chartInv
        ChainTruncationWitness.skeleton.unitCharge
        (ChainTruncationWitness.skeleton.sizeTiltRows (chainTruncationRows (1 / 2)) x))
      (𝓝[<] 2) (𝓝 (fun _ p => if p.val = 0 then 2 else 0)) := by
  exact CriticalTiltWallWitness.chain_exitless_wall

/-- **E-VI-38 (g), the law sits on the wall at each critical component** (VI.38(g), first
sentence). Let `G` be productive, and `Q` be proper and strictly positive with
`ρ(M_Q) ≤ 1` (no start is read). At every cyclic component `C` whose block has spectral radius one
(`ρ(M_Q|_C) = 1`): `m^sb_C(Q)` is a closed share vector of the rules of `C` whose support, kept at
the rules of `C`, is not productive, the tilts `Q^{(x)}`, `0 < x < 1`, are safe, and at every
positive charge and every `R ∈ C` both the read-off at share scale `𝔰 ↓ 1` and `m_x` as `x ↑ 1`
tend to `m^sb_C(Q)`.

Reading: the conclusion is the library's `Skeleton.SitsOnWallAt Q C`, whose body is the
conjunction of: `C` is a cyclic component with `ρ(M_Q|_C) = 1` (the hypotheses, repeated); the
entries of `m^sb_C(Q)` (`sizeBiasedShares`) are nonnegative and sum to `n_R` at every `R ∈ C`
(closed); the masked skeleton keeping the support of `m^sb_C(Q)` at the rules of `C` and every
production elsewhere is not productive; the size tilts `sizeTiltRows Q x`, `0 < x < 1`, are
proper, strictly positive and subcritical (safe); and at every positive charge `γ`, every
`R ∈ C` and production `p`, `shareScaleReadOff γ 𝔰 Q` tends to `m^sb_C(Q)` as `𝔰 → 1⁺` and
`chartInv γ (sizeTiltRows Q x)` (`m_x`) tends to it as `x → 1⁻`. `ρ(M_Q)` is
`Matrix.realRadius`, the block radius `Matrix.componentRadius`. The statement is read on the
skeleton itself (no cut). -/
theorem sitsOnWallAt_of_mem_cycComponents {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (hG : G.Productive) (Q : G.ProdFun)
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) (hρ : (G.meanMatrix Q).realRadius ≤ 1)
    (C : Finset V) (hC : C ∈ Condensation.cycComponents G)
    (hrad : (G.meanMatrix Q).componentRadius C = 1) :
    G.SitsOnWallAt Q C := by
  exact Skeleton.sitsOnWallAt_of_mem_cycComponents hG hQp hQ hρ hC hrad

/-- **E-VI-38 (g), sitting on the wall at the listed rules is decidable on codes** (VI.38(g),
"On a law code (I.45(c)), 'the law finishes and the listed rules form a cyclic component …' …
computable"). On a law code, "the law finishes and the listed rules form a cyclic component of
`M_Q` whose block has spectral radius one" is computable, as a predicate of the code and the list.

Reading: a code with a list of rule indices is `x : LawCode × List ℕ`; the listed rules are
`RatMatrixCode.listedSet`; "the law finishes" is `LawCode.IsFinishingLaw` (the code passes the row
check `LawCode.NoEmptyRow`, so every rule has a production, and its law is proper, strictly
positive, and every derivation finishes). The predicate whose computability is stated is the
library's `LawCode.SitsOnWall` (the law finishes and sits on the wall, `SitsOnWallAt`, at the
listed rules); the second conjunct says that it is the clause's predicate: finishing and, on the
skeleton and law read at the row check (`∃ h : LawCode.NoEmptyRow x.1`), the listed rules form a
class of `M_Q` (`Matrix.IsClass`), and the block there has radius one. A class whose
block has radius one carries a cycle, so "a class" is "a cyclic component" here. "Computable" is
Mathlib's `ComputablePred`. -/
theorem computablePred_sitsOnWall_and_iff :
    ComputablePred LawCode.SitsOnWall ∧
    ∀ x : LawCode × List ℕ, LawCode.SitsOnWall x ↔ x.1.IsFinishingLaw ∧
      ∃ h : LawCode.NoEmptyRow x.1, ((x.1.skeleton h).meanMatrix (x.1.law h)).IsClass
          (RatMatrixCode.listedSet x.2 x.1.length : Set (Fin x.1.length)) ∧
        ((x.1.skeleton h).meanMatrix (x.1.law h)).componentRadius
          (RatMatrixCode.listedSet x.2 x.1.length) = 1 := by
  exact ⟨LawCode.computablePred_sitsOnWall, LawCode.sitsOnWall_iff⟩

/-- **E-VI-38 (g), sitting on the wall somewhere is decidable on codes and is criticality**
(VI.38(g), "'the law finishes and some cyclic component's block has spectral radius one' [is]
computable … the second holds iff the law is critical"). On a law code, "the law finishes and some
cyclic component's block has spectral radius one" is computable, as a predicate of the code, and
it holds iff the law is critical.

Reading: the predicate is the library's `LawCode.IsOnWall` (the law finishes and sits on the wall
at some set of rules); the third conjunct says that `LawCode.IsOnWall` is literally the clause's
predicate: the law finishes (`LawCode.IsFinishingLaw`) and, on the skeleton and law read at the row
check (`∃ h : LawCode.NoEmptyRow c`), some `C ∈ Condensation.cycComponents` of the code's skeleton
has `ρ(M_Q|_C) = 1` (`componentRadius`). "Critical" is `LawCode.IsCriticalLaw`; "computable" is
Mathlib's `ComputablePred`. -/
theorem computablePred_isOnWall_and_iff_isCriticalLaw :
    ComputablePred LawCode.IsOnWall ∧ (∀ c : LawCode, c.IsOnWall ↔ c.IsCriticalLaw) ∧
      ∀ c : LawCode, c.IsOnWall ↔ c.IsFinishingLaw ∧ ∃ h : LawCode.NoEmptyRow c,
        ∃ C ∈ Condensation.cycComponents (c.skeleton h),
          ((c.skeleton h).meanMatrix (c.law h)).componentRadius C = 1 := by
  exact ⟨LawCode.computablePred_isOnWall, LawCode.isOnWall_iff_isCriticalLaw,
    LawCode.isOnWall_iff_exists_cycComponent⟩

/-- **E-VI-38 (g), the size-biased production law at a critical component is rational**
(VI.38(g), "*The size-biased production law at `C` is rational*"). At a strictly positive `Q` with
rational rows, proper or not, and a cyclic component `C` with `ρ(M_Q|_C) = 1`, there is a rational
`v`, positive on `C`, with `M_Q|_C v = v`, and at every `R ∈ C` and `p ∈ out(R)`,
`m^sb_C(Q)_p = n_R Q(p|R) (Σ_{S∈C} c_p(S) v(S)) / v(R)`, a rational number.

Reading: `v : V → ℚ`, read in `ℝ` by the cast; `M_Q|_C v = v` is `Σ_{S∈C} M_Q(R, S) v(S) = v(R)` at
every `R ∈ C`; `c_p(S)` is `G.mult R p S`; "rational rows" is `∃ q : ℚ, Q R p = q` at every
production; properness is not assumed. "A rational number" is the last conjunct: every
`m^sb_C(Q)(R, p)` with `R ∈ C` is the image of a rational. -/
theorem exists_rat_sizeBiasedShares_eq {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (Q : G.ProdFun) (hQ : G.IsPositiveLaw Q) (hQrat : ∀ R (p : G.Production R), ∃ q : ℚ, Q R p = q)
    (C : Finset V) (hC : C ∈ Condensation.cycComponents G)
    (hrad : (G.meanMatrix Q).componentRadius C = 1) :
    (∃ v : V → ℚ, (∀ R ∈ C, 0 < v R) ∧
      (∀ R ∈ C, ∑ S ∈ C, G.meanMatrix Q R S * (v S : ℝ) = v R) ∧
      ∀ R ∈ C, ∀ p : G.Production R, G.sizeBiasedShares Q C R p =
        ((G.n R : ℝ) * Q R p * ∑ S ∈ C, (G.mult R p S : ℝ) * (v S : ℝ)) / (v R : ℝ)) ∧
      ∀ R ∈ C, ∀ p : G.Production R, ∃ q : ℚ, G.sizeBiasedShares Q C R p = q := by
  exact ⟨Skeleton.exists_rat_sizeBiasedShares_eq hQ hQrat hC hrad,
    Skeleton.exists_rat_sizeBiasedShares hQ hQrat hC hrad⟩

/-- **E-VI-38 (g), the size-biased shares are algebraic at every block radius** (VI.38(g), "On
any skeleton, at every cyclic component `C`, whatever its block radius, …"). On any skeleton, at
every cyclic component `C`, whatever its block radius, and a strictly positive `Q` with rational
values, proper or not, every entry of `m^sb_C(Q)` is algebraic.

Reading: an entry of `m^sb_C(Q)` is `sizeBiasedShares Q C R p` at a rule `R ∈ C` and `p ∈ out(R)`;
"algebraic" is `IsAlgebraic ℚ`; "rational values" is `∃ q : ℚ, Q R p = q` at every production;
properness and the block radius are not restricted. -/
theorem isAlgebraic_sizeBiasedShares_of_rat {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (Q : G.ProdFun) (hQ : G.IsPositiveLaw Q)
    (hQrat : ∀ R (p : G.Production R), ∃ q : ℚ, Q R p = q)
    (C : Finset V) (hC : C ∈ Condensation.cycComponents G) :
    ∀ R ∈ C, ∀ p : G.Production R, IsAlgebraic ℚ (G.sizeBiasedShares Q C R p) := by
  exact fun _ hR p => Skeleton.isAlgebraic_sizeBiasedShares_of_rat hQ hQrat hC hR p

/-- **E-VI-38 (g), the block radius is algebraic at rational rows** (VI.38(g), "and so is
`ρ(M_Q|_C)` at rational nonnegative rows"). On any skeleton, at rows `Q ≥ 0` with rational values,
`ρ(M_Q|_C)` is algebraic at every cyclic component `C`.

Reading: `ρ(M_Q|_C)` is `Matrix.componentRadius` of the mean matrix on `C` (the real spectral
radius of its zero-padded block); "algebraic" is `IsAlgebraic ℚ`.

Widened: the clause states this at a cyclic component; it holds at every set `C`
of rules. -/
theorem isAlgebraic_componentRadius_meanMatrix_of_rat {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (Q : G.ProdFun) (hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p)
    (hQrat : ∀ R (p : G.Production R), ∃ q : ℚ, Q R p = q) (C : Finset V) :
    IsAlgebraic ℚ ((G.meanMatrix Q).componentRadius C) := by
  exact Skeleton.isAlgebraic_componentRadius_meanMatrix_of_rat hQ0 hQrat C

/-- **E-VI-38 (h)(i), the share vectors read from the size tilts converge** (VI.38(h)(i)). Let
the skeleton `G` be finite and productive (reachability from a start is not needed), `γ` a positive
charge, and `Q` proper and strictly positive with `ρ(M_Q) ≤ 1`. Let `r` be the least, over the
rules,
of the radii of convergence of the size series of `Q`. Then at every rule `R` and every production
`p` of `R`, the share `χ_γ^{-1}(Q^{(x)})(p)` read from the size tilt has a limit as `x ↑ r` when
`r < ∞`, and as `x → ∞` when `r = ∞`. Nothing is assumed about the number or the arrangement of the
critical components, or about divergence at `r`.

Reading: `r` is `tiltWall Q` (the infimum over the rules of `sizeWall`), `r = ofReal w` the case
`r < ∞`; the share read from the tilt is `chartInv γ (sizeTiltRows Q x) R p`;
the pricing is that on `G` (`cut = false`; the cut arm of clause (C) is
`exists_tendsto_chartInv_cutIf_sizeTiltRows`), there is no start. -/
theorem exists_tendsto_chartInv_sizeTiltRows {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (hprod : G.Productive) (γ Q : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q) (hρ : (G.meanMatrix Q).realRadius ≤ 1)
    (R : V) (p : G.Production R) :
    (∀ w : ℝ, G.tiltWall Q = ENNReal.ofReal w →
      ∃ L, Tendsto (fun x => G.chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] w) (𝓝 L)) ∧
    (G.tiltWall Q = ⊤ →
      ∃ L, Tendsto (fun x => G.chartInv γ (G.sizeTiltRows Q x) R p) atTop (𝓝 L)) := by
  exact Skeleton.exists_tendsto_chartInv_sizeTiltRows hprod hγ hQ hpos hρ R p

/-- **E-VI-38 (h)(ii), zero entries** (VI.38(h)(ii)). For `Q` proper, zero entries allowed, and a
skeleton `G` that need not be productive, (i) holds when `Q` finishes almost surely (its size
transform at one is one at every rule), and when `ρ(M_Q) ≤ 1` and the skeleton of the productions of
positive probability is productive. The share vector read on `G` is then, at each rule `R`,
`n_R/n′_R` times the extension by zero of the share vector read on that skeleton, `n′_R` being the
number of productions of `R` of positive probability.

Reading: the conclusion of (i) is the pair of limits of (h)(i); the skeleton of the productions of
positive probability is `G.maskSub hQ.support`, and `n′_R` is `G.maskDeg hQ.support R`; the last
two conjuncts read the size tilt at a production of the support, where it is `n_R/n′_R` times the
share read on that skeleton at the inherited charge `G.maskCharge γ hQ.support`, and at a production
outside it, where it is zero (the extension by zero). The pricing is that on `G` (`cut = false`;
the cut arm is
`exists_tendsto_chartInv_cutIf_sizeTiltRows_zero_entries`).

Widened: the last two conjuncts hold at every `x : ℝ` without either hypothesis of (ii). -/
theorem exists_tendsto_chartInv_sizeTiltRows_zero_entries {V : Type*} [Fintype V]
    [DecidableEq V] (G : Skeleton V) (γ Q : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (hQ : G.IsProperLaw Q) :
    ((∀ R, BranchingGap.sizeTransform G Q 1 R = 1) → ∀ (R : V) (p : G.Production R),
      (∀ w : ℝ, G.tiltWall Q = ENNReal.ofReal w →
        ∃ L, Tendsto (fun x => G.chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] w) (𝓝 L)) ∧
      (G.tiltWall Q = ⊤ →
        ∃ L, Tendsto (fun x => G.chartInv γ (G.sizeTiltRows Q x) R p) atTop (𝓝 L))) ∧
    ((G.maskSub hQ.support).Productive → (G.meanMatrix Q).realRadius ≤ 1 →
      ∀ (R : V) (p : G.Production R),
      (∀ w : ℝ, G.tiltWall Q = ENNReal.ofReal w →
        ∃ L, Tendsto (fun x => G.chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] w) (𝓝 L)) ∧
      (G.tiltWall Q = ⊤ →
        ∃ L, Tendsto (fun x => G.chartInv γ (G.sizeTiltRows Q x) R p) atTop (𝓝 L))) ∧
    (∀ (x : ℝ) (R : V) (q : (G.maskSub hQ.support).Production R),
      G.chartInv γ (G.sizeTiltRows Q x) R q.1 = ((G.n R : ℝ) / (G.maskDeg hQ.support R : ℝ)) *
        (G.maskSub hQ.support).chartInv (G.maskCharge γ hQ.support)
          ((G.maskSub hQ.support).sizeTiltRows (maskReadRows hQ.support Q) x) R q) ∧
    (∀ (x : ℝ) (R : V) (p : G.Production R), p ∉ hQ.support R →
      G.chartInv γ (G.sizeTiltRows Q x) R p = 0) := by
  exact ⟨fun hfin R p => Skeleton.exists_tendsto_chartInv_sizeTiltRows_of_finishing hγ hQ hfin R p,
    fun hprod hρ R p => Skeleton.exists_tendsto_chartInv_sizeTiltRows_of_support hγ hQ hprod hρ R p,
    fun x R q => Skeleton.chartInv_sizeTiltRows_of_mem hQ.support
      (Skeleton.eq_zero_of_notMem_support hQ) γ x q,
    fun x R p h => Skeleton.chartInv_sizeTiltRows_of_notMem hQ.support
      (Skeleton.eq_zero_of_notMem_support hQ) γ x h⟩

open Filter Topology in
open scoped Matrix ENNReal NNReal in
/-- **E-VI-38 (h)(i), cut arm** (VI.38(h)(i)). Under the hypotheses of (h)(i), at either
value of the cut flag, the share `χ_γ^{-1}(Q^{(x)})(p)` read on the priced skeleton `G.cutIf cut`
from the size tilt of `Q` on `G` has a limit as `x ↑ r` when `r < ∞`, and as `x → ∞` when `r = ∞`,
`r` being `tiltWall Q`. (At `cut = false` this is the uncut statement,
`Skeleton.cutIf_false`.) -/
theorem exists_tendsto_chartInv_cutIf_sizeTiltRows {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (cut : Bool) (hprod : G.Productive) (γ Q : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hρ : (G.meanMatrix Q).realRadius ≤ 1) (R : V) (p : G.Production R) :
    (∀ w : ℝ, G.tiltWall Q = ENNReal.ofReal w →
      ∃ L, Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] w)
        (𝓝 L)) ∧
    (G.tiltWall Q = ⊤ →
      ∃ L, Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R p) atTop (𝓝 L)) := by
  exact Skeleton.exists_tendsto_chartInv_cutIf_sizeTiltRows cut hprod hγ hQ hpos hρ R p

open Filter Topology in
open scoped Matrix ENNReal NNReal in
/-- **E-VI-38 (h)(ii), zero entries, cut arm** (VI.38(h)(ii)). For `Q` proper, zero entries
allowed, and either value of the cut flag, (i) holds for the read-off on `G.cutIf cut` of the size
tilt of `G` when `Q` finishes almost surely, and when `ρ(M_Q) ≤ 1` and the skeleton of the
productions of positive probability is productive; the read-off at a production of the support is
`n_R/n′_R` times the read-off on the support skeleton of the cut skeleton, at the inherited charge,
of the size tilt on the support skeleton, and it is zero outside the support. -/
theorem exists_tendsto_chartInv_cutIf_sizeTiltRows_zero_entries {V : Type*} [Fintype V]
    [DecidableEq V] (G : Skeleton V) (cut : Bool) (γ Q : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (hQ : G.IsProperLaw Q) :
    ((∀ R, BranchingGap.sizeTransform G Q 1 R = 1) → ∀ (R : V) (p : G.Production R),
      (∀ w : ℝ, G.tiltWall Q = ENNReal.ofReal w →
        ∃ L, Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] w)
          (𝓝 L)) ∧
      (G.tiltWall Q = ⊤ →
        ∃ L, Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R p) atTop
          (𝓝 L))) ∧
    ((G.maskSub hQ.support).Productive → (G.meanMatrix Q).realRadius ≤ 1 →
      ∀ (R : V) (p : G.Production R),
      (∀ w : ℝ, G.tiltWall Q = ENNReal.ofReal w →
        ∃ L, Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] w)
          (𝓝 L)) ∧
      (G.tiltWall Q = ⊤ →
        ∃ L, Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R p) atTop
          (𝓝 L))) ∧
    (∀ (x : ℝ) (R : V) (q : (G.maskSub hQ.support).Production R),
      (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R q.1 =
        ((G.n R : ℝ) / (G.maskDeg hQ.support R : ℝ)) *
          ((G.cutIf cut).maskSub hQ.support).chartInv
            ((G.cutIf cut).maskCharge γ hQ.support)
            ((G.maskSub hQ.support).sizeTiltRows (maskReadRows hQ.support Q) x) R q) ∧
    (∀ (x : ℝ) (R : V) (p : G.Production R), p ∉ hQ.support R →
      (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R p = 0) := by
  exact ⟨fun hfin R p => Skeleton.exists_tendsto_chartInv_cutIf_sizeTiltRows_of_finishing cut hγ hQ
      hfin R p,
    fun hprod hρ R p => Skeleton.exists_tendsto_chartInv_cutIf_sizeTiltRows_of_support cut hγ hQ
      hprod hρ R p,
    fun x R q => Skeleton.chartInv_cutIf_sizeTiltRows_of_mem cut hQ.support
      (Skeleton.eq_zero_of_notMem_support hQ) γ x q,
    fun x R p h => Skeleton.chartInv_cutIf_sizeTiltRows_of_notMem cut hQ.support
      (Skeleton.eq_zero_of_notMem_support hQ) γ x h⟩

/-! ### VI.39 — a supercritical environment seen through its finished derivations -/

/-- **E-VI-39 (a), the records** (VI.39(a)). Let `Q^env` be a proper strictly positive law on `G`,
observed by the complete-parse protocol (the usual case is the supercritical one, `q_s < 1`). The
conditioned law `Q_fin` (I.31(a)) is a proper, strictly positive law on `G` (I.42(a)); the records'
law, `Q^env`'s derivation law given that the derivation finishes, is a probability law that gives
every derivation from `s` its mass under `Q_fin`; and when `Q_fin` is subcritical it is `Q_fin`'s
derivation measure.

Reading: `q` is `G.extinctionVector Q`; `Q_fin` is `G.extinctionDualRows Q`; the records' law
(VI.D12: each record a draw of `Q^env` given that it finishes) is `finishedRecordLaw`; "the records
are independent draws of `Q_fin`" is: that law gives every derivation its `Q_fin`-mass
`Derivation.prob` (the independence is the protocol's). The library's `derivationMeasure` reads only
subcritical rows (zero otherwise), so the measure equality is stated under subcriticality; at a
critical `Q_fin` the pointwise form is the statement. On an admissible grammar every rule finishes
with positive probability under a strictly positive law
(`Skeleton.extinctionVector_pos_of_productive`), so `q_s > 0`, the records' law exists, and `Q_fin`
lives on all of `G` (no conditioned skeleton).

Widened: `q_s < 1` is not assumed; at `q_s = 1`, `Q_fin = Q` and the records are draws of `Q^env`
itself (VI.D12). -/
theorem finished_records {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) :
    G.IsProperLaw (G.extinctionDualRows Q) ∧ G.IsPositiveLaw (G.extinctionDualRows Q) ∧
    IsProbabilityMeasure (finishedRecordLaw G Q s) ∧
    (∀ τ : G.Derivation s,
      finishedRecordLaw G Q s {τ} = ENNReal.ofReal (τ.prob (G.extinctionDualRows Q))) ∧
    (G.IsSubcriticalLaw (G.extinctionDualRows Q) →
      ∀ hfin : G.IsProperLaw (G.extinctionDualRows Q),
        G.derivationMeasure (G.extinctionDualRows Q) hfin s = finishedRecordLaw G Q s) := by
  exact Skeleton.finished_records hadm.productive hQ hQpos

/-- **E-VI-39 (b), a subcritical conditioned law** (VI.39(b); either arm by clause (C)). For `Q^env`
as in `finished_records`, when `Q_fin` is subcritical, (DM)
holds at `m_true := χ_γ⁻¹(Q_fin)`, the conditioned import, at every charge: `m_true` is a share
vector, its pricing output is `Q_fin`, and the law at `(γ, m_true)` is the records' law; so along
the records `m̂^loc, m̂^pl → χ_γ⁻¹(Q_fin)` almost surely (VI.3(b), VI.4(c)), and VI.6, VI.7 hold
there (their hypothesis is (DM) at a share vector).

Reading: `χ_γ⁻¹` is the read-off of the priced skeleton; (DM) is "the records' law equals
`G.shareLaw cut γ m_true s`"; the records are a data sample (`IsDataSample`) of `finishedRecordLaw`;
the estimators are `plugInAt` and `pooledAt` of the first `n` records, unweighted, with base `m⁰`.

Widened: `q_s < 1` is not assumed (as `finished_records`). -/
theorem finished_records_import {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (hsub : G.IsSubcriticalLaw (G.extinctionDualRows Q)) :
    G.IsShareVector ((G.cutIf cut).chartInv γ (G.extinctionDualRows Q)) ∧
    G.drawnChart cut γ ((G.cutIf cut).chartInv γ (G.extinctionDualRows Q)) =
      G.extinctionDualRows Q ∧
    G.shareLaw cut γ ((G.cutIf cut).chartInv γ (G.extinctionDualRows Q)) s =
      finishedRecordLaw G Q s ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      (τ : ℕ → Ω → G.Derivation s), G.IsDataSample P τ (finishedRecordLaw G Q s) →
      ∀ᵐ ω ∂P, ∀ R (p : G.Production R),
        Tendsto (fun n => plugInAt cut (sampleCorpus (fun i => τ i ω) n) γ m0 R p) atTop
          (𝓝 ((G.cutIf cut).chartInv γ (G.extinctionDualRows Q) R p)) ∧
        Tendsto (fun n => pooledAt cut (sampleCorpus (fun i => τ i ω) n) γ m0 R p) atTop
          (𝓝 ((G.cutIf cut).chartInv γ (G.extinctionDualRows Q) R p)) := by
  exact Skeleton.finished_records_import hadm cut hm0 hQ hQpos hsub

/-- **E-VI-39 (c), no share vector prices the records' law** (VI.39(c), first sentence). At an
admissible grammar, when `Q_fin` keeps a critical component (I.31(c)), the records are draws of a
law no share vector prices at any charge, on either arm (I.27(e)).

Reading: "keeps a critical component" is `IsCriticalComponent G Q_fin C` for some `C`; "prices" is
`drawnChart`.

Widened: `Q` is any row assignment and nothing is assumed of `q_s`: rows with a critical component
are the drawn rows of no share vector at any positive charge; the usual case is `finished_records`'s
supercritical `Q^env`.

Kept, though the proof does not read it: that `C` is a cyclic component. A critical component is a
cyclic component of block radius one; no block of rules at all has radius one under drawn rows. -/
theorem drawnChart_ne_of_componentRadius_eq_one {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (Q : G.ProdFun)
    (hcrit : ∃ C, IsCriticalComponent G (G.extinctionDualRows Q) C) :
    ∀ (cut' : Bool) (γ' m' : G.ProdFun), G.IsPositiveCharge γ' → G.IsShareVector m' →
      G.drawnChart cut' γ' m' ≠ G.extinctionDualRows Q := by
  exact Skeleton.drawnChart_ne_of_componentRadius_eq_one hadm hcrit

/-- **E-VI-39 (c), the plug-in at a critical conditioned law** (VI.39(c), second sentence and the
claimed part of the third; either arm by clause (C)). Under the hypotheses of `finished_records`
(the usual case is `q_s < 1` with `Q_fin` keeping a critical component; neither is assumed), along
the records, almost surely: the plug-in's output (the corpus frequencies) converges row by row to
`Q_fin`'s rows; `m̂^pl` converges at every rule from which no critical component of `Q_fin` is
reachable, to the chart's read-off of `Q_fin` there; at every rule for which exactly one critical
component `C` of `Q_fin` is maximal, to VI.38(b)(ii)'s limit read at `Q_fin` — `m^sb_C(Q_fin)` at
the rules of `C`, a wall point; and every limit point of `m̂^pl` is a closed share vector. At a rule
for which two or more critical components are maximal the limit can depend on the path
(`witness_pathDependentWallGrammar_path_dependent_limits`), and `m̂^pl` need not converge there: on
one grammar its shares almost surely have no limit
(`witness_pathDependentWallGrammar_plugIn_oscillates`).

Reading: the records and the estimator as in `finished_records_import`; `m̂^pl` along the records is
`plugInAlong`, the sequence whose term `n` is `plugInAt` at the first `n` records, unweighted, at
the outcome `ω`; the plug-in's output is its re-priced output `repricedOutput` (the count ratios,
`isCountSystemSolution_plugInChargeAt`); "a critical component is reachable from `R`" is
`ReachesCritical`; reachability, components, maximality, the direction `y` and
the limit `wallShare` are those of `cutIf_tendsto_chartInv_sizeTiltRows_of_not_reach_critical`,
`cutIf_wallDirection_limits` on the priced skeleton, at `Q_fin`; the read-off where no critical
component is reachable is `(G.cutIf cut).chartInv γ Q_fin` at that rule (coordinatewise, as in
`cutIf_tendsto_chartInv_sizeTiltRows_of_not_reach_critical`).

Widened: neither `q_s < 1` nor a critical component of `Q_fin` is read: at `q_s = 1` the records are
draws of `Q` itself, and when `Q_fin` has no critical component the third and fourth clauses are
empty and the second gives the plug-in's limit at every rule. -/
theorem plugIn_finished_records_limits {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : ℕ → Ω → G.Derivation s) (hdata : G.IsDataSample P τ (finishedRecordLaw G Q s)) :
    ∀ᵐ ω ∂P,
      -- the plug-in's output tends to `Q_fin`
      (∀ R (p : G.Production R),
        Tendsto (fun n => (G.cutIf cut).repricedOutput γ (plugInAlong cut G γ m0 τ ω n) R p) atTop
          (𝓝 (G.extinctionDualRows Q R p))) ∧
      -- no critical component reachable from `R`: the read-off of `Q_fin`
      (∀ R, ¬ ReachesCritical (G.cutIf cut) (G.extinctionDualRows Q) R → ∀ p : G.Production R,
        Tendsto (fun n => plugInAlong cut G γ m0 τ ω n R p) atTop
          (𝓝 ((G.cutIf cut).chartInv γ (G.extinctionDualRows Q) R p))) ∧
      -- exactly one critical component maximal for `R`: the wall share
      (∀ R C, IsUniqueMaximalCritical (G.cutIf cut) (G.extinctionDualRows Q) R C →
        ∀ y : V → ℝ, IsWallDirection (G.cutIf cut) (G.extinctionDualRows Q) C R y →
        ∀ p : G.Production R, Tendsto (fun n => plugInAlong cut G γ m0 τ ω n R p) atTop
          (𝓝 (wallShare (G.cutIf cut) (G.extinctionDualRows Q) y R p))) ∧
      -- `R` in a critical component `C`: the size-biased shares `m^sb_C(Q_fin)`
      (∀ C, IsCriticalComponent (G.cutIf cut) (G.extinctionDualRows Q) C → ∀ R ∈ C,
        ∀ p : G.Production R, Tendsto (fun n => plugInAlong cut G γ m0 τ ω n R p) atTop
          (𝓝 ((G.cutIf cut).sizeBiasedShares (G.extinctionDualRows Q) C R p))) ∧
      -- every limit point is a closed share vector
      ∀ mbar : G.ProdFun, MapClusterPt mbar atTop (plugInAlong cut G γ m0 τ ω) →
        G.IsClosedShare mbar := by
  exact Skeleton.plugIn_finished_records_limits hadm cut hm0 hQ hQpos P τ hdata

/-- **Witness skeleton** `S → ⟨A⟩ | ⟨B⟩ | s`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b` on `Fin 3`
(`S = 0`, `A = 1`, `B = 2`): at `S` production `0` is `⟨A⟩`, `1` is `⟨B⟩`, `2` is `s`; at `A` and
`B` production `0` is the binary stay, `1` the exit. The statement about it is
`witness_pathDependentWallGrammar_path_dependent_limits`. -/
def pathDependentWallGrammar : Skeleton (Fin 3) where
  Production R := Fin (if R = 0 then 3 else 2)
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S :=
    if R = 0 then (if p.val = 0 ∧ S = 1 then 1 else if p.val = 1 ∧ S = 2 then 1 else 0)
    else (if p.val = 0 ∧ S = R then 2 else 0)
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The law approaching the critical point on `pathDependentWallGrammar`: `S (r, r, 1 − 2r)`,
`A (1/2 − ε_A, 1/2 + ε_A)`, `B (1/2 − ε_B, 1/2 + ε_B)`. -/
noncomputable def pathDependentWallLaw (r εA εB : ℝ) : pathDependentWallGrammar.ProdFun := fun R p
    =>
  if R = 0 then (if p.val = 2 then 1 - 2 * r else r)
  else if R = 1 then (if p.val = 0 then 1 / 2 - εA else 1 / 2 + εA)
  else (if p.val = 0 then 1 / 2 - εB else 1 / 2 + εB)

/-- **E-VI-39 (c), witness: the limit depends on the path** (VI.39(c), witness; a witness
grammar). On `S → ⟨A⟩ | ⟨B⟩ | s` with equal probability `r` on `⟨A⟩` and `⟨B⟩`, `A → ⟨A⟩⟨A⟩ | a`,
`B → ⟨B⟩⟨B⟩ | b`, critical at `(1/2, 1/2)` (two maximal critical components for `S`), approached at
the unit charge along the stay rows `(1/2 − ε_A, 1/2 − ε_B)`: along `(ε_A, ε_B) = (ε, ε)`, `(ε, ε²)`
and `(ε, 2ε)`, `ε ↓ 0`, the shares at `S` (in the order `⟨A⟩`, `⟨B⟩`, `s`) tend to `(3/2, 3/2, 0)`,
`(0, 3, 0)` and `(2, 1, 0)`, while `A` and `B` tend to `(2, 0)` along every approach.

Reading: the skeleton is `pathDependentWallGrammar`, the laws `pathDependentWallLaw r ε_A ε_B` for
`0 < r < 1/2`; the shares are `chartInv` at `unitCharge`; `ε ↓ 0` is `𝓝[>] 0`; "every approach" is
every sequence `(ε_A, ε_B) → 0` with positive entries. At other charges the limits at `S` are
`witness_pathDependentWallGrammar_limit_at_charge`. -/
theorem witness_pathDependentWallGrammar_path_dependent_limits :
    ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2),
      Matrix.realRadius (pathDependentWallGrammar.meanMatrix (pathDependentWallLaw r 0 0)) = 1 ∧
      (∀ p : pathDependentWallGrammar.Production 0,
        Tendsto (fun ε => pathDependentWallGrammar.chartInv pathDependentWallGrammar.unitCharge
            (pathDependentWallLaw r ε ε) 0 p) (𝓝[>] 0)
          (𝓝 (if p.val = 2 then 0 else 3 / 2))) ∧
      (∀ p : pathDependentWallGrammar.Production 0,
        Tendsto (fun ε => pathDependentWallGrammar.chartInv pathDependentWallGrammar.unitCharge
            (pathDependentWallLaw r ε (ε ^ 2)) 0 p) (𝓝[>] 0)
          (𝓝 (if p.val = 1 then 3 else 0))) ∧
      (∀ p : pathDependentWallGrammar.Production 0,
        Tendsto (fun ε => pathDependentWallGrammar.chartInv pathDependentWallGrammar.unitCharge
            (pathDependentWallLaw r ε (2 * ε)) 0 p) (𝓝[>] 0)
          (𝓝 (if p.val = 0 then 2 else if p.val = 1 then 1 else 0))) ∧
      ∀ e : ℕ → ℝ × ℝ, (∀ t, 0 < (e t).1 ∧ 0 < (e t).2) → Tendsto e atTop (𝓝 0) →
        ∀ R, R ≠ 0 → ∀ p : pathDependentWallGrammar.Production R,
          Tendsto (fun t => pathDependentWallGrammar.chartInv pathDependentWallGrammar.unitCharge
              (pathDependentWallLaw r (e t).1 (e t).2) R p) atTop
            (𝓝 (if p.val = 0 then 2 else 0)) := by
  exact PathDependentWallWitness.path_dependent_limits
/-- **E-VI-39 (c), witness: the limits move with the charge** (VI.39(c), witness; a witness
grammar). On the grammar and the critical law of
`witness_pathDependentWallGrammar_path_dependent_limits`, at every positive charge `γ` and every
`κ > 0`: along the stay rows `(1/2 − ε, 1/2 − κε)`, `ε ↓ 0`, the shares at `S` (in the order `⟨A⟩`,
`⟨B⟩`, `s`) tend to `3·(κg_A, g_B, 0)/(κg_A + g_B)`, `g_A` and `g_B` the sums of the charges of the
two productions of `A` and of `B`.

Reading: `g_A = 4c_A` and `g_B = 4c_B` for the constants `c = (γ(stay) + γ(exit))/4` of the design;
at the unit charge `g_A = g_B`, and `κ = 1, 2` are two of the paths of that witness. -/
theorem witness_pathDependentWallGrammar_limit_at_charge (γ : pathDependentWallGrammar.ProdFun)
    (hγ : pathDependentWallGrammar.IsPositiveCharge γ) :
    ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ κ : ℝ, 0 < κ → ∀ p : pathDependentWallGrammar.Production 0,
      Tendsto (fun ε => pathDependentWallGrammar.chartInv γ (pathDependentWallLaw r ε (κ * ε)) 0 p)
        (𝓝[>] 0)
        (𝓝 (if p.val = 0 then 3 * (κ * ∑ q, γ 1 q) / (κ * ∑ q, γ 1 q + ∑ q, γ 2 q)
          else if p.val = 1 then 3 * (∑ q, γ 2 q) / (κ * ∑ q, γ 1 q + ∑ q, γ 2 q) else 0)) := by
  exact fun _ hr _ hκ p =>
    PathDependentWallWitness.tendsto_chartInv_law_ratio_of_charge hγ hr.1 hr.2 hκ p


/-- **E-VI-39 (c), witness: the plug-in need not converge** (VI.39(c), witness; a witness
grammar). On `S → ⟨A⟩ | ⟨B⟩ | s` with equal probability `r` on `⟨A⟩` and `⟨B⟩`, `A → ⟨A⟩⟨A⟩ | a`,
`B → ⟨B⟩⟨B⟩ | b`, both critical at `(1/2, 1/2)`, at every positive charge and every base `m⁰`: along
independent records of the law given finishing, almost surely the plug-in's share of `⟨A⟩` at `S`
has upper limit `3` and lower limit `0`, and so has its share of `⟨B⟩`; neither has a limit.

Reading: the skeleton is `pathDependentWallGrammar`, the law `pathDependentWallLaw r 0 0` with
`0 < r < 1/2`; the records are those of `plugIn_finished_records_limits`, whose clauses leave this
rule out (two critical components are maximal for `S`). Full arm. -/
theorem witness_pathDependentWallGrammar_plugIn_oscillates {r : ℝ} (hr0 : 0 < r)
    (hr : r < 1 / 2) (γ : pathDependentWallGrammar.ProdFun)
    (hγ : pathDependentWallGrammar.IsPositiveCharge γ) (m0 : pathDependentWallGrammar.ProdFun)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : ℕ → Ω → pathDependentWallGrammar.Derivation 0)
    (hdata : pathDependentWallGrammar.IsDataSample P τ
      (finishedRecordLaw pathDependentWallGrammar (pathDependentWallLaw r 0 0) 0)) :
    (∀ᵐ ω ∂P, ∀ p : pathDependentWallGrammar.Production 0, p.val ≠ 2 →
      limsup (fun n => plugInAt false (sampleCorpus (fun i => τ i ω) n) γ m0 0 p) atTop = 3 ∧
      liminf (fun n => plugInAt false (sampleCorpus (fun i => τ i ω) n) γ m0 0 p) atTop = 0) ∧
    ∀ᵐ ω ∂P, ∀ p : pathDependentWallGrammar.Production 0, p.val ≠ 2 → ¬ ∃ l : ℝ,
      Tendsto (fun n => plugInAt false (sampleCorpus (fun i => τ i ω) n) γ m0 0 p) atTop
        (𝓝 l) := by
  exact ⟨(PlugInOscillationWitness.limsup_liminf_plugIn_finished_records hr0 hr hγ m0 P τ
    hdata).mono
      fun _ h p hp => h p fun e => hp (congrArg Fin.val e),
    (PlugInOscillationWitness.ae_not_tendsto_plugIn_finished_records hr0 hr hγ m0 P τ hdata).mono
      fun _ h p hp => h p fun e => hp (congrArg Fin.val e)⟩

/-! ### VI.40 — the M-step is the moment-matching projection -/

/-- **E-VI-40 (a), the Pythagorean identity** (VI.40(a); either arm by clause (C)). At every charge
`γ`, for every law `μ` on `Der(s)` with finite expected size, let `m⁺_μ` be the M-step at `μ` (`m⁰`
on the rules `μ` never visits) and `P⁺_μ` its pricing output. For every gated closed share vector
`m` and its pricing output `P_m`, at every positive charge, `KL_s(μ ‖ P_m) = KL_s(μ ‖ P⁺_μ) +
KL_s(P⁺_μ ‖ P_m)` in `[0, ∞]`, with `KL_s(μ ‖ P⁺_μ)` finite: `P⁺_μ` is the law of a gated closed
share vector closest to `μ`, unique on the rules `μ` visits.

Reading: the M-step is `mStepAt` (VI.9(a)); the pricing output of a closed share vector is the
derivation law of its mask's pricing, `repricedMeasureAt` (its rows `repricedOutput`); `KL_s` is
`InformationTheory.discreteRelEntropy` of derivation laws, in `[0, ∞]`; "at every positive charge"
is any arm `cut'` and any admissible charge `γ'` for `P_m`; "the rules `μ` visits" are those of
positive expected count (`ruleMass` of `expectedCountsUnder μ`), and "unique" is: a competitor at
the same divergence has the same output rows there. -/
theorem arm_mStep_pythagorean {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (μ : Measure (G.Derivation s)) [IsProbabilityMeasure μ]
    (hμ : G.HasFiniteMeanSize μ) :
    InformationTheory.discreteRelEntropy μ
        (repricedMeasureAt cut G γ (mStepAt cut G γ m0 μ) s) ≠ ⊤ ∧
    ∀ (cut' : Bool) (γ' : G.ProdFun), G.IsAdmissibleGrammar s γ' →
      ∀ m : G.ProdFun, (G.cutIf cut').IsGatedClosedShare m →
        InformationTheory.discreteRelEntropy μ (repricedMeasureAt cut' G γ' m s) =
          InformationTheory.discreteRelEntropy μ
              (repricedMeasureAt cut G γ (mStepAt cut G γ m0 μ) s) +
            InformationTheory.discreteRelEntropy
              (repricedMeasureAt cut G γ (mStepAt cut G γ m0 μ) s)
              (repricedMeasureAt cut' G γ' m s) ∧
        (InformationTheory.discreteRelEntropy μ (repricedMeasureAt cut' G γ' m s) =
            InformationTheory.discreteRelEntropy μ
              (repricedMeasureAt cut G γ (mStepAt cut G γ m0 μ) s) →
          ∀ R, 0 < G.ruleMass (G.expectedCountsUnder μ) R → ∀ p : G.Production R,
            (G.cutIf cut').repricedOutput γ' m R p =
              (G.cutIf cut).repricedOutput γ (mStepAt cut G γ m0 μ) R p) := by
  exact Skeleton.arm_mStep_pythagorean G s γ hadm cut hm0 μ hμ

/-- **E-VI-40 (b), moment matching** (VI.40(b); either arm by clause (C)). Under the hypotheses of
`arm_mStep_pythagorean`, `t^{P⁺_μ}_s = t^μ_s`, so `𝔼_{P⁺_μ} X^f_s = 𝔼_μ X^f_s` for every statistic
`f` on the productions (every such `f` is bounded, the productions being finitely many), among them
the expected charge at every charge and the expected size.

Reading: `t^μ_s` is `expectedCountsUnder μ`; `X^f(τ) = Σ_u f(p_u)` is `Σ_{(R,p)} f(p)·N_p(τ)` with
`N_p` = `Derivation.useCount`; the expectations are Bochner integrals (finite: the expected uses are
finite under both laws). -/
theorem arm_mStep_moments {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (μ : Measure (G.Derivation s)) [IsProbabilityMeasure μ]
    (hμ : G.HasFiniteMeanSize μ) :
    G.expectedCountsUnder (repricedMeasureAt cut G γ (mStepAt cut G γ m0 μ) s) =
      G.expectedCountsUnder μ ∧
    ∀ f : G.ProdFun,
      ∫ τ, (∑ a : Σ T, G.Production T, f a.1 a.2 * (τ.useCount a : ℝ))
          ∂(repricedMeasureAt cut G γ (mStepAt cut G γ m0 μ) s) =
        ∫ τ, (∑ a : Σ T, G.Production T, f a.1 a.2 * (τ.useCount a : ℝ)) ∂μ := by
  exact Skeleton.arm_mStep_moments G s γ hadm cut hm0 μ hμ

/-- **E-VI-40 (c)(i), the plug-in reproduces the mean accumulated charge** (VI.40(c)(i); either arm
by clause (C)). At every corpus `𝒟`, the expected charge from `s` of the plug-in's
pricing output is, at every charge `γ'`, the corpus's weighted mean accumulated charge
`Σ_i ω_i Γ_{γ'}(τ_i) / Σ_i ω_i`; under (DM), unweighted, its expectation is the solved charge
at the true shares at every sample size: `𝔼 Γ̂^pl(s) = Γ̄_{γ,m_true}(s)`.

Reading: the plug-in's pricing output is `repricedOutput` of `plugInAt` on the priced skeleton; the
expected charge of a law at `γ'` is `expectedCharge γ'` (I.D11), read at `s`; on the
full arm at `γ' = γ` it is `Γ̂^pl(s)`, and the true one is `Γ̄_{γ,m_true}(s)`. The accumulated
charge of a derivation is `accumulatedCharge` (in `[0, ∞]`, finite), read by `toReal`. The corpus
has at least one derivation (`0 < c.size`: the plug-in reads a nonempty corpus). "Every sample size"
is every `n ≥ 1` (the corpus of the first `n` draws). -/
theorem arm_plugIn_meanAccumulatedCharge {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) :
    (∀ (c : G.Corpus s), 0 < c.size → ∀ γ' : G.ProdFun, G.IsPositiveCharge γ' →
      G.expectedCharge γ' ((G.cutIf cut).repricedOutput γ (plugInAt (G := G) cut c γ m0)) s =
        (∑ i, c.weight i * (G.accumulatedCharge γ' s (c.tree i)).toReal) / ∑ i, c.weight i) ∧
    ∀ (mstar : G.ProdFun), G.IsShareVector mstar →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (τ : ℕ → Ω → G.Derivation s), G.IsDataSample P τ (G.shareLaw cut γ mstar s) →
        ∀ n : ℕ, 0 < n →
          ∫ ω, G.expectedCharge γ ((G.cutIf cut).repricedOutput γ
              (plugInAt (G := G) cut (sampleCorpus (fun i => τ i ω) n) γ m0)) s ∂P =
            G.expectedCharge γ (G.drawnChart cut γ mstar) s := by
  exact Skeleton.arm_plugIn_meanAccumulatedCharge G s γ hadm cut hm0

/-- **E-VI-40 (c)(ii), EM's M-step is an instance** (VI.40(c)(ii); either arm by clause (C)). At
a gated closed share vector `m` that feeds the observations, the posterior mixture `P^post_m` is a
law on `Der(s)` with finite expected size; so (a), (b) hold at `μ = P^post_m`, whose M-step is EM's
step (`emStepAt` is `mStepAt` at the posterior mixture by definition).

Reading: the observations are `G.ObservationData s`; "feeds" is `IsFedAt`, which carries the gated
closedness of `m` inside it (`isFed_arm_iff`), so no separate binder states it; the
posterior mixture is `posteriorMix` of the law at `m` (`repricedMeasureAt`). -/
theorem posteriorMix_isProbabilityMeasure_hasFiniteMeanSize_of_isFed {V : Type*} [Fintype V]
    [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (d : G.ObservationData s)
    (m : G.ProdFun) (hfed : IsFedAt cut G γ d m) :
    IsProbabilityMeasure (d.posteriorMix (repricedMeasureAt cut G γ m s)) ∧
    G.HasFiniteMeanSize (d.posteriorMix (repricedMeasureAt cut G γ m s)) := by
  exact Skeleton.posteriorMix_isProbabilityMeasure_hasFiniteMeanSize_of_isFed G hadm cut d hfed

/-- **E-VI-40 (c)(iii), the merge back is an instance** (VI.40(c)(iii); either arm of each grammar
by clause (C)). For a refinement `G♯` of `G` and a gated closed share vector `m♯` of `G♯`, the
forgotten law `μ = φ_* P♯` is a law on `Der(s)` with finite expected size; so (a) holds at `μ`,
whose M-step is VI.35(d)'s merge back (`mergeBackAt` is `mStepAt` at the forgotten law by
definition), and VI.35(d)'s closest pricing is (a).

Reading: the refinement and the forgotten law as in `mergeBack_closest`. -/
theorem forgottenLaw_isProbabilityMeasure_hasFiniteMeanSize {V V' : Type*} [Fintype V] [Fintype V']
    [DecidableEq V']
    (G : Skeleton V) (s : V) (G' : Skeleton V') (s' : V')
    (r : GrammarCoarsening.Refinement G' s' G s) (γ' : G'.ProdFun)
    (hadm' : G'.IsAdmissibleGrammar s' γ') (cut' : Bool) (m' : G'.ProdFun)
    (hm' : (G'.cutIf cut').IsGatedClosedShare m') :
    IsProbabilityMeasure (forgottenLaw r cut' γ' m') ∧
    G.HasFiniteMeanSize (forgottenLaw r cut' γ' m') := by
  exact ⟨(@GrammarCoarsening.Refinement.forgotten_theory _ _ _ _ (Classical.decEq V) _ _ _ _ _ r _
      hadm' cut' _ hm').1,
    (@GrammarCoarsening.Refinement.forgotten_theory _ _ _ _ (Classical.decEq V) _ _ _ _ _ r _
      hadm' cut' _ hm').2.1⟩

/-- **E-VI-40 (c)(iv), the average of fitted grammars** (VI.40(c)(iv); either arm by clause (C)).
For pricing outputs `P_1, …, P_K` on `G` (any arms, any charges, any share vectors) and proportions
`fr_1, …, fr_K > 0` summing to one, the count vector `N := Σ_k fr_k t^{P_k}_s` conserves flow with
root mass `𝟙_s`, and at every charge `γ` its share map is `m⁺_μ` at the mixture
`μ := Σ_k fr_k P_k` (a law, no grammar in general) — one law at every charge, whose output rows are
`Σ_k fr_k v_k(R) P_k(p|R) / Σ_k fr_k v_k(R)`, the pricing closest to the mixture
(`arm_mStep_pythagorean` at `μ`), whose expected charge at every charge `γ'` is `Σ_k fr_k
Γ̄^{γ'}_{P_k}(s)`.

Reading: `P_k` is the law of `(γ_k, m_k)` on arm `cut_k`: rows `G.drawnChart`, derivation law
`G.shareLaw`, expected uses `G.drawnUses`, tree-law visitation `G.treeLawVisitation` of the rows;
the share map of `N` is `countSystemShares` of the priced skeleton (VI.24(b)); its output rows are
`drawnChart` at it; the mixture is the measure `Σ_k fr_k • P_k`; the expected charge of
a law is `expectedCharge` (I.D11). -/
theorem countSystemShares_mixture_theory {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s
    : V)
    (K : ℕ) (fr : Fin K → ℝ) (hfr : ∀ k, 0 < fr k) (hfr1 : ∑ k, fr k = 1) (cuts : Fin K → Bool)
    (γs ms : Fin K → G.ProdFun) (hγs : ∀ k, G.IsAdmissibleGrammar s (γs k))
    (hms : ∀ k, G.IsShareVector (ms k)) :
    G.ConservesFlow (fun R p => ∑ k, fr k * G.drawnUses (cuts k) (γs k) (ms k) s R p)
        (Pi.single s 1) ∧
    IsProbabilityMeasure (∑ k, ENNReal.ofReal (fr k) • G.shareLaw (cuts k) (γs k) (ms k) s) ∧
    G.HasFiniteMeanSize (∑ k, ENNReal.ofReal (fr k) • G.shareLaw (cuts k) (γs k) (ms k) s) ∧
    ∀ (cut : Bool) (γ m0 : G.ProdFun), G.IsAdmissibleGrammar s γ → G.IsShareVector m0 →
      (G.cutIf cut).countSystemShares γ m0
          (fun R p => ∑ k, fr k * G.drawnUses (cuts k) (γs k) (ms k) s R p) =
        mStepAt cut G γ m0 (∑ k, ENNReal.ofReal (fr k) • G.shareLaw (cuts k) (γs k) (ms k) s) ∧
      (∀ R (p : G.Production R),
        G.drawnChart cut γ ((G.cutIf cut).countSystemShares γ m0
            (fun R p => ∑ k, fr k * G.drawnUses (cuts k) (γs k) (ms k) s R p)) R p =
          (∑ k, fr k * G.treeLawVisitation (G.drawnChart (cuts k) (γs k) (ms k)) s R *
              G.drawnChart (cuts k) (γs k) (ms k) R p) /
            ∑ k, fr k * G.treeLawVisitation (G.drawnChart (cuts k) (γs k) (ms k)) s R) ∧
      ∀ γ' : G.ProdFun, G.IsPositiveCharge γ' →
        G.expectedCharge γ' (G.drawnChart cut γ ((G.cutIf cut).countSystemShares γ m0
            (fun R p => ∑ k, fr k * G.drawnUses (cuts k) (γs k) (ms k) s R p))) s =
          ∑ k, fr k * G.expectedCharge γ' (G.drawnChart (cuts k) (γs k) (ms k)) s := by
  exact Skeleton.countSystemShares_mixture_theory G s K fr hfr hfr1 cuts γs ms hγs hms

/-- The charge `(1, 3; 1, 0.5)` on `shareMixingGrammar` (reference production first at each
rule). -/
noncomputable def shareMixingCharge : shareMixingGrammar.ProdFun :=
  fun R p => cond (show Bool from p) 1 (if R = 0 then 3 else 0.5)

/-- **E-VI-40 (d)(i), witness: share mixing is not the average, at two charges** (VI.40(d)(i); a
witness grammar). On VI.15(c)'s grammar `R₁ → ⟨R₂⟩⟨R₂⟩ | ε`, `R₂ → ⟨R₁⟩⟨R₁⟩ | ε`, VI.15(c)'s two
laws `P_A`, `P_B` held fixed and read off at each charge: the midpoint of their share vectors prices
`P(R₁ → ⟨R₂⟩⟨R₂⟩ | R₁)` below `11/20` at the unit charge and above `11/20` at the charges
`(1, 3; 1, 0.5)`, while the average of (c)(iv) at equal proportions (from `R₁`) gives exactly
`11/20` at both (its rows read no charge). The midpoint's row is `≈ 0.426` at the unit charge and
`≈ 0.587` at the other, each within `1/2000`.

Reading: the skeleton is `shareMixingGrammar` (`R₁ = 0`, production `true` the reference); `P_A`,
`P_B` are `chart` at `unitCharge` of `shareMixingSharesA`, `shareMixingSharesB`; read off at `γ` by
`chartInv γ`; the midpoint is priced by `chart γ`; the average's row at `R₁` is
`(v_A(R₁) P_A + v_B(R₁) P_B)/(v_A(R₁) + v_B(R₁))` with `v` the tree-law visitation from `R₁`
(`treeLawVisitation`); the charges are `unitCharge` and `shareMixingCharge`. -/
theorem witness_shareMixingGrammar_midpoint_ne_average :
    (shareMixingGrammar.treeLawVisitation (shareMixingGrammar.chart shareMixingGrammar.unitCharge
        shareMixingSharesA)
        0 0
          * shareMixingGrammar.chart shareMixingGrammar.unitCharge shareMixingSharesA 0 true +
        shareMixingGrammar.treeLawVisitation
            (shareMixingGrammar.chart shareMixingGrammar.unitCharge shareMixingSharesB) 0 0
          * shareMixingGrammar.chart shareMixingGrammar.unitCharge shareMixingSharesB 0 true) /
      (shareMixingGrammar.treeLawVisitation
          (shareMixingGrammar.chart shareMixingGrammar.unitCharge shareMixingSharesA) 0 0 +
        shareMixingGrammar.treeLawVisitation
          (shareMixingGrammar.chart shareMixingGrammar.unitCharge shareMixingSharesB) 0 0) = 11 / 20
              ∧
    shareMixingGrammar.chart shareMixingGrammar.unitCharge (fun R p =>
        (shareMixingGrammar.chartInv shareMixingGrammar.unitCharge
            (shareMixingGrammar.chart shareMixingGrammar.unitCharge shareMixingSharesA) R p +
          shareMixingGrammar.chartInv shareMixingGrammar.unitCharge
            (shareMixingGrammar.chart shareMixingGrammar.unitCharge shareMixingSharesB) R p) / 2) 0
                true <
      11 / 20 ∧
    11 / 20 < shareMixingGrammar.chart shareMixingCharge (fun R p =>
        (shareMixingGrammar.chartInv shareMixingCharge
            (shareMixingGrammar.chart shareMixingGrammar.unitCharge shareMixingSharesA) R p +
          shareMixingGrammar.chartInv shareMixingCharge
            (shareMixingGrammar.chart shareMixingGrammar.unitCharge shareMixingSharesB) R p) / 2) 0
                true ∧
    |shareMixingGrammar.chart shareMixingGrammar.unitCharge (fun R p =>
        (shareMixingGrammar.chartInv shareMixingGrammar.unitCharge
            (shareMixingGrammar.chart shareMixingGrammar.unitCharge shareMixingSharesA) R p +
          shareMixingGrammar.chartInv shareMixingGrammar.unitCharge
            (shareMixingGrammar.chart shareMixingGrammar.unitCharge shareMixingSharesB) R p) / 2) 0
                true - 0.426| < 1 / 2000 ∧
    |shareMixingGrammar.chart shareMixingCharge (fun R p =>
        (shareMixingGrammar.chartInv shareMixingCharge
            (shareMixingGrammar.chart shareMixingGrammar.unitCharge shareMixingSharesA) R p +
          shareMixingGrammar.chartInv shareMixingCharge
            (shareMixingGrammar.chart shareMixingGrammar.unitCharge shareMixingSharesB) R p) / 2) 0
                true - 0.587| < 1 / 2000 := by
  exact ⟨ShareAverageWitness.average_eq, ShareAverageWitness.midpoint_unit_lt,
    ShareAverageWitness.midpoint_charge_gt, ShareAverageWitness.abs_midpoint_unit_sub_lt,
    ShareAverageWitness.abs_midpoint_charge_sub_lt⟩

/-- **Witness skeleton** `S → ⟨S⟩⟨A⟩ | ε`, `A → ⟨A⟩⟨A⟩ | ε` on `Fin 2` (`S = 0`, `A = 1`; production
`true` the reference production, `false` the terminal one). The statement about it is
`witness_shareAverageChain_chargedLfp_midpoint_lt`. -/
def shareAverageChain : Skeleton (Fin 2) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := cond (show Bool from p) (if R = 0 then 1 else if S = 1 then 2 else 0) 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The share vector `(1.6, 0.4; 1.9, 0.1)` on `shareAverageChain` (reference production first). -/
noncomputable def shareAverageChainFirstShares : shareAverageChain.ProdFun :=
  fun R p => cond (show Bool from p) (if R = 0 then 1.6 else 1.9) (if R = 0 then 0.4 else 0.1)

/-- The share vector `(1.8, 0.2; 0.1, 1.9)` on `shareAverageChain` (reference production first). -/
noncomputable def shareAverageChainSecondShares : shareAverageChain.ProdFun :=
  fun R p => cond (show Bool from p) (if R = 0 then 1.8 else 0.1) (if R = 0 then 0.2 else 1.9)

/-- **E-VI-40 (d)(ii), witness: the share midpoint falls below both ends** (VI.40(d)(ii); a witness
grammar). On `S → ⟨S⟩⟨A⟩ | ε`, `A → ⟨A⟩⟨A⟩ | ε` at the unit charge, with share vectors
`(1.6, 0.4; 1.9, 0.1)` and `(1.8, 0.2; 0.1, 1.9)`, `Γ̄(S)` at the share midpoint is below its values
at both ends, while (c)(iv)'s average at equal proportions has `Γ̄(S)` equal to the mean of the two
end values, between them. The values are `Γ̄(S) ≈ 3.996` and `≈ 4.023` at the ends and `≈ 3.446` at
the share midpoint, each within `1/2000`.

Reading: the skeleton is `shareAverageChain`; `Γ̄(S)` is `chargedLfp` at `unitCharge` read at
`S = 0`; the average is `countSystemShares` of the averaged expected uses (`drawnUses`, full arm),
with base shares `𝟙` (they do not enter: the averaged uses are positive). -/
theorem witness_shareAverageChain_chargedLfp_midpoint_lt :
    shareAverageChain.chargedLfp shareAverageChain.unitCharge (fun R p =>
        (shareAverageChainFirstShares R p + shareAverageChainSecondShares R p) / 2) 0 <
      shareAverageChain.chargedLfp shareAverageChain.unitCharge shareAverageChainFirstShares 0 ∧
    shareAverageChain.chargedLfp shareAverageChain.unitCharge (fun R p =>
        (shareAverageChainFirstShares R p + shareAverageChainSecondShares R p) / 2) 0 <
      shareAverageChain.chargedLfp shareAverageChain.unitCharge shareAverageChainSecondShares 0 ∧
    shareAverageChain.chargedLfp shareAverageChain.unitCharge
        (shareAverageChain.countSystemShares shareAverageChain.unitCharge (fun _ _ => 1) (fun R p =>
          (shareAverageChain.drawnUses false shareAverageChain.unitCharge
              shareAverageChainFirstShares 0 R p +
            shareAverageChain.drawnUses false shareAverageChain.unitCharge
                shareAverageChainSecondShares 0 R p) /
            2)) 0 =
      (shareAverageChain.chargedLfp shareAverageChain.unitCharge shareAverageChainFirstShares 0 +
        shareAverageChain.chargedLfp shareAverageChain.unitCharge shareAverageChainSecondShares 0) /
        2 ∧
    |shareAverageChain.chargedLfp shareAverageChain.unitCharge shareAverageChainFirstShares 0 -
      3.996| < 1 / 2000 ∧
    |shareAverageChain.chargedLfp shareAverageChain.unitCharge shareAverageChainSecondShares 0 -
      4.023| < 1 / 2000 ∧
    |shareAverageChain.chargedLfp shareAverageChain.unitCharge (fun R p =>
        (shareAverageChainFirstShares R p + shareAverageChainSecondShares R p) / 2) 0 -
      3.446| < 1 / 2000 := by
  exact ⟨ShareAverageWitness.chain_midpoint_lt.1, ShareAverageWitness.chain_midpoint_lt.2,
    ShareAverageWitness.chain_average_eq, ShareAverageWitness.abs_chain_chargedLfp_sub_lt⟩

/-! ### VI.41 — a linear objective on the expected uses -/

section LinearObjective

variable {V : Type*} [Fintype V]

/-- The value `Σ_p lin(p) N(p)` of a vector on productions under a linear objective `lin`. -/
def linValue (G : Skeleton V) (lin N : G.ProdFun) : ℝ := ∑ R, ∑ p : G.Production R, lin R p * N R p

/-- The polyhedron `𝒩`: the vectors conserving flow with root mass `𝟙_s` (nonnegative, VI.D3) that
meet the count conditions `(a_i, a_{i,0})`. -/
def flowPolyhedron [DecidableEq V] (G : Skeleton V) (s : V) {k : ℕ} (a : Fin k → G.ProdFun)
    (abar : Fin k → ℝ) : Set G.ProdFun :=
  {N | G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N}

/-- The value `val := sup_{N∈𝒩} Σ_p lin(p) N(p)` of the linear program, in `[−∞, ∞]`. -/
noncomputable def lpValue [DecidableEq V] (G : Skeleton V) (s : V) {k : ℕ}
    (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) (lin : G.ProdFun) : EReal :=
  ⨆ N ∈ flowPolyhedron G s a abar, (linValue G lin N : EReal)

end LinearObjective

/-- **E-VI-41 (a), the value bounds every law** (VI.41(a), first sentence). Let `G` be a skeleton
with start `s`, `(a_i, a_{i,0})_{i≤k}` count conditions and `lin` real on the productions. Every law
`μ` on `Der(s)` with finite expected uses meeting the conditions has `Σ_p lin(p) t^μ_s(p) ≤ val`.

Reading: `t^μ_s` is `expectedCountsUnder μ`; "finite expected uses" is finite expected size
(`HasFiniteMeanSize`; the productions are finitely many); `val` is `lpValue`.

Widened: `𝒩` is not assumed nonempty; when such a law exists, its expected uses are in `𝒩`. -/
theorem sum_mul_expectedCountsUnder_le_iSup_flow {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    {k : ℕ} (a : Fin k → G.ProdFun)
    (abar : Fin k → ℝ) (lin : G.ProdFun) :
    ∀ μ : Measure (G.Derivation s), IsProbabilityMeasure μ → G.HasFiniteMeanSize μ →
      G.MeetsCountConditions a abar (G.expectedCountsUnder μ) →
      (linValue G lin (G.expectedCountsUnder μ) : EReal) ≤ lpValue G s a abar lin := by
  exact Skeleton.sum_mul_expectedCountsUnder_le_iSup_flow a abar lin

/-- **E-VI-41 (a), at a strictly positive flow the laws and the share vectors approach the value**
(VI.41(a), second sentence). Let `G` be an admissible grammar with start `s`. If some strictly
positive vector conserving flow with root mass `𝟙_s` meets the conditions, with equality allowed,
the supremum of `Σ_p lin(p) t^μ_s(p)` over the laws meeting the conditions is `val`, finite or not,
and so is the supremum over the share vectors whose expected uses meet them, at every charge, on
either arm.

Reading: the laws are probability measures on `Der(s)` of finite expected size; the share vectors'
expected uses are `drawnUses` at an admissible charge on the arm `cut`; suprema are in `EReal`. -/
theorem iSup_expectedCountsUnder_eq_iSup_flow {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) {k : ℕ} (a : Fin k → G.ProdFun)
    (abar : Fin k → ℝ) (lin : G.ProdFun)
    (hpos : ∃ N : G.ProdFun, (∀ R (p : G.Production R), 0 < N R p) ∧
      G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N) :
    (⨆ (μ : Measure (G.Derivation s)) (_ : IsProbabilityMeasure μ ∧ G.HasFiniteMeanSize μ ∧
        G.MeetsCountConditions a abar (G.expectedCountsUnder μ)),
        (linValue G lin (G.expectedCountsUnder μ) : EReal)) = lpValue G s a abar lin ∧
    ∀ (cut : Bool) (γ' : G.ProdFun), G.IsAdmissibleGrammar s γ' →
      (⨆ (m : G.ProdFun) (_ : G.IsShareVector m ∧
          G.MeetsCountConditions a abar (G.drawnUses cut γ' m s)),
          (linValue G lin (G.drawnUses cut γ' m s) : EReal)) = lpValue G s a abar lin := by
  exact Skeleton.iSup_expectedCountsUnder_eq_iSup_flow hadm a abar lin hpos

/-- **E-VI-41 (b), vertices** (VI.41(b)). With `𝒩` nonempty, if `val < ∞` it is attained on `𝒩` at
a vertex, which has at most `|V| + k` positive entries.

Reading: a vertex is an extreme point (`Set.extremePoints ℝ`) of `𝒩` (`flowPolyhedron`); the
positive entries are counted over all productions `⟨R, p⟩`.

Widened: no admissibility is read: `𝒩` is a polyhedron in the nonnegative orthant
given by the `|V|` flow equations and `k` inequalities on every skeleton. -/
theorem exists_mem_extremePoints_flow_eq_iSup {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V) (s : V) {k : ℕ}
    (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) (lin : G.ProdFun)
    (hne : (flowPolyhedron G s a abar).Nonempty) (hval : lpValue G s a abar lin < ⊤) :
    ∃ N ∈ Set.extremePoints ℝ (flowPolyhedron G s a abar),
      (linValue G lin N : EReal) = lpValue G s a abar lin ∧
      (Finset.univ.filter fun x : Σ R, G.Production R => 0 < N x.1 x.2).card ≤
        Fintype.card V + k := by
  exact Skeleton.exists_mem_extremePoints_flow_eq_iSup G s a abar lin hne hval

/-- **E-VI-41 (c), attainment** (VI.41(c)). Under the hypotheses of
`sum_mul_expectedCountsUnder_le_iSup_flow`, `val` is attained by a law on `Der(s)` iff some `N ∈ 𝒩`
of value `val` is anchored; such an `N` is the expected uses of the pricing of a closed share vector
on its support mask, at every charge, on either arm. (An optimum that is not anchored carries flow
on a cyclic component no derivation enters: the definition of anchoring read at it, VI.32(a)'s
phenomenon.)

Reading: "attained by a law" is: some probability measure on `Der(s)` of finite expected size
meeting the conditions has value `val`; anchored is `IsAnchored` at root mass `𝟙_s`; the closed
share vector is `countSystemShares` of the priced skeleton, its pricing `repricedMeasureAt`.

Widened: `𝒩` is not assumed nonempty: at an empty `𝒩` the value is `⊥`, both sides of the
equivalence fail, and the second conjunct is empty. -/
theorem exists_law_eq_iSup_flow_iff {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) {k : ℕ} (a : Fin k → G.ProdFun)
    (abar : Fin k → ℝ) (lin : G.ProdFun) :
    ((∃ μ : Measure (G.Derivation s), IsProbabilityMeasure μ ∧ G.HasFiniteMeanSize μ ∧
        G.MeetsCountConditions a abar (G.expectedCountsUnder μ) ∧
        (linValue G lin (G.expectedCountsUnder μ) : EReal) = lpValue G s a abar lin) ↔
      ∃ N ∈ flowPolyhedron G s a abar, (linValue G lin N : EReal) = lpValue G s a abar lin ∧
        G.IsAnchored N (Pi.single s 1)) ∧
    ∀ N ∈ flowPolyhedron G s a abar, G.IsAnchored N (Pi.single s 1) →
      ∀ (cut : Bool) (γ' m0 : G.ProdFun), G.IsAdmissibleGrammar s γ' → G.IsShareVector m0 →
        (G.cutIf cut).IsGatedClosedShare ((G.cutIf cut).countSystemShares γ' m0 N) ∧
        G.expectedCountsUnder
            (repricedMeasureAt cut G γ' ((G.cutIf cut).countSystemShares γ' m0 N) s) = N := by
  exact Skeleton.exists_law_eq_iSup_flow_iff hadm a abar lin

/-- **E-VI-41 (c), a flow that is not anchored circulates** (VI.41(c)). A count vector `N` that
conserves flow with root mass `𝟙_s` and is not anchored carries flow on a cycle no derivation
enters: some rule `R` of positive mass lies on a cycle of productions with `N > 0` and is not
reached from `s` through productions with `N > 0`.

Reading: the cycle is a production `q` of a rule `S` with `N(q) > 0` that references `R`, and a path
from `R` back to `S` through such productions (`UsedReaches`, the path of no step included). The
statement is about every flow, an optimum of the linear program among them. -/
theorem exists_cycle_of_not_isAnchored {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (N : G.ProdFun) (hflow : G.ConservesFlow N (Pi.single s 1))
    (hna : ¬ G.IsAnchored N (Pi.single s 1)) :
    ∃ R, 0 < G.ruleMass N R ∧ ¬ CountFlow.UsedReaches G (fun T q => 0 < N T q) s R ∧
      ∃ S, ∃ q : G.Production S, 0 < N S q ∧ G.mult S q R ≠ 0 ∧
        CountFlow.UsedReaches G (fun T q => 0 < N T q) R S := by
  exact (hflow.exists_cycle_of_not_isAnchored hna).imp fun _ h =>
    ⟨h.1, h.2.1 s (by rw [Pi.single_eq_same]; exact one_pos), h.2.2⟩

/-- **Witness skeleton** `S → ⟨A⟩ | a`, `A → b⟨A⟩ | c` on `Fin 2` (`S = 0`, `A = 1`; production
`true` references `A` once, `false` is terminal). The statement about it is
`witness_linearObjectiveGrammar_optimum_not_law`. -/
def linearObjectiveGrammar : Skeleton (Fin 2) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p S := cond (show Bool from p) (if S = 1 then 1 else 0) 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The count condition "expected size at most `L`" on `linearObjectiveGrammar`: one condition,
every production weighted `1`, bound `L`. -/
noncomputable def linearObjectiveSize : Fin 1 → linearObjectiveGrammar.ProdFun := fun _ _ _ => 1

/-- The objective `t(A → b⟨A⟩)` on `linearObjectiveGrammar`. -/
noncomputable def linearObjectiveLin : linearObjectiveGrammar.ProdFun :=
  fun R p => if R = 1 then cond (show Bool from p) 1 0 else 0

/-- The circulation on `A`: `N(S → ⟨A⟩) = 0`, `N(S → a) = 1`, `N(A → b⟨A⟩) = L − 1`,
`N(A → c) = 0`. -/
noncomputable def linearObjectiveCirculation (L : ℝ) : linearObjectiveGrammar.ProdFun :=
  fun R p => if R = 0 then cond (show Bool from p) 0 1 else cond (show Bool from p) (L - 1) 0

/-- The law entering `A` with probability `ε` and leaving at rate `ε/(L − 1)`. -/
noncomputable def linearObjectiveLaw (L ε : ℝ) : linearObjectiveGrammar.ProdFun :=
  fun R p => if R = 0 then cond (show Bool from p) ε (1 - ε)
    else cond (show Bool from p) (1 - ε / (L - 1)) (ε / (L - 1))

/-- **E-VI-41 (d), witness: an optimum that is not a law** (VI.41(d); a witness grammar). On
`S → ⟨A⟩ | a`, `A → b⟨A⟩ | c`, maximise `t(A → b⟨A⟩)` at expected size at most `L > 2` (a Slater
point exists): `val = L − 1`, attained only by the circulation on `A` with `N(S → ⟨A⟩) = 0`, which
no law has. A law meeting the condition, of value at least `L − 1 − ε`, enters `A` with probability
at most `ε` and, given that it enters, applies `A → b⟨A⟩` at least `(L − 1 − ε)/ε` times in
expectation; the law entering `A` with probability `ε` and leaving at rate `ε/(L − 1)` has value
`L − 1 − ε` (at expected size `L`); every law meeting the condition that always enters `A` has value
at most `L − 2`.

Reading: the skeleton is `linearObjectiveGrammar`, the condition `linearObjectiveSize` with bound
`L`, the objective `linearObjectiveLin`, the circulation `linearObjectiveCirculation L`; laws are
probability measures on `Der(S)` of finite expected size with expected uses `expectedCountsUnder`;
"enters `A`" has probability `t^μ(S → ⟨A⟩)` (the root is the only node at `S`), so "given that it
enters, at least `(L − 1 − ε)/ε` times" is `t^μ(A → b⟨A⟩) ≥ ((L − 1 − ε)/ε)·t^μ(S → ⟨A⟩)`; the law
of rows `Q` has expected uses `v_S(R) Q(p|R)` (II.D4, `treeLawVisitation`); `0 < ε < 1`; "always
enters" is `t^μ(S → ⟨A⟩) = 1`. -/
theorem witness_linearObjectiveGrammar_optimum_not_law (L : ℝ) (hL : 2 < L) :
    (∃ N : linearObjectiveGrammar.ProdFun, (∀ R (p : linearObjectiveGrammar.Production R), 0 < N R
        p) ∧
      linearObjectiveGrammar.ConservesFlow N (Pi.single 0 1) ∧
      ∀ i, ∑ R, ∑ p : linearObjectiveGrammar.Production R, linearObjectiveSize i R p * N R p < L) ∧
    lpValue linearObjectiveGrammar 0 linearObjectiveSize (fun _ => L) linearObjectiveLin =
      ((L - 1 : ℝ) : EReal) ∧
    linearObjectiveCirculation L ∈ flowPolyhedron linearObjectiveGrammar 0 linearObjectiveSize (fun
        _ => L) ∧
    (∀ N ∈ flowPolyhedron linearObjectiveGrammar 0 linearObjectiveSize (fun _ => L),
      linValue linearObjectiveGrammar linearObjectiveLin N = L - 1 → N = linearObjectiveCirculation
          L) ∧
    (∀ μ : Measure (linearObjectiveGrammar.Derivation 0), IsProbabilityMeasure μ →
      linearObjectiveGrammar.HasFiniteMeanSize μ →
      linearObjectiveGrammar.expectedCountsUnder μ ≠ linearObjectiveCirculation L) ∧
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ μ : Measure (linearObjectiveGrammar.Derivation 0),
        IsProbabilityMeasure μ →
      linearObjectiveGrammar.HasFiniteMeanSize μ →
      linearObjectiveGrammar.MeetsCountConditions linearObjectiveSize (fun _ => L)
        (linearObjectiveGrammar.expectedCountsUnder μ) →
      L - 1 - ε ≤ linValue linearObjectiveGrammar linearObjectiveLin
          (linearObjectiveGrammar.expectedCountsUnder μ) →
      linearObjectiveGrammar.expectedCountsUnder μ 0 true ≤ ε ∧
      (L - 1 - ε) / ε * linearObjectiveGrammar.expectedCountsUnder μ 0 true ≤
        linearObjectiveGrammar.expectedCountsUnder μ 1 true) ∧
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      linearObjectiveGrammar.treeLawVisitation (linearObjectiveLaw L ε) 0 1 * linearObjectiveLaw L ε
          1 true =
        L - 1 - ε ∧
      ∑ R, ∑ p : linearObjectiveGrammar.Production R,
        linearObjectiveGrammar.treeLawVisitation (linearObjectiveLaw L ε) 0 R * linearObjectiveLaw L
            ε R p = L)
            ∧
    ∀ μ : Measure (linearObjectiveGrammar.Derivation 0), IsProbabilityMeasure μ →
      linearObjectiveGrammar.HasFiniteMeanSize μ →
      linearObjectiveGrammar.MeetsCountConditions linearObjectiveSize (fun _ => L)
        (linearObjectiveGrammar.expectedCountsUnder μ) →
      linearObjectiveGrammar.expectedCountsUnder μ 0 true = 1 →
      linValue linearObjectiveGrammar linearObjectiveLin (linearObjectiveGrammar.expectedCountsUnder
          μ) ≤ L - 2 := by
  exact LinearObjectiveWitness.optimum_not_law L hL

/-- **E-VI-41 (e), the classical form** (VI.41(e)). A linear objective bounded above on a nonempty
polyhedron in the nonnegative orthant, given by `e` equalities and `k` inequalities, attains its
supremum at a vertex with at most `e + k` positive entries (the basic feasible solutions of linear
programming).

Reading: the polyhedron is `BasicFeasibleSolution.feasibleSet A b C c`
(`{x ≥ 0 | A x = b, C x ≤ c}`, `A` with `e = |κ|` rows, `C` with `k = |μ|` rows); the objective is
`x ↦ w ⬝ᵥ x`; a vertex is an extreme point; "attains its supremum" is `IsMaxOn`. -/
theorem exists_mem_extremePoints_isMaxOn_card_pos_le {ι κ μ : Type*} [Fintype ι] [Fintype κ]
    [Fintype μ] (A : Matrix κ ι ℝ)
    (b : κ → ℝ) (C : Matrix μ ι ℝ) (c : μ → ℝ) (w : ι → ℝ)
    (hne : (BasicFeasibleSolution.feasibleSet A b C c).Nonempty)
    (hbdd : BddAbove ((fun y => w ⬝ᵥ y) '' BasicFeasibleSolution.feasibleSet A b C c)) :
    ∃ x ∈ Set.extremePoints ℝ (BasicFeasibleSolution.feasibleSet A b C c),
      IsMaxOn (fun y => w ⬝ᵥ y) (BasicFeasibleSolution.feasibleSet A b C c) x ∧
      (Finset.univ.filter fun i => 0 < x i).card ≤ Fintype.card κ + Fintype.card μ := by
  exact BasicFeasibleSolution.exists_mem_extremePoints_isMaxOn_card_pos_le A b C c w hne hbdd

/-! ### VI.42 — the gradient of the log-likelihood in share logits -/

section LogitGradient

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The count log-likelihood `LL_cnt(η) = Σ_R Σ_{p∈R} cnt(p) ln P_{γ,σ(η)}(p|R)` of a count vector
`cnt` at share logits `η`, with `P` the drawn rows of the priced skeleton. JUNK VALUE: a production
with `P(p|R) = 0` enters as `0`, where the value is `−∞` if `cnt(p) > 0`. -/
noncomputable def countLogLikAt (G : Skeleton V) (cut : Bool) (γ cnt η : G.ProdFun) : ℝ :=
  ∑ R, ∑ p : G.Production R, cnt R p * Real.log (G.drawnChart cut γ (G.softmaxShare η) R p)

/-- **The logit gradient** of VI.42(a) at `q ∈ out(R)`: `[cnt(q) − cnt(R)·σ(η)_q/n_R] +
P(q|R)(Γ̄(q) − Γ̄(R))·((I − Jᵀ)⁻¹ ld)(R)`, with `ld(S) = cnt(S)/Γ̄(S) − Σ_p cnt(p) c_p(S)/Γ̄(p)`;
`Γ̄`, `Γ̄(·)`, `J` and `c_p(S)` those of the priced skeleton at `σ(η)`, `P` its drawn rows. JUNK
VALUES: the inverse is `0` where `I − Jᵀ` is singular, and a quotient by a charge `0` is `0`. -/
noncomputable def logitGradient (G : Skeleton V) (cut : Bool) (γ cnt η : G.ProdFun) (R : V)
    (q : G.Production R) : ℝ :=
  cnt R q - G.ruleMass cnt R * G.softmaxShare η R q / G.n R +
    G.drawnChart cut γ (G.softmaxShare η) R q *
      ((G.cutIf cut).prodChargeFun γ
          ((G.cutIf cut).chargedLfp γ (G.softmaxShare η)) R q -
        (G.cutIf cut).chargedLfp γ (G.softmaxShare η) R) *
      ((1 - ((G.cutIf cut).solverJacobian γ (G.softmaxShare η))ᵀ)⁻¹ *ᵥ fun S =>
        G.ruleMass cnt S / (G.cutIf cut).chargedLfp γ (G.softmaxShare η) S -
          ∑ T, ∑ p : G.Production T, cnt T p * ((G.cutIf cut).mult T p S : ℝ) /
            (G.cutIf cut).prodChargeFun γ
              ((G.cutIf cut).chargedLfp γ (G.softmaxShare η)) T p) R

end LogitGradient

open Classical in
/-- **E-VI-42 (a), the logit gradient of a count log-likelihood** (VI.42(a); cut arm by clause (C)).
At every charge `γ` and share logits `η`, for every real vector `cnt` on the productions (neither
a sign nor flow conservation is assumed), with `LL_cnt(η) := Σ_R Σ_{p∈R} cnt(p) ln P_{γ,σ(η)}(p|R)`,
`J` the solver Jacobian and `ld(S) := cnt(S)/Γ̄(S) − Σ_p cnt(p) c_p(S)/Γ̄(p)`:
`∂LL_cnt/∂η_q = [cnt(q) − cnt(R)·σ(η)_q/n_R] + P(q|R)(Γ̄(q) − Γ̄(R))·((I − Jᵀ)⁻¹ ld)(R)` for
`q ∈ out(R)` — the observed count less the share-predicted count, plus one adjoint solve — and the
sum over each rule is zero (the gauge).

Reading: `LL_cnt` is `countLogLikAt`, the right side `logitGradient` (objects of the priced skeleton
`G.cutIf cut`, rows `drawnChart`); `σ` is `softmaxShare`; the partial derivative in `η_q` is the
derivative at `0` along the basis vector `prodBasis ⟨R, q⟩` (decidable equality of productions is
classical); `cnt(R)` is `ruleMass`.

Widened: the counts carry no sign condition: the gradient is linear in `cnt`, and the rows at `σ(η)`
are strictly positive, so every logarithm is genuine. -/
theorem cutIf_countLogLik_logitGradient {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s
    : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (η cnt : G.ProdFun) :
    (∀ R (q : G.Production R),
      HasDerivAt (fun t : ℝ => countLogLikAt G cut γ cnt (η + t • G.prodBasis ⟨R, q⟩))
        (logitGradient G cut γ cnt η R q) 0) ∧
    ∀ R, ∑ q : G.Production R, logitGradient G cut γ cnt η R q = 0 := by
  exact Skeleton.cutIf_countLogLik_logitGradient hadm cut η cnt

open Classical in
/-- **E-VI-42 (b), the observation-data form** (VI.42(b); cut arm by clause (C)). For observation
data and every share logits `η` (`σ(η) ∈ 𝔽` holds at every `η`, VI.9(b)), the gradient of the fit
`LL` in the share logits is (a) at the E-step counts `N_{σ(η)}` (Fisher's identity in shares, as in
VI.9(d)).

Reading: the fit is `ln` of the observed likelihood `emLikelihoodAt`, strictly positive at every
strictly positive share vector; `σ(η) ∈ 𝔽` is `IsFedAt`, a theorem at a softmax share vector
(`isFed_arm_of_isShareVector`) rather than a binder; the E-step counts are
`emCounts` (the expected counts of the posterior mixture); the partial derivatives as in
`cutIf_countLogLik_logitGradient`. -/
theorem hasDerivAt_log_emLikelihoodAt_logitGradient {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (d : G.ObservationData s)
    (η : G.ProdFun) :
    ∀ R (q : G.Production R),
      HasDerivAt
        (fun t : ℝ =>
          Real.log (emLikelihoodAt cut G γ d (G.softmaxShare (η + t • G.prodBasis ⟨R, q⟩))))
        (logitGradient G cut γ (emCounts cut G γ d (G.softmaxShare η)) η R q) 0 := by
  exact fun R q => Skeleton.cutIf_hasDerivAt_log_emLikelihood_of_countLogLik hadm cut d η _
    ((Skeleton.cutIf_countLogLik_logitGradient hadm cut η _).1 R q)

/-- **E-VI-42 (c), every logit step is safe** (VI.42(c); cut arm by clause (C)). Every point a step
rule produces in `η` — a gradient step, a sampler's proposal, a parametrised model's output — is a
share vector whose law is safe (VI.18). A short enough gradient step raises the fit
(`exists_lt_countLogLik_gradientStep`, `exists_lt_log_emLikelihood_gradientStep`); ascent at a step
length fixed in advance and convergence are not stated.

Reading: "every point a step rule produces" is every `η` (no step rule enters the statement); "safe"
is `PricesSafely` (`softmaxShare_range_gauge_pricesSafely`). -/
theorem softmaxShare_isShareVector_pricesSafely {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) :
    ∀ η : G.ProdFun,
      G.IsShareVector (G.softmaxShare η) ∧ PricesSafely G cut γ (G.softmaxShare η) := by
  exact fun η => ⟨⟨G.softmaxShare_pos η, G.softmaxShare_isShareNormalized η⟩,
    Skeleton.isNonnegFixedPoint_softmaxShare G s hadm cut η,
    Skeleton.drawnChart_safe hadm cut ⟨G.softmaxShare_pos η, G.softmaxShare_isShareNormalized η⟩⟩

/-- **E-VI-42 (c), a short enough gradient step raises the count log-likelihood** (VI.42(c); cut arm
by clause (C)). At an admissible charge, for every count vector and every `η`: where the gradient
`g` of `LL_cnt` in the share logits is not zero, there is `t₀ > 0` with
`LL_cnt(η) < LL_cnt(η + t·g)` for every `0 < t < t₀`.

Reading: `g` is given by its entries, the partial derivatives at `η`
(`cutIf_countLogLik_logitGradient` gives them); the step is taken in the logits. `t₀` depends on
`η`: no step length fixed in advance is given, and the convergence of repeated steps is not stated.
-/
theorem exists_lt_countLogLik_gradientStep {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    {s : V} {γ : G.ProdFun} [DecidableEq (Σ R : V, G.Production R)]
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    (cnt η : G.ProdFun) {g : G.ProdFun}
    (hg : ∀ R (q : G.Production R), HasDerivAt (fun t : ℝ => ∑ T, ∑ p : G.Production T,
      cnt T p * Real.log (G.drawnChart cut γ (G.softmaxShare (η + t • G.prodBasis ⟨R, q⟩)) T p))
      (g R q) 0) (hg0 : g ≠ 0) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      ∑ T, ∑ p : G.Production T, cnt T p * Real.log (G.drawnChart cut γ (G.softmaxShare η) T p) <
        ∑ T, ∑ p : G.Production T,
          cnt T p * Real.log (G.drawnChart cut γ (G.softmaxShare (η + t • g)) T p) := by
  exact Skeleton.exists_lt_countLogLik_gradientStep hadm cut cnt η hg hg0

/-- **E-VI-42 (c), a short enough gradient step raises the observed fit** (VI.42(c); cut arm by
clause (C)). The statement of `exists_lt_countLogLik_gradientStep` for the logarithm of the observed
likelihood of observation data.

Reading: as there; `hasDerivAt_log_emLikelihoodAt_logitGradient` gives the partial derivatives. -/
theorem exists_lt_log_emLikelihood_gradientStep {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V}
    {s : V} {γ : G.ProdFun} [DecidableEq (Σ R : V, G.Production R)]
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    (d : G.ObservationData s) (η : G.ProdFun) {g : G.ProdFun}
    (hg : ∀ R (q : G.Production R), HasDerivAt (fun t : ℝ => Real.log (cond cut
      (G.cutEmLikelihood γ d (G.softmaxShare (η + t • G.prodBasis ⟨R, q⟩)))
      (G.emLikelihood γ d (G.softmaxShare (η + t • G.prodBasis ⟨R, q⟩))))) (g R q) 0)
    (hg0 : g ≠ 0) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      Real.log (cond cut (G.cutEmLikelihood γ d (G.softmaxShare η))
        (G.emLikelihood γ d (G.softmaxShare η))) <
      Real.log (cond cut (G.cutEmLikelihood γ d (G.softmaxShare (η + t • g)))
        (G.emLikelihood γ d (G.softmaxShare (η + t • g)))) := by
  exact Skeleton.exists_lt_log_emLikelihood_gradientStep hadm cut d η hg hg0

/-- **E-VI-42 (c), a short enough step along any ascent direction, on counts** (VI.42(c); cut arm by
clause (C)). With `g` the gradient of `LL_cnt` at `η` and `e` a direction with `Σ e·g > 0`, there is
`t₀ > 0` with `LL_cnt(η) < LL_cnt(η + t·e)` for every `0 < t < t₀`.

Reading: as in `exists_lt_countLogLik_gradientStep`, the case `e = g`. -/
theorem exists_lt_countLogLik_add_smul {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    {s : V} {γ : G.ProdFun} [DecidableEq (Σ R : V, G.Production R)]
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    (cnt η e : G.ProdFun) {g : G.ProdFun}
    (hg : ∀ R (q : G.Production R), HasDerivAt (fun t : ℝ => ∑ T, ∑ p : G.Production T,
      cnt T p * Real.log (G.drawnChart cut γ (G.softmaxShare (η + t • G.prodBasis ⟨R, q⟩)) T p))
      (g R q) 0)
    (he : 0 < ∑ R, ∑ q : G.Production R, e R q * g R q) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      ∑ T, ∑ p : G.Production T, cnt T p * Real.log (G.drawnChart cut γ (G.softmaxShare η) T p) <
        ∑ T, ∑ p : G.Production T,
          cnt T p * Real.log (G.drawnChart cut γ (G.softmaxShare (η + t • e)) T p) := by
  exact Skeleton.exists_lt_countLogLik_add_smul hadm cut cnt η e hg he

/-- **E-VI-42 (c), a short enough step along any ascent direction, on observation data** (VI.42(c);
cut arm by clause (C)). The statement of `exists_lt_countLogLik_add_smul` for the logarithm of the
observed likelihood.

Reading: as in `exists_lt_log_emLikelihood_gradientStep`, the case `e = g`. -/
theorem exists_lt_log_emLikelihood_add_smul {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    {s : V} {γ : G.ProdFun} [DecidableEq (Σ R : V, G.Production R)]
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    (d : G.ObservationData s) (η e : G.ProdFun) {g : G.ProdFun}
    (hg : ∀ R (q : G.Production R), HasDerivAt (fun t : ℝ => Real.log (cond cut
      (G.cutEmLikelihood γ d (G.softmaxShare (η + t • G.prodBasis ⟨R, q⟩)))
      (G.emLikelihood γ d (G.softmaxShare (η + t • G.prodBasis ⟨R, q⟩))))) (g R q) 0)
    (he : 0 < ∑ R, ∑ q : G.Production R, e R q * g R q) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      Real.log (cond cut (G.cutEmLikelihood γ d (G.softmaxShare η))
        (G.emLikelihood γ d (G.softmaxShare η))) <
      Real.log (cond cut (G.cutEmLikelihood γ d (G.softmaxShare (η + t • e)))
        (G.emLikelihood γ d (G.softmaxShare (η + t • e)))) := by
  exact Skeleton.exists_lt_log_emLikelihood_add_smul hadm cut d η e hg he

/-! ### VI.43 — fitting at a size target -/

section SizeTarget

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The law on the derivations from `s` of rows `Q`, built pointwise: mass `Q(τ)`
(`Derivation.prob`) at every derivation. -/
noncomputable def pointwiseRowsLaw (G : Skeleton V) (Q : G.ProdFun) (s : V) : Measure (G.Derivation
    s) :=
  Measure.sum fun τ : G.Derivation s => ENNReal.ofReal (τ.prob Q) • Measure.dirac τ

/-- The weighted empirical law `μ̂` of a corpus: mass `ω_i / Σ_j ω_j` at its `i`-th derivation; the
zero measure at the empty corpus. -/
noncomputable def corpusLaw {G : Skeleton V} {s : V} (c : G.Corpus s) :
    Measure (G.Derivation s) :=
  ∑ i, ENNReal.ofReal (c.weight i / ∑ j, c.weight j) • Measure.dirac (c.tree i)

/-- The pricing output `P̂` of the plug-in estimate on the priced skeleton (its re-priced output:
the corpus frequencies on the visited rules, `isCountSystemSolution_plugInChargeAt`). -/
noncomputable def plugInOutputAt {G : Skeleton V} {s : V} (cut : Bool) (c : G.Corpus s)
    (γ m0 : G.ProdFun) : G.ProdFun :=
  (G.cutIf cut).repricedOutput γ (plugInAt (G := G) cut c γ m0)

end SizeTarget

/-- **E-VI-43 (a), the program's answer: the size tilt of the fit** (VI.43(a), first sentence; cut
arm of the fit by clause (C)). Let `P̂` be the pricing output of the plug-in estimate of a corpus
(its output is the corpus frequencies, a law on the observed support) and `L` a target in the range
of I.38(c) at `ω = P̂`. There is exactly one `x` with `n̄_{P̂}(x) = L`, and among all laws on
`Der(s)` of expected size `L`, exactly one is closest to `P̂` in `KL_s(· ‖ P̂)`: the size tilt of
`P̂` at that `x`.

Reading: `P̂` is `repricedOutput` of `plugInAt` on the priced skeleton (rows), with law
`repricedMeasureAt`; "in the range of I.38(c)" is strictly between two values
`n̄_{P̂}(x₀) < L < n̄_{P̂}(x₁)` below the radius of convergence (`sizeTiltExpectedSize`,
`sizeWall`); the size tilt is `sizeTiltRows P̂ x`, its law `pointwiseRowsLaw` (pointwise); a law on
`Der(s)` is a probability measure, its expected size `∫ |τ|` (`nodeCount`); `KL_s` is
`discreteRelEntropy`; "exactly one is closest" is: the tilt's divergence is finite and at most every
other's, with equality only at it. The share vector of the tilt is
`sizeTiltRows_plugInOutputAt_closest_pricing`.

Widened: at every corpus, the empty one included (there the plug-in estimate is
the base shares `m⁰` and `P̂` is their pricing output). -/
theorem sizeTiltRows_plugInOutputAt_closest {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (c : G.Corpus s) (L : ℝ)
    (hL : ∃ x₀ x₁ : ℝ, 0 < x₀ ∧ x₀ < x₁ ∧
      ENNReal.ofReal x₁ < G.sizeWall (plugInOutputAt cut c γ m0) s ∧
      G.sizeTiltExpectedSize (plugInOutputAt cut c γ m0) x₀ s <
        ENNReal.ofReal L ∧
      ENNReal.ofReal L <
        G.sizeTiltExpectedSize (plugInOutputAt cut c γ m0) x₁ s) :
    ∃ x : ℝ,
      (0 < x ∧
        ENNReal.ofReal x < G.sizeWall (plugInOutputAt cut c γ m0) s ∧
        G.sizeTiltExpectedSize (plugInOutputAt cut c γ m0) x s =
          ENNReal.ofReal L) ∧
      (∀ x' : ℝ, 0 < x' →
        ENNReal.ofReal x' < G.sizeWall (plugInOutputAt cut c γ m0) s →
        G.sizeTiltExpectedSize (plugInOutputAt cut c γ m0) x' s =
          ENNReal.ofReal L → x' = x) ∧
      IsProbabilityMeasure (pointwiseRowsLaw G (G.sizeTiltRows
        (plugInOutputAt cut c γ m0) x) s) ∧
      ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂(pointwiseRowsLaw G (G.sizeTiltRows
        (plugInOutputAt cut c γ m0) x) s) = ENNReal.ofReal L ∧
      InformationTheory.discreteRelEntropy (pointwiseRowsLaw G (G.sizeTiltRows
          (plugInOutputAt cut c γ m0) x) s)
        (repricedMeasureAt cut G γ (plugInAt (G := G) cut c γ m0) s) ≠ ⊤ ∧
      ∀ μ : Measure (G.Derivation s), IsProbabilityMeasure μ →
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂μ = ENNReal.ofReal L →
        InformationTheory.discreteRelEntropy (pointwiseRowsLaw G (G.sizeTiltRows
            (plugInOutputAt cut c γ m0) x) s)
          (repricedMeasureAt cut G γ (plugInAt (G := G) cut c γ m0) s) ≤
          InformationTheory.discreteRelEntropy μ
            (repricedMeasureAt cut G γ (plugInAt (G := G) cut c γ m0) s) ∧
        (InformationTheory.discreteRelEntropy μ
              (repricedMeasureAt cut G γ (plugInAt (G := G) cut c γ m0) s) =
            InformationTheory.discreteRelEntropy (pointwiseRowsLaw G (G.sizeTiltRows
                (plugInOutputAt cut c γ m0) x) s)
              (repricedMeasureAt cut G γ (plugInAt (G := G) cut c γ m0) s) →
          μ = pointwiseRowsLaw G (G.sizeTiltRows
            (plugInOutputAt cut c γ m0) x) s) := by
  exact Skeleton.repricedOutput_sizeTilt_closest cut γ (plugInAt cut c γ m0)
    (Skeleton.Corpus.repricedOutput_plugIn_safe G s γ hadm cut hm0 c).1
    (Skeleton.Corpus.repricedOutput_plugIn_safe G s γ hadm cut hm0 c).2.2 s L hL

/-- **E-VI-43 (a), every production observed: VI.31's closest pricing** (VI.43(a), second sentence,
first case; either arm by clause (C)). Under the hypotheses of
`sizeTiltRows_plugInOutputAt_closest`, when every production is observed (`P̂` strictly positive),
the size tilt of `P̂` at the `x` with `n̄_{P̂}(x) = L` is VI.31(b)'s closest pricing to the base
`P̂` under the one count condition "expected size `= L`" (two inequalities), and the net multiplier
of the two inequalities in VI.31(e)'s exponential form is `−ln x`.

Reading: the base is the law of the plug-in share vector (`shareLaw` at `plugInAt`, a share vector
here, whose drawn rows are `P̂`); the condition is `a₀ = 𝟙` with bound `L` and `a₁ = −𝟙` with bound
`−L`; the closest pricing is read as: the share vector `χ_γ⁻¹(tilt)` meets the conditions and its
law is at least as close to the base as that of every share vector meeting them (uniqueness is
`countConditions_closest_theory`'s); VI.31(e)'s form is `ln(P⋆(p|R)/P̂(p|R)) = −Σ_i ζ_i a_i(p) + Σ_S
c_p(S) π(S) − π(R)` with `ζ ≥ 0`, and the net multiplier is `ζ₀ − ζ₁`. The case with an unobserved
production — the closest pricing on the observed support, VI.31 read there (VI.31(j)) — is
`sizeTiltRows_plugInOutputAt_closest_on_support`; the unique closest law itself is
`sizeTiltRows_plugInOutputAt_closest`'s, whose closest-law clause is stated among all laws.

Widened: at every corpus, the empty one included (there the plug-in estimate is
the base shares `m⁰` and `P̂` is their pricing output). -/
theorem sizeTiltRows_plugInOutputAt_closest_pricing {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (c : G.Corpus s) (L x : ℝ)
    (hobs : ∀ R (p : G.Production R),
      0 < plugInOutputAt cut c γ m0 R p)
    (hx : 0 < x ∧
      ENNReal.ofReal x < G.sizeWall (plugInOutputAt cut c γ m0) s ∧
      G.sizeTiltExpectedSize (plugInOutputAt cut c γ m0) x s =
        ENNReal.ofReal L) :
    G.IsShareVector (plugInAt (G := G) cut c γ m0) ∧
    G.IsShareVector ((G.cutIf cut).chartInv γ
      (G.sizeTiltRows (plugInOutputAt cut c γ m0) x)) ∧
    G.drawnChart cut γ ((G.cutIf cut).chartInv γ
        (G.sizeTiltRows (plugInOutputAt cut c γ m0) x)) =
      G.sizeTiltRows (plugInOutputAt cut c γ m0) x ∧
    G.MeetsCountConditions (fun i : Fin 2 => fun _ _ => if i = 0 then (1 : ℝ) else -1) ![L, -L]
      (G.drawnUses cut γ ((G.cutIf cut).chartInv γ
        (G.sizeTiltRows (plugInOutputAt cut c γ m0) x)) s) ∧
    (∀ m : G.ProdFun, G.IsShareVector m →
      G.MeetsCountConditions (fun i : Fin 2 => fun _ _ => if i = 0 then (1 : ℝ) else -1) ![L, -L]
        (G.drawnUses cut γ m s) →
      InformationTheory.discreteRelEntropy (G.shareLaw cut γ ((G.cutIf cut).chartInv γ
          (G.sizeTiltRows (plugInOutputAt cut c γ m0) x)) s)
        (G.shareLaw cut γ (plugInAt (G := G) cut c γ m0) s) ≤
      InformationTheory.discreteRelEntropy (G.shareLaw cut γ m s)
        (G.shareLaw cut γ (plugInAt (G := G) cut c γ m0) s)) ∧
    ∃ (ζ : Fin 2 → ℝ) (π : V → ℝ), (∀ i, 0 ≤ ζ i) ∧
      (∀ R (p : G.Production R),
        Real.log (G.sizeTiltRows (plugInOutputAt cut c γ m0) x R p /
            plugInOutputAt cut c γ m0 R p) =
          -∑ i, ζ i * (if i = 0 then (1 : ℝ) else -1) + ∑ S, (G.mult R p S : ℝ) * π S - π R) ∧
      ζ 0 - ζ 1 = -Real.log x := by
  exact ⟨(Skeleton.Corpus.plugIn_isShareVector_of_pos G s γ hadm cut hm0 c hobs).1,
    Skeleton.sizeTilt_closest_pricing hadm cut
      (Skeleton.Corpus.plugIn_isShareVector_of_pos G s γ hadm cut hm0 c hobs).2
      (Skeleton.Corpus.repricedOutput_plugIn_safe G s γ hadm cut hm0 c).1 hobs
      (Skeleton.Corpus.repricedOutput_plugIn_safe G s γ hadm cut hm0 c).2.2 L x hx⟩

/-- **E-VI-43 (a), the observed-support case: VI.31 read on the observed support** (VI.43(a), second
sentence, "otherwise"; either arm by clause (C)). Under the hypotheses of
`sizeTiltRows_plugInOutputAt_closest`, with `P̂` possibly vanishing at unobserved productions, the
size tilt of `P̂` at the `x` with `n̄_{P̂}(x) = L` is the pricing of a closed share vector on the
observed-support mask: there is a gated closed share vector `m^cl` with the support of `P̂`, equal
to the tilt's read-off at every rule the observed support reaches from `s`, priced by its mask,
whose law is the tilt's; it is VI.31's closest pricing to the base `P̂` under the one count
condition "expected size `= L`", among the gated closed share vectors of every support; and its rows
are VI.31(e)'s exponential form on the reached support with net multiplier `−ln x`.

Reading: `P̂` is `plugInOutputAt` (law `repricedMeasureAt` of the plug-in); the tilt is read on the
rules the observed support reaches from `s` (I.38's `G_ω`; reach along the support's productions,
`CountFlow.UsedReaches`, as in `countConditions_closest_of_peelMask`), where `m^cl` is the read-off
`chartInv γ` of the tilt on the priced skeleton; at the other rules, where the plug-in keeps the
base shares, its shares are positive and otherwise free (VI.31(j)), since the tilt's size transform
at such a rule may be infinite below the radius at `s`; "the observed-support mask" is
`supportMask P̂`; "priced by its mask" is `PricesByMask`; the law of a closed share vector is
`repricedMeasureAt`; the count condition is `a₀ = 𝟙` with bound `L` and `a₁ = −𝟙` with bound `−L`,
met by a law's expected uses (`UsesMeetCountConditions`); "VI.31 read on the support" is: among the
gated closed share vectors, of that support or another, whose law meets the condition, the law of
`m^cl` is at least as close to `P̂`'s law; the exponential form is required at the reached
productions of the support only.

Widened: at every corpus, the empty one included (there the plug-in estimate is
the base shares `m⁰` and `P̂` is their pricing output). -/
theorem sizeTiltRows_plugInOutputAt_closest_on_support {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (hm0 : G.IsShareVector m0) (c : G.Corpus s) (L x : ℝ)
    (hx : 0 < x ∧ ENNReal.ofReal x < G.sizeWall (plugInOutputAt cut c γ m0) s ∧
      G.sizeTiltExpectedSize (plugInOutputAt cut c γ m0) x s = ENNReal.ofReal L) :
    ∃ mcl : G.ProdFun,
      (∀ R, CountFlow.UsedReaches G
          (fun T q => q ∈ G.supportMask (plugInOutputAt cut c γ m0) T) s R →
        ∀ p : G.Production R, mcl R p =
          (G.cutIf cut).chartInv γ (G.sizeTiltRows (plugInOutputAt cut c γ m0) x) R p) ∧
      (G.cutIf cut).IsGatedClosedShare mcl ∧
      G.supportMask mcl = G.supportMask (plugInOutputAt cut c γ m0) ∧
      PricesByMask G cut γ mcl ∧
      repricedMeasureAt cut G γ mcl s =
        pointwiseRowsLaw G (G.sizeTiltRows (plugInOutputAt cut c γ m0) x) s ∧
      G.UsesMeetCountConditions (fun i : Fin 2 => fun _ _ => if i = 0 then (1 : ℝ) else -1)
        ![L, -L] (repricedMeasureAt cut G γ mcl s) ∧
      (∀ m : G.ProdFun, (G.cutIf cut).IsGatedClosedShare m →
        G.UsesMeetCountConditions (fun i : Fin 2 => fun _ _ => if i = 0 then (1 : ℝ) else -1)
          ![L, -L] (repricedMeasureAt cut G γ m s) →
        InformationTheory.discreteRelEntropy (repricedMeasureAt cut G γ mcl s)
          (repricedMeasureAt cut G γ (plugInAt (G := G) cut c γ m0) s) ≤
        InformationTheory.discreteRelEntropy (repricedMeasureAt cut G γ m s)
          (repricedMeasureAt cut G γ (plugInAt (G := G) cut c γ m0) s)) ∧
      ∃ (ζ : Fin 2 → ℝ) (π : V → ℝ), (∀ i, 0 ≤ ζ i) ∧
        (∀ R, CountFlow.UsedReaches G
            (fun T q => q ∈ G.supportMask (plugInOutputAt cut c γ m0) T) s R →
          ∀ p : G.Production R, 0 < plugInOutputAt cut c γ m0 R p →
          Real.log (G.sizeTiltRows (plugInOutputAt cut c γ m0) x R p /
              plugInOutputAt cut c γ m0 R p) =
            -∑ i, ζ i * (if i = 0 then (1 : ℝ) else -1) + ∑ S, (G.mult R p S : ℝ) * π S - π R) ∧
        ζ 0 - ζ 1 = -Real.log x := by
  exact (Skeleton.repricedOutput_sizeTilt_support hadm cut (plugInAt (G := G) cut c γ m0)
    (Skeleton.Corpus.repricedOutput_plugIn_safe G s γ hadm cut hm0 c).1
    (Skeleton.Corpus.repricedOutput_plugIn_safe G s γ hadm cut hm0 c).2.2 L x hx).imp
    fun _ h => match h with
      | ⟨h1, hg, h2, h3, h4, h5, h6, h7⟩ =>
        ⟨h1, hg, h2, ⟨_, h3⟩, h4, h5, h6, h7⟩

/-- **E-VI-43 (b), the other projection** (VI.43(b), first sentence; either arm by clause (C)). The
corpus likelihood orders share vectors exactly as `KL_s(μ̂ ‖ ·)` does, `μ̂` the corpus's empirical
law: so the maximiser of the corpus likelihood over the share vectors whose law has expected size
`L` — the size-constrained M-step — minimises `KL_s(μ̂ ‖ ·)` there, not `KL_s(· ‖ P̂)`; it is a
different law in general (`witness_sizeTargetFitGrammar_size_target_fit`). The existence, uniqueness
and computation of that maximiser on every grammar are not stated.

Reading: the corpus likelihood is `Π_i P_m(τ_i)^{ω_i}` (`Derivation.prob` of the drawn rows, as in
`plugIn_maximizes_likelihood`); `μ̂` is `corpusLaw` (the weighted empirical law); the law at `m` is
`shareLaw`.

Widened: the ordering is stated over all share vectors, not only those of
expected size `L` (the size constraint restricts the domain only), and at every corpus (at the empty
one both sides are equalities). -/
theorem prod_prob_rpow_le_iff_discreteRelEntropy_le {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (c : G.Corpus s) :
    ∀ m m' : G.ProdFun, G.IsShareVector m → G.IsShareVector m' →
      ((∏ i, (c.tree i).prob (G.drawnChart cut γ m) ^ c.weight i ≤
          ∏ i, (c.tree i).prob (G.drawnChart cut γ m') ^ c.weight i) ↔
        InformationTheory.discreteRelEntropy (corpusLaw c) (G.shareLaw cut γ m' s) ≤
          InformationTheory.discreteRelEntropy (corpusLaw c) (G.shareLaw cut γ m s)) := by
  exact Skeleton.Corpus.prod_prob_rpow_le_iff_discreteRelEntropy_le G s γ hadm cut c

/-- **Witness skeleton** `S → ⟨S⟩ | ⟨A⟩`, `A → ⟨A⟩ | a` on `Fin 2` (`S = 0`, `A = 1`; production
`true` the stay, `false` the exit). The statement about it is
`witness_sizeTargetFitGrammar_size_target_fit`. -/
def sizeTargetFitGrammar : Skeleton (Fin 2) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S :=
    if R = 0 then cond (show Bool from p) (if S = 0 then 1 else 0) (if S = 1 then 1 else 0)
    else cond (show Bool from p) (if S = 1 then 1 else 0) 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The counts of the witness corpus of `n` derivations: `n` stays and `n` exits at `S`, `n/3`
stays and `n` exits at `A`. -/
noncomputable def sizeTargetFitCounts (n : ℝ) : sizeTargetFitGrammar.ProdFun :=
  fun R p => if R = 0 then n else cond (show Bool from p) (n / 3) n

/-- The rows with stays `p` at `S` and `r` at `A` on `sizeTargetFitGrammar`. -/
noncomputable def sizeTargetFitRows (p r : ℝ) : sizeTargetFitGrammar.ProdFun :=
  fun R q => if R = 0 then cond (show Bool from q) p (1 - p) else cond (show Bool from q) r (1 - r)

/-- **E-VI-43 (b), witness: the size tilt is not the size-constrained maximum likelihood**
(VI.43(b), witness; a witness grammar). On `S → ⟨S⟩ | ⟨A⟩`, `A → ⟨A⟩ | a`, a corpus of `n`
derivations with `n` stays at `S` and `n/3` at `A` exists (`n = 3`); the plug-in's output has stay
frequencies `1/2`, `1/4` at every positive charge on either arm, and the fit's expected size is
`10/3`; the size tilt of the fit at `x` has stays `(x/2, x/4)`, of expected size `10/3` only at
`x = 1`; and at `(p, r) = (x/2, x/4)` the Lagrange condition of the corpus log-likelihood on the
laws of expected size `L` (`2 − x = 4/3 − x/3`) holds only at `x = 1`. So at every `L ≠ 10/3` the
size tilt of the fit is not a stationary point of the size-constrained likelihood.

Reading: the skeleton is `sizeTargetFitGrammar`, the counts `sizeTargetFitCounts n`, the rows of
stays `(p, r)` `sizeTargetFitRows p r`; corpora are `sizeTargetFitGrammar.Corpus 0` with that count
vector; the fit's output is `repricedOutput` of `plugInAt`; the expected size of rows is `Σ_R
v_S(R)` (`treeLawVisitation`); the corpus log-likelihood at rows `(p, r)` is `Σ cnt·ln` of the rows;
the Lagrange condition is: the two partial derivatives of the log-likelihood are proportional to
those of the expected size (one multiplier); `0 < x < 2` is the tilt's range (radius of convergence
`2`). -/
theorem witness_sizeTargetFitGrammar_size_target_fit :
    (∃ c : sizeTargetFitGrammar.Corpus 0, c.count = sizeTargetFitCounts 3) ∧
    (∀ n : ℝ, 0 < n → ∀ c : sizeTargetFitGrammar.Corpus 0, c.count = sizeTargetFitCounts n →
      ∀ (cut : Bool) (γ m0 : sizeTargetFitGrammar.ProdFun), sizeTargetFitGrammar.IsPositiveCharge γ
          →
        sizeTargetFitGrammar.IsShareVector m0 →
        (sizeTargetFitGrammar.cutIf cut).repricedOutput γ (plugInAt (G := sizeTargetFitGrammar) cut
            c γ m0) =
          sizeTargetFitRows (1 / 2) (1 / 4)) ∧
    ∑ R, sizeTargetFitGrammar.treeLawVisitation (sizeTargetFitRows (1 / 2) (1 / 4)) 0 R = 10 / 3 ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 2,
      sizeTargetFitGrammar.sizeTiltRows (sizeTargetFitRows (1 / 2) (1 / 4)) x =
        sizeTargetFitRows (x / 2) (x / 4) ∧
      (∑ R, sizeTargetFitGrammar.treeLawVisitation (sizeTargetFitRows (x / 2) (x / 4)) 0 R = 10 / 3
          ↔
        x = 1)) ∧
    ∀ n : ℝ, 0 < n → ∀ x ∈ Set.Ioo (0 : ℝ) 2,
      (∃ lam : ℝ,
        deriv (fun p => ∑ R, ∑ q : sizeTargetFitGrammar.Production R, sizeTargetFitCounts n R q *
            Real.log (sizeTargetFitRows p (x / 4) R q)) (x / 2) =
          lam * deriv (fun p => ∑ R, sizeTargetFitGrammar.treeLawVisitation
            (sizeTargetFitRows p (x / 4)) 0 R) (x / 2) ∧
        deriv (fun r => ∑ R, ∑ q : sizeTargetFitGrammar.Production R, sizeTargetFitCounts n R q *
            Real.log (sizeTargetFitRows (x / 2) r R q)) (x / 4) =
          lam * deriv (fun r => ∑ R, sizeTargetFitGrammar.treeLawVisitation
            (sizeTargetFitRows (x / 2) r) 0 R) (x / 4)) ↔ x = 1 := by
  exact SizeTargetFitWitness.size_target_fit_witness

/-! ### VI.44 — the Jacobian determinants of the chart, of the expected uses, and of their
composite -/

/-- **E-VI-44 (a), the chart** (VI.44(a)). At every admissible grammar, charge `γ` and share vector
`m`, in witness-pivot coordinates, with `Γ̄`, `Γ̄(·)`, `P`, `M` the pricing at `(γ, m)` and `J` its
solver Jacobian:
`|det Dχ_γ| = Π_R Π_{p∈out(R)} (Γ̄(R)/Γ̄(p)) · det(I − M) / det(I − J)`, where
`Γ̄(R)/Γ̄(p) = n_R P(p|R)/m_p`.

Reading: the coordinates are VI.D19's (`Pricing/WitnessPivotCoordinates`; the pivot of each rule is
`Skeleton.witnessProduction`, fixed by the library); `det Dχ_γ` is `witnessChartJacDet`; `Γ̄` is
`chargedLfp`, `Γ̄(p)` `prodChargeFun`, `P` `chart`, `M` `meanMatrix P`, `J`
`solverJacobian`. The chart `χ_γ` of VI.D19 is the chart of `G` (the full arm). -/
theorem abs_witnessChartJacDet_eq_prod_div_det {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (m : G.ProdFun) (hm : G.IsShareVector m) :
    |G.witnessChartJacDet hadm.productive γ m| =
      (∏ R, ∏ p : G.Production R, G.chargedLfp γ m R /
          G.prodChargeFun γ (G.chargedLfp γ m) R p) *
        (1 - G.meanMatrix (G.chart γ m)).det / (1 - G.solverJacobian γ m).det ∧
    ∀ R (p : G.Production R),
      G.chargedLfp γ m R / G.prodChargeFun γ (G.chargedLfp γ m) R p =
        G.n R * G.chart γ m R p / m R p := by
  exact ⟨Skeleton.abs_witnessChartJacDet hadm.productive hadm.charge_pos hm,
    Skeleton.chargedLfp_div_prodChargeFun_eq hadm.productive
      hadm.charge_pos hm⟩

/-- **E-VI-44 (b), the expected uses** (VI.44(b)). Under the hypotheses of
`abs_witnessChartJacDet_eq_prod_div_det`, at `Q = P`: `|det Dt| = Π_R v_s(R)^{n_R − 1} / det(I −
M)`.

Reading: `det Dt` is `witnessUsesJacDet` from `s` at the rows `chart γ m`; `v_s` is
`treeLawVisitation` of those rows; `n_R − 1` is natural subtraction
(`n_R ≥ 1`: every rule has a production). -/
theorem abs_witnessUsesJacDet {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (m : G.ProdFun) (hm : G.IsShareVector m) :
    |G.witnessUsesJacDet hadm.productive s (G.chart γ m)| =
      (∏ R, G.treeLawVisitation (G.chart γ m) s R ^ (G.n R - 1)) /
        (1 - G.meanMatrix (G.chart γ m)).det := by
  exact Skeleton.abs_witnessUsesJacDet hadm.productive
    (ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm).1
    (ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm).2.2
    (Skeleton.treeLawVisitation_chart_pos hadm hm)

/-- **E-VI-44 (c), the composite** (VI.44(c)). Under the hypotheses of
`abs_witnessChartJacDet_eq_prod_div_det`: `|det D(t∘χ_γ)| = Π_R Π_{p∈out(R)} (Γ̄(R)/Γ̄(p)) · Π_R
v_s(R)^{n_R − 1} / det(I − J)`.

Reading: `det D(t∘χ_γ)` is `witnessSharesUsesJacDet`; the rest as in
`abs_witnessChartJacDet_eq_prod_div_det`, `abs_witnessUsesJacDet`. -/
theorem abs_witnessSharesUsesJacDet {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (m : G.ProdFun) (hm : G.IsShareVector m) :
    |G.witnessSharesUsesJacDet hadm.productive γ s m| =
      (∏ R, ∏ p : G.Production R, G.chargedLfp γ m R /
          G.prodChargeFun γ (G.chargedLfp γ m) R p) *
        (∏ R, G.treeLawVisitation (G.chart γ m) s R ^ (G.n R - 1)) /
        (1 - G.solverJacobian γ m).det := by
  exact Skeleton.abs_witnessSharesUsesJacDet hadm hm

/-- **E-VI-44 (d), every factor is positive** (VI.44(d)). Under the hypotheses of
`abs_witnessChartJacDet_eq_prod_div_det`, every factor of (a)–(c) is positive: `Γ̄(R)/Γ̄(p) > 0`,
`v_s(R) > 0`, `det(I − M) > 0` (`ρ(M) < 1`, I.13(c)) and `det(I − J) > 0` (`ρ(J) < 1`, I.21(c)).

Reading: as in `abs_witnessChartJacDet_eq_prod_div_det`, `abs_witnessUsesJacDet`; `v_s(R) > 0` at
every rule (every rule is reachable from `s`). -/
theorem chargedLfp_div_prodChargeFun_pos_and_det_pos {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (m : G.ProdFun) (hm : G.IsShareVector m) :
    (∀ R (p : G.Production R),
      0 < G.chargedLfp γ m R / G.prodChargeFun γ (G.chargedLfp γ m) R p) ∧
    (∀ R, 0 < G.treeLawVisitation (G.chart γ m) s R) ∧
    0 < (1 - G.meanMatrix (G.chart γ m)).det ∧ 0 < (1 - G.solverJacobian γ m).det := by
  exact ⟨Skeleton.chargedLfp_div_prodChargeFun_pos hadm.productive
      hadm.charge_pos hm, Skeleton.treeLawVisitation_chart_pos hadm hm,
    Skeleton.det_one_sub_meanMatrix_chart_pos hadm.productive hadm.charge_pos hm,
    Skeleton.det_one_sub_solverJacobian_pos hadm.productive hadm.charge_pos hm⟩

/-- **E-VI-44 (e), the coordinates: flow conservation returns the pivots** (VI.44(e), first
sentence). At every admissible grammar, a vector conserving flow with root mass `𝟙_s` is determined
by its witness-pivot coordinates (flow conservation returns the pivot values from the others), and
the pivots' reference matrix `C_piv(R, S) = c_{p^wit_R}(S)` is nilpotent (the pivots reference only
rules of smaller productive depth).

Reading: the coordinates of a vector on productions are `witnessCoords` (its entries off the
pivots); the pivot of `R` is `witnessProduction`.
The second sentence of VI.44(e) — `|det Dχ_γ|` is the same at every choice of pivots — is
`abs_pivotChartJacDet_eq_abs_pivotChartJacDet`. -/
theorem conservesFlow_eq_of_witnessCoords_eq {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) :
    (∀ N N' : G.ProdFun, G.ConservesFlow N (Pi.single s 1) → G.ConservesFlow N' (Pi.single s 1) →
      G.witnessCoords hadm.productive N = G.witnessCoords hadm.productive N' → N = N') ∧
    IsNilpotent (Matrix.of fun R S =>
      (G.mult R (G.witnessProduction hadm.productive R) S : ℝ)) := by
  exact ⟨fun _ _ hN hN' hc => Skeleton.eq_of_conservesFlow_of_witnessCoords_eq
      hadm.productive hN hN' hc, Skeleton.isNilpotent_witnessReferenceMatrix
      hadm.productive⟩

/-- **E-VI-44 (e), the chart's determinant does not depend on the pivots** (VI.44(e), second
sentence). At every admissible grammar, charge `γ` and share vector `m`, `|det Dχ_γ|` in pivot
coordinates is the same at every choice of pivots (one production per rule).

Reading: a choice of pivots is `Skeleton.PivotChoice` (VI.D19 at any pivot choice); `det Dχ_γ` in
the coordinates of a choice `piv` is `pivotChartJacDet G piv γ m` (at `witnessPivotChoice` it is
`witnessChartJacDet`). Only the chart's determinant is stated: the expected-uses and composite
determinants are stated at the witness pivots only (`abs_witnessUsesJacDet`,
`abs_witnessSharesUsesJacDet`). -/
theorem abs_pivotChartJacDet_eq_abs_pivotChartJacDet {V : Type*} [Fintype V] (G : Skeleton V) (s :
    V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (m : G.ProdFun) (hm : G.IsShareVector m) :
    ∀ piv piv' : G.PivotChoice, |G.pivotChartJacDet piv γ m| = |G.pivotChartJacDet piv' γ m| := by
  exact fun piv piv' => congrArg abs (Skeleton.pivotChartJacDet_eq_pivotChartJacDet piv
    hadm.productive hadm.charge_pos hm piv')

/-! ### VI.45 — convexity by coordinate -/

/-- The share vector `A (0.2, 2.7, 0.1)`, `B (0.1, 1.9)` on `wallTwoTablesGrammar` (VI.45(a)(i)). -/
noncomputable def wallTwoTablesFirstShares : wallTwoTablesGrammar.ProdFun := fun R p =>
  if R = 0 then (if p.val = 0 then 0.2 else if p.val = 1 then 2.7 else 0.1)
  else (if p.val = 0 then 0.1 else 1.9)

/-- The share vector `A (1.8, 0.1, 1.1)`, `B (1.9, 0.1)` on `wallTwoTablesGrammar` (VI.45(a)(i)). -/
noncomputable def wallTwoTablesSecondShares : wallTwoTablesGrammar.ProdFun := fun R p =>
  if R = 0 then (if p.val = 0 then 1.8 else if p.val = 1 then 0.1 else 1.1)
  else (if p.val = 0 then 1.9 else 0.1)

/-- **E-VI-45 (a)(i), witness: the solved charge is not quasi-convex in shares** (VI.45(a)(i); a
witness grammar). On `A → ⟨A⟩⟨B⟩ | ⟨B⟩ | a`, `B → ⟨A⟩ | b` at the unit charge, with share vectors
`A (0.2, 2.7, 0.1), B (0.1, 1.9)` and `A (1.8, 0.1, 1.1), B (1.9, 0.1)`, `Γ̄(A)` at the share
midpoint is above its values at both ends: the solved charge from `A` is neither convex nor
quasi-convex along share segments, and a bound on the expected size (the solved charge at the unit
charge) need not be a convex set of share vectors. The values are `Γ̄(A) ≈ 2.0323` and `≈ 2.0957` at
the ends and `≈ 2.1949` at the midpoint, each within `10⁻⁴`.

Reading: the skeleton is `wallTwoTablesGrammar`, the share vectors `wallTwoTablesFirstShares`,
`wallTwoTablesSecondShares`; `Γ̄(A)` is `chargedLfp` at `unitCharge` read at `A = 0`. -/
theorem witness_wallTwoTablesGrammar_chargedLfp_not_quasiconvex :
    wallTwoTablesGrammar.IsShareVector wallTwoTablesFirstShares ∧
    wallTwoTablesGrammar.IsShareVector wallTwoTablesSecondShares ∧
    wallTwoTablesGrammar.chargedLfp wallTwoTablesGrammar.unitCharge wallTwoTablesFirstShares 0 <
      wallTwoTablesGrammar.chargedLfp wallTwoTablesGrammar.unitCharge (fun R p =>
        (wallTwoTablesFirstShares R p + wallTwoTablesSecondShares R p) / 2) 0 ∧
    wallTwoTablesGrammar.chargedLfp wallTwoTablesGrammar.unitCharge wallTwoTablesSecondShares 0 <
      wallTwoTablesGrammar.chargedLfp wallTwoTablesGrammar.unitCharge (fun R p =>
        (wallTwoTablesFirstShares R p + wallTwoTablesSecondShares R p) / 2) 0 ∧
    |wallTwoTablesGrammar.chargedLfp wallTwoTablesGrammar.unitCharge wallTwoTablesFirstShares 0 -
      2.0323| < 1 / 10000 ∧
    |wallTwoTablesGrammar.chargedLfp wallTwoTablesGrammar.unitCharge wallTwoTablesSecondShares 0 -
      2.0957| < 1 / 10000 ∧
    |wallTwoTablesGrammar.chargedLfp wallTwoTablesGrammar.unitCharge (fun R p =>
        (wallTwoTablesFirstShares R p + wallTwoTablesSecondShares R p) / 2) 0 -
      2.1949| < 1 / 10000 := by
  exact ⟨ShareQuasiconvexityWitness.chargedLfp_not_quasiconvex.1,
    ShareQuasiconvexityWitness.chargedLfp_not_quasiconvex.2.1,
    ShareQuasiconvexityWitness.chargedLfp_not_quasiconvex.2.2.1,
    ShareQuasiconvexityWitness.chargedLfp_not_quasiconvex.2.2.2,
    ShareQuasiconvexityWitness.abs_chargedLfp_sub_lt⟩

/-- **E-VI-45 (a)(ii), witness: the spectral radius is not quasi-convex in shares** (VI.45(a)(ii);
a witness grammar). On VI.15(c)'s grammar at the unit charge, the spectral radius of the priced law
is `√0.72` at both ends of VI.15(c)'s share segment and `(15 − √42)/10` at its midpoint, which is
larger.

Reading: as in `witness_shareMixingGrammar_mixed_outputs_not_chart` (`shareMixingGrammar`,
`shareMixingSharesA`, `shareMixingSharesB`). -/
theorem witness_shareMixingGrammar_radius_not_quasiconvex :
    Matrix.realRadius (shareMixingGrammar.meanMatrix
        (shareMixingGrammar.chart shareMixingGrammar.unitCharge shareMixingSharesA)) = Real.sqrt
            0.72 ∧
    Matrix.realRadius (shareMixingGrammar.meanMatrix
        (shareMixingGrammar.chart shareMixingGrammar.unitCharge shareMixingSharesB)) = Real.sqrt
            0.72 ∧
    Matrix.realRadius (shareMixingGrammar.meanMatrix (shareMixingGrammar.chart
        shareMixingGrammar.unitCharge
      (fun R p => (shareMixingSharesA R p + shareMixingSharesB R p) / 2))) =
      (15 - Real.sqrt 42) / 10 ∧
    Real.sqrt 0.72 < (15 - Real.sqrt 42) / 10 := by
  exact ShareQuasiconvexityWitness.radius_not_quasiconvex

/-- **E-VI-45 (a)(iii), witness: three different segments** (VI.45(a)(iii); a witness grammar). On
`s → ⟨s⟩ | e` at the unit charge, between the laws of stay `1/5` and `4/5` (shares `(18/25, 32/25)`
and `(48/25, 2/25)`), the share midpoint has stay `1 − √0.34`, the geometric mixture of order `1/2`
stay `2/5`, and the midpoint of the expected uses stay `17/25`.

Reading: the skeleton is `ChainTruncationWitness.skeleton` (production `0` the stay); the law of
stay `q` is `chainTruncationRows q`; shares are `chartInv`, the share midpoint is priced by
`chart`, both at `unitCharge`; the geometric mixture is `geometricMixtureRows` at order `1/2`
(II.39); the expected uses of rows `Q` are `Gr_Q(s, R) Q(p|R)` (`treeLawVisitation`), and "the
midpoint of the expected uses has stay `17/25`" is: the law of stay `17/25` has the averaged
expected uses. -/
theorem witness_chainTruncationGrammar_three_segments :
    ChainTruncationWitness.skeleton.chartInv ChainTruncationWitness.skeleton.unitCharge
        (chainTruncationRows (1 / 5)) = (fun _ p => if p.val = 0 then 18 / 25 else 32 / 25) ∧
    ChainTruncationWitness.skeleton.chartInv ChainTruncationWitness.skeleton.unitCharge
        (chainTruncationRows (4 / 5)) = (fun _ p => if p.val = 0 then 48 / 25 else 2 / 25) ∧
    ChainTruncationWitness.skeleton.chart ChainTruncationWitness.skeleton.unitCharge
        (fun _ p => if p.val = 0 then 33 / 25 else 17 / 25) =
      chainTruncationRows (1 - Real.sqrt 0.34) ∧
    ChainTruncationWitness.skeleton.geometricMixtureRows (chainTruncationRows (1 / 5))
        (chainTruncationRows (4 / 5)) (1 / 2) = chainTruncationRows (2 / 5) ∧
    ∀ R (p : ChainTruncationWitness.skeleton.Production R),
      ChainTruncationWitness.skeleton.treeLawVisitation (chainTruncationRows (17 / 25)) 0 R *
          chainTruncationRows (17 / 25) R p =
        (ChainTruncationWitness.skeleton.treeLawVisitation (chainTruncationRows (1 / 5)) 0 R *
            chainTruncationRows (1 / 5) R p +
          ChainTruncationWitness.skeleton.treeLawVisitation (chainTruncationRows (4 / 5)) 0 R *
            chainTruncationRows (4 / 5) R p) / 2 := by
  exact ThreeSegmentsWitness.three_segments

/-- **E-VI-45 (a)(iv), the boundary of (a1): one rule** (VI.45(a)(iv); either arm by clause (C)). On
a one-rule skeleton, at every charge, the solved charge along a share segment stays between its
values at the ends.

Reading: one rule is `[Unique V]`; the segment is `(1 − t)m₀ + t m₁`, `t ∈ [0, 1]`; the solved
charge is `chargedLfp` of the priced skeleton. -/
theorem cutIf_chargedLfp_segment_mem_of_unique {V : Type*} [Fintype V] [DecidableEq V] [Unique V] (G
    : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m₀ m₁ : G.ProdFun)
    (hm₀ : G.IsShareVector m₀) (hm₁ : G.IsShareVector m₁) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      min ((G.cutIf cut).chargedLfp γ m₀ s) ((G.cutIf cut).chargedLfp γ m₁ s) ≤
        (G.cutIf cut).chargedLfp γ (fun R p => (1 - t) * m₀ R p + t * m₁ R p) s ∧
      (G.cutIf cut).chargedLfp γ (fun R p => (1 - t) * m₀ R p + t * m₁ R p) s ≤
        max ((G.cutIf cut).chargedLfp γ m₀ s)
          ((G.cutIf cut).chargedLfp γ m₁ s) := by
  exact Skeleton.cutIf_chargedLfp_segment_mem_of_unique hadm cut hm₀ hm₁

/-- **E-VI-45 (b), convex in expected uses** (VI.45(b); either arm by clause (C)). At every
admissible grammar and charge: the expected charge from `s` is linear in the expected uses,
`Γ̄(s) = Σ_p γ(p) t_s(p)` (II.43); `KL_s(P_m ‖ P_{γ⁰,m⁰}) = 𝒦(t^m_s)` is convex in them (VI.31(a));
and the expected uses of the share vectors are exactly the strictly positive vectors conserving
flow with root mass `𝟙_s` (VI.24(a)), a convex set. So problems on expected size, expected charge
and divergence are convex there, and are read back as shares by VI.24(b).

Reading: `t_s` is `drawnUses` on the arm `cut`; the expected charge of the law is
`expectedCharge` (I.D11; on the full arm it is `Γ̄_{γ,m}(s)`); `𝒦` is `countDivergence` at the
base rows, as in `countDivergence_eq_discreteRelEntropy_and_convexOn`; "strictly positive" is
`IsCountTarget`. -/
theorem countDivergence_convexOn_drawnUses {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut cutb : Bool) (γb mb : G.ProdFun)
    (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) :
    (∀ m : G.ProdFun, G.IsShareVector m →
      G.expectedCharge γ (G.drawnChart cut γ m) s =
        ∑ R, ∑ p : G.Production R, γ R p * G.drawnUses cut γ m s R p) ∧
    (∀ m : G.ProdFun, G.IsShareVector m →
      InformationTheory.discreteRelEntropy (G.shareLaw cut γ m s) (G.shareLaw cutb γb mb s) =
        ENNReal.ofReal (G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut γ m s))) ∧
    ConvexOn ℝ {N : G.ProdFun | ∀ R (p : G.Production R), 0 ≤ N R p}
      (G.countDivergence (G.drawnChart cutb γb mb)) ∧
    {N : G.ProdFun | ∃ m : G.ProdFun, G.IsShareVector m ∧ G.drawnUses cut γ m s = N} =
      {N : G.ProdFun | G.IsCountTarget N ∧ G.ConservesFlow N (Pi.single s 1)} ∧
    Convex ℝ {N : G.ProdFun | G.IsCountTarget N ∧ G.ConservesFlow N (Pi.single s 1)} := by
  exact ⟨fun _ hm => Skeleton.expectedCharge_drawnChart_eq_sum_sum_drawnUses hadm cut hm,
    fun _ hm => Skeleton.discreteRelEntropy_shareLaw_eq_countDivergence hadm cut cutb hm hγb hmb,
    Skeleton.convexOn_countDivergence (Skeleton.drawnChart_safe
      (hadm.of_isPositiveCharge hγb) cutb hmb).2.1,
    Skeleton.setOf_drawnUses_eq_setOf_isCountTarget hadm cut,
    Skeleton.convex_setOf_isCountTarget_conservesFlow G s⟩

/-- **E-VI-45 (c), straight in log-weights** (VI.45(c)). In log-weights `θ = log ω`, the tree total
`Z_s(θ)` has a convex domain `D_s = {θ : Z_s(θ) < ∞}` on which `ln Z_s` is convex, and every tilt is
a line in it: along a line `θ₀ + t v` the parameters inside `D_s` form an interval (II.53(a), (d)).

Reading: `Z_s(θ)` is `NamedLaw.treeTotal` of the weights `e^θ`; `ln` of its real value; the tilt of
a law `P` by a tree-additive statistic `f` is the line `log P + λ f` (its weights are `P·e^{λ f}`,
by definition), so "a line in it" is the convexity of its trace on `D_s`.

Widened: stated on every skeleton and start (no admissibility, no charge). -/
theorem naturalDomain_treeTotal_exp_convex {V : Type*} [Fintype V] (G : Skeleton V) (s : V) :
    Convex ℝ {θ : G.ProdFun | NamedLaw.treeTotal (fun R p => Real.exp (θ R p)) s ≠ ⊤} ∧
    ConvexOn ℝ {θ : G.ProdFun | NamedLaw.treeTotal (fun R p => Real.exp (θ R p)) s ≠ ⊤}
      (fun θ => Real.log (NamedLaw.treeTotal (fun R p => Real.exp (θ R p)) s).toReal) ∧
    ∀ θ₀ v : G.ProdFun, Convex ℝ {t : ℝ |
      NamedLaw.treeTotal (fun R p => Real.exp (θ₀ R p + t * v R p)) s ≠ ⊤} := by
  exact NaturalDomain.treeTotal_exp_convex G s

/-- **E-VI-45 (d), flat in all three** (VI.45(d); either arm by clause (C)). At every admissible
grammar and charge, for every `y ∈ (0, ∞)^V`, the laws with expected charges `y`, zero rows allowed,
form a set that is affine in shares (`Σ_p m_p/γ_y(p) = n_R/y(R)`, VI.29), in rows
(`Σ_p Q(p|R) γ_y(p) = y(R)`, every point safe, I.15(a)) and in expected uses (VI.31(f)); on it the
chart is the diagonal map `m_p = n_R Q(p|R) γ_y(p)/y(R)`.

Reading: `γ_y(p) = γ(p) + Σ_S c_p(S) y(S)` is `prodChargeFun γ y` of the priced skeleton; the
solved charges of a share vector are `chargedLfp`, of a proper law
`expectedCharge` (I.D11), both of the priced skeleton; the expected uses are `drawnUses`; the
diagonal map is read as `P(p|R) = m_p y(R)/(n_R γ_y(p))` for the pricing output `drawnChart`. -/
theorem chargedLfp_eq_iff_affine_shares_rows_uses {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (y : V → ℝ)
    (hy : ∀ R, 0 < y R) :
    (∀ m : G.ProdFun, G.IsShareVector m →
      ((G.cutIf cut).chargedLfp γ m = y ↔
        ∀ R, ∑ p : G.Production R, m R p / (G.cutIf cut).prodChargeFun γ y R p =
          G.n R / y R)) ∧
    (∀ Q : G.ProdFun, G.IsProperLaw Q →
      ((G.cutIf cut).expectedCharge γ Q = y ↔
        ∀ R, ∑ p : G.Production R, Q R p * (G.cutIf cut).prodChargeFun γ y R p = y R)) ∧
    (∀ Q : G.ProdFun, G.IsProperLaw Q →
      (∀ R, ∑ p : G.Production R, Q R p * (G.cutIf cut).prodChargeFun γ y R p = y R) →
      G.IsSubcriticalLaw Q) ∧
    (∀ m : G.ProdFun, G.IsShareVector m →
      ((G.cutIf cut).chargedLfp γ m = y ↔
        ∀ R, ∑ p : G.Production R,
          ((G.cutIf cut).prodChargeFun γ y R p - y R) * G.drawnUses cut γ m s R p = 0)) ∧
    ∀ m : G.ProdFun, (G.cutIf cut).chargedLfp γ m = y →
      ∀ R (p : G.Production R),
        G.drawnChart cut γ m R p =
          m R p * y R / (G.n R * (G.cutIf cut).prodChargeFun γ y R p) := by
  exact ⟨fun _ hm => Skeleton.chargedLfp_eq_iff_sum_div_prodChargeFun_eq
      (G.cutIf_productive cut hadm.productive) hadm.charge_pos
      hm hy,
    fun _ hQ => Skeleton.cutIf_expectedCharge_eq_iff hadm cut hQ hy,
    fun _ hQ => Skeleton.isSubcriticalLaw_of_cutIf_sum_mul_prodChargeFun_eq hadm cut hQ hy,
    fun _ hm => Skeleton.cutIf_chargedLfp_eq_iff_sum_drawnUses_eq_zero hadm cut hm y,
    fun m h => (Skeleton.targetFiber_output G γ cut y m h).2⟩

section StatementsVI45

open Matrix StoppedPath
open scoped NNReal BigOperators

/-! #### VI.45(a) — one parameter for the rows of two rules -/

open TiedRowsWitness in
/-- **E-VI-45(a)(v), a local minimum that is not global** (VI.45(a)(v)). On `A → ⟨B⟩ | a`,
`B → a | b` at the charges `1`, `2`, `1`, `2`, over the segment of share vectors with the row
`(t, 2 − t)` at both rules, `1/2 ≤ t ≤ 3/2`: the solved charge of `A` has a local minimum at
`t = 1/2`, and its value at `t = 3/2` is smaller.

Reading: `skeleton` has `A` as `0` and `B` as `1`, `charge g` is `1`, `g` at `A` and `1`, `2` at
`B`, and the families of share vectors are `tied t` and `crossed t`. -/
theorem witness_tiedRows_isLocalMinOn_not_global :
    IsLocalMinOn (fun m => skeleton.chargedLfp (charge 2) m 0) (tied '' Set.Icc (1 / 2) (3 / 2))
        (tied (1 / 2)) ∧
      skeleton.chargedLfp (charge 2) (tied (3 / 2)) 0 <
        skeleton.chargedLfp (charge 2) (tied (1 / 2)) 0 := by
  exact PricedGrammars.TiedRowsWitness.isLocalMinOn_not_global

open TiedRowsWitness in
/-- **E-VI-45(a)(v), a local maximum that is not global** (VI.45(a)(v)). On `A → ⟨B⟩ | a`,
`B → a | b` at the charges `1`, `3`, `1`, `2`, over the segment of share vectors with the row
`(t, 2 − t)` at `A` and `(2 − t, t)` at `B`, `1/2 ≤ t ≤ 3/2`: the solved charge of `A` has a local
maximum at `t = 3/2`, and its value at `t = 1/2` is larger.

Reading: `skeleton` has `A` as `0` and `B` as `1`, `charge g` is `1`, `g` at `A` and `1`, `2` at
`B`, and the families of share vectors are `tied t` and `crossed t`. -/
theorem witness_tiedRows_isLocalMaxOn_not_global :
    IsLocalMaxOn (fun m => skeleton.chargedLfp (charge 3) m 0)
        (crossed '' Set.Icc (1 / 2) (3 / 2)) (crossed (3 / 2)) ∧
      skeleton.chargedLfp (charge 3) (crossed (3 / 2)) 0 <
        skeleton.chargedLfp (charge 3) (crossed (1 / 2)) 0 := by
  exact PricedGrammars.TiedRowsWitness.isLocalMaxOn_not_global

end StatementsVI45

section LawsOnSharesAndModels

/-! #### VI.15(d) — at any law on share vectors -/

/-- **E-VI-15(d)** (VI.15(d), at any law on share vectors; either arm by clause (C)). For every
probability law carried by share vectors, the mean of the share vectors is a share vector and
prices safely at every charge, on either arm; and the law of a derivation drawn from the
pricing of a share vector drawn by that law is a probability law on `Der(s)`, on either arm: a
derivation so drawn finishes.

Reading: the law is `π : Measure G.ProdFun` with `IsProbabilityMeasure π`, carried by share vectors
(`∀ᵐ m ∂π, IsShareVector m`); the mean is the Bochner integral `∫ m, m ∂π`; "at every charge" is
every admissible charge `γ` (`IsAdmissibleGrammar s γ`) and either arm `cut`; "prices safely" is
`PricesSafely`; the law of the drawn derivation is `π.bind (fun m => shareLaw cut γ m s)`. That law
is defined through the share vectors drawn and is installed nowhere; its expected size need not be
finite (`witness_treeSkeleton_not_hasFiniteMeanSize_bind`). -/
theorem integral_pricesSafely_and_bind_shareLaw {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (π : Measure G.ProdFun) [IsProbabilityMeasure π] (hπ : ∀ᵐ m ∂π, G.IsShareVector m) :
    (G.IsShareVector (∫ m, m ∂π) ∧
      ∀ (cut : Bool) (γ : G.ProdFun), G.IsAdmissibleGrammar s γ →
        PricesSafely G cut γ (∫ m, m ∂π)) ∧
    ∀ (cut : Bool) (γ : G.ProdFun), G.IsAdmissibleGrammar s γ →
      IsProbabilityMeasure (π.bind fun m => G.shareLaw cut γ m s) := by
  exact ⟨Skeleton.integral_pricesSafely G s hπ,
    fun cut _ hadm => Skeleton.isProbabilityMeasure_bind_shareLaw hadm cut hπ⟩

/-! #### VI.40(e) — the plug-in at draws of any law -/

/-- **E-VI-40(e)** (VI.40(e), the plug-in at draws of `μ`; either arm by clause (C)). For
independent draws from `μ` (a grammar's law or not), every base `m⁰` and either arm, the shares
of the plug-in of the first `n` draws (VI.4) converge almost surely, at every production, to
`m⁺_μ`, whose pricing output is (a)'s closest pricing `P⁺_μ`.

Reading: `μ` is a probability law on `Der(s)` of finite expected size (`HasFiniteMeanSize`), as in
E-VI-40 (a); the draws are a data sample of `μ` (`IsDataSample P τ μ`: independent, each of law
`μ`); the plug-in of the first `n` draws is `plugInAt` of the unweighted corpus `sampleCorpus`;
`m⁺_μ` is `mStepAt` (VI.9(a)'s M-step at `q = μ`, `m⁰` on the rules `μ` never visits), whose pricing
output is `P⁺_μ` (`arm_mStep_pythagorean`). The base `m⁰` is any family (no share-vector
hypothesis). At a rule `μ` never visits the limit is `m⁰`'s row: `arm_mStep_of_ruleMass_eq_zero`.
The rules form a type in `Type`, the universe of the library's theorem
`Skeleton.ae_tendsto_plugIn_mStep`. -/
theorem ae_tendsto_plugIn_mStep {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (μ : Measure (G.Derivation s)) [IsProbabilityMeasure μ] (hμ : G.HasFiniteMeanSize μ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : ℕ → Ω → G.Derivation s)
    (hdata : G.IsDataSample P τ μ) :
    ∀ᵐ ω ∂P, ∀ R (p : G.Production R),
      Tendsto (fun n => plugInAt cut (sampleCorpus (fun i => τ i ω) n) γ m0 R p) atTop
        (𝓝 (mStepAt cut G γ m0 μ R p)) := by
  exact Skeleton.ae_tendsto_plugIn_mStep G s γ hadm cut m0 μ hμ P τ hdata

/-- **E-VI-40(e), at a rule never visited** (VI.40(e), "at a rule `μ` never visits the limit is
the base's row, which `m⁺_μ` keeps there"). At a rule of zero expected count under `μ`, the M-step
`m⁺_μ` keeps the base's row, on either arm: the limit of `ae_tendsto_plugIn_mStep` there is `m⁰`'s
row.

Reading: at a law `μ` of finite mean size, a rule `μ` never visits is one with
`ruleMass (expectedCountsUnder μ) R = 0`; an infinite expected count reads `0`, so at a law of
infinite mean size this hypothesis does not say that `R` is never visited; `m⁺_μ` is
`mStepAt`, any base `m⁰` and any charge. -/
theorem arm_mStep_of_ruleMass_eq_zero {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) {s :
    V}
    (γ m0 : G.ProdFun) (cut : Bool) (μ : Measure (G.Derivation s)) {R : V}
    (hR : G.ruleMass (G.expectedCountsUnder μ) R = 0) (p : G.Production R) :
    mStepAt cut G γ m0 μ R p = m0 R p := by
  exact Skeleton.arm_mStep_of_ruleMass_eq_zero G γ m0 cut μ hR p

/-! #### VI.42(d) — a smooth model -/

/-- **E-VI-42(d), smoothness** (VI.42(d), first and second sentences; cut arm by clause (C)). Let
`ι ↦ η(ι)` map a normed real space of parameters into share logits. If it is continuously
differentiable to some order (finite, every finite order, or analytic), so is `ι ↦ P_{γ,σ(η(ι))}`;
every `σ(η(ι))` is a share vector that prices safely; and when the order is at least one, the
derivative at `ι` is the derivative of `η ↦ P_{γ,σ(η)}` at `η(ι)` composed with that of the model at
`ι`.

Reading: the parameters range over any real normed space `E`; the order is `n : WithTop ℕ∞` (`∞` is
every finite order and `⊤` the analytic order), smoothness `ContDiff ℝ n`; `σ` is `softmaxShare`,
`P_{γ,σ}` the drawn rows `drawnChart cut γ σ` at an admissible charge; "prices safely" is
`PricesSafely`; derivatives are Fréchet derivatives (`fderiv`). -/
theorem contDiff_drawnChart_softmaxShare_comp {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {η : E → G.ProdFun}
    (hη : ContDiff ℝ n η) :
    ContDiff ℝ n (fun ι => G.drawnChart cut γ (G.softmaxShare (η ι))) ∧
      (∀ ι, G.IsShareVector (G.softmaxShare (η ι)) ∧ PricesSafely G cut γ (G.softmaxShare (η ι))) ∧
      (n ≠ 0 → ∀ ι, fderiv ℝ (fun ι' => G.drawnChart cut γ (G.softmaxShare (η ι'))) ι =
        (fderiv ℝ (fun ζ => G.drawnChart cut γ (G.softmaxShare ζ)) (η ι)).comp
          (fderiv ℝ η ι)) := by
  exact Skeleton.contDiff_drawnChart_softmaxShare_comp hadm cut hη

/-- **E-VI-42(d), the parameter gradient** (VI.42(d), last two sentences; cut arm by clause (C)).
If the model is differentiable at `ι`, so is `ι ↦ LL_cnt(η(ι))` for every count vector `cnt`,
and its derivative along a direction `w` of the parameters is the sum over productions `q` of the
derivative of `η(·)_q` along `w` times (a)'s `∂LL_cnt/∂η_q` at `η(ι)`: the parameter gradient is
the model's Jacobian, transposed, applied to (a).

Reading: `LL_cnt` is `countLogLikAt`, (a)'s partial derivative `logitGradient` (as in
`cutIf_countLogLik_logitGradient`); the count vector is any real vector on the productions (neither
a sign nor flow conservation); the derivative of `η(·)_q` along `w` is `fderiv ℝ η ι w R q`. -/
theorem fderiv_sum_mul_log_drawnChart_comp {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {η : E → G.ProdFun} {ι : E}
    (hη : DifferentiableAt ℝ η ι) (cnt : G.ProdFun) :
    DifferentiableAt ℝ (fun ι' => countLogLikAt G cut γ cnt (η ι')) ι ∧
      ∀ w : E, fderiv ℝ (fun ι' => countLogLikAt G cut γ cnt (η ι')) ι w =
        ∑ R, ∑ q : G.Production R, fderiv ℝ η ι w R q * logitGradient G cut γ cnt (η ι) R q := by
  exact Skeleton.fderiv_sum_mul_log_drawnChart_comp hadm cut hη cnt

end LawsOnSharesAndModels

section DistanceToTheNormalLaw

section DistanceToTheNormalLaw

/-! #### VI.46 — the distance of a corpus total to the normal law, read from the pricing before
any draw -/

/-- **E-VI-46** (VI.46, the distance of a corpus total to the normal law). Under (DM) with `n ≥ 1`
derivations, at every charge (cut arm by (C)), let `f` be a statistic with
`σ² := Var(X^f_s) > 0`. The Kolmogorov distance from the law of the unweighted corpus total,
centred and scaled, `(Σ_{i≤n} X^f(τ_i) − n φ^f(s))/(σ√n)`, to the standard normal law is at most
`21/4·𝔼|X^f_s − φ^f(s)|³/(σ³√n)`, and at most `21/4·√(3 + cum^f_4(s)/σ⁴)/√n`. Both bounds hold at
every proper subcritical law in place of the truth, on any skeleton.

Reading: the statement is made at every proper subcritical law `Q` in place of the truth, as the
clause's last sentence says; the truth of (DM) is one such law (`G.shareLaw cut γ m s` is the
derivation law of the drawn rows, `Skeleton.shareLaw_of_isProperLaw`, on either arm). The corpus is
a data sample (`IsDataSample`: independent draws `τ_i` on a probability space, each of law
`derivationMeasure Q hQ s`); `X^f` is `pathStat f`; `φ^f` is `statMean Q hQ f`; `σ > 0` with
`Var = σ²`; `n` is `N ≠ 0`; the law of the scaled total is the image measure `P.map`; the standard
normal law is `gaussianReal 0 1`; the Kolmogorov distance is `kolmogorovDist`; `cum^f_4` is
`cumulantVector Q hQ f 4`, the solution of II.7's system `(I − M) cum_4 = b_4` on a skeleton
(`cumulantVector_partitionSource_system`), which the bound itself does not read. -/
theorem kolmogorovDist_corpusTotal_le_and_cumulantVector {V : Type*} [Fintype V] [DecidableEq V] (G
    : Skeleton V) (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (f : G.ProdFun) (s : V) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (τ : ℕ → Ω → G.Derivation s)
    (hdata : G.IsDataSample P τ (G.derivationMeasure Q hQ s)) (σ : ℝ) (hσ : 0 < σ)
    (hvar : variance (fun t : G.Derivation s => t.pathStat f) (G.derivationMeasure Q hQ s) =
      σ ^ 2) (N : ℕ) (hN : N ≠ 0) :
    kolmogorovDist (P.map fun ω => (σ * Real.sqrt (N : ℝ))⁻¹ *
        (∑ k ∈ Finset.range N, (τ k ω).pathStat f - N * G.statMean Q hQ f s))
        (gaussianReal 0 1) ≤
      (21 / 4 * ∫ t, |t.pathStat f - G.statMean Q hQ f s| ^ 3 ∂(G.derivationMeasure Q hQ s)) /
        (σ ^ 3 * Real.sqrt (N : ℝ)) ∧
    kolmogorovDist (P.map fun ω => (σ * Real.sqrt (N : ℝ))⁻¹ *
        (∑ k ∈ Finset.range N, (τ k ω).pathStat f - N * G.statMean Q hQ f s))
        (gaussianReal 0 1) ≤
      21 / 4 * Real.sqrt (3 + G.cumulantVector Q hQ f 4 s / σ ^ 4) / Real.sqrt (N : ℝ) := by
  exact ⟨IsDataSample.kolmogorovDist_corpusTotal_le hQ hsub f s hdata hσ hvar hN,
    IsDataSample.kolmogorovDist_corpusTotal_le_cumulantVector hQ hsub f s hdata hσ hvar hN⟩

/-- **E-VI-46, under the data model** (VI.46). Under (DM) at `(γ, m_true)`, on either arm, with
`n ≥ 1` derivations and a statistic `f` with `σ² := Var(X^f_s) > 0`, the Kolmogorov distance from
the law of `(Σ_{i≤n} X^f(τ_i) − n φ^f(s))/(σ√n)` to the standard normal law is at most
`21/4·𝔼|X^f_s − φ^f(s)|³/(σ³√n)` and at most `21/4·√(3 + cum^f_4(s)/σ⁴)/√n`, with `φ^f` and
`cum^f_4` those of the pricing output the corpus is drawn from and `𝔼`, `Var` taken under its
derivation law from `s`.

Reading: (DM) is `G.IsDataSample P τ (G.shareLaw cut γ mstar s)` at an admissible grammar and a
share vector `m_true = mstar`, as in `tendstoInDistribution_pooled_and_plugIn`; the flag `cut` is
clause (C); the law the corpus is drawn from is the drawn rows `Q := G.drawnChart cut γ mstar` (on
the cut arm the cut law of the cut pricing), proper by `Skeleton.drawnChart_safe`, and `G.shareLaw
cut γ mstar s` is its derivation measure from `s`; `φ^f` is `statMean Q hQ f`, `cum^f_4` is
`cumulantVector Q hQ f 4`; the rest as in `kolmogorovDist_corpusTotal_le_and_cumulantVector`. -/
theorem isDataSample_kolmogorovDist_corpusTotal_le_shareLaw {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar : G.ProdFun)
    (hmstar : G.IsShareVector mstar) (f : G.ProdFun) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (τ : ℕ → Ω → G.Derivation s)
    (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) (σ : ℝ) (hσ : 0 < σ)
    (hvar : variance (fun t : G.Derivation s => t.pathStat f) (G.shareLaw cut γ mstar s) =
      σ ^ 2) (N : ℕ) (hN : N ≠ 0) :
    let Q := G.drawnChart cut γ mstar
    let hQ : G.IsProperLaw Q := (Skeleton.drawnChart_safe hadm cut hmstar).1
    kolmogorovDist (P.map fun ω => (σ * Real.sqrt (N : ℝ))⁻¹ *
        (∑ k ∈ Finset.range N, (τ k ω).pathStat f - N * G.statMean Q hQ f s))
        (gaussianReal 0 1) ≤
      (21 / 4 * ∫ t, |t.pathStat f - G.statMean Q hQ f s| ^ 3 ∂(G.shareLaw cut γ mstar s)) /
        (σ ^ 3 * Real.sqrt (N : ℝ)) ∧
    kolmogorovDist (P.map fun ω => (σ * Real.sqrt (N : ℝ))⁻¹ *
        (∑ k ∈ Finset.range N, (τ k ω).pathStat f - N * G.statMean Q hQ f s))
        (gaussianReal 0 1) ≤
      21 / 4 * Real.sqrt (3 + G.cumulantVector Q hQ f 4 s / σ ^ 4) / Real.sqrt (N : ℝ) := by
  exact Skeleton.IsDataSample.kolmogorovDist_corpusTotal_le_shareLaw G s γ hadm cut mstar
    hmstar f P τ hdata σ hσ hvar N hN

/-- **E-VI-46, the first bound at a law that finishes with probability one** (VI.46). Let `Q` be
proper rows under which the derivations from every rule carry total mass one, critical rows among
them, and `f` a statistic with variance `σ² > 0` at `s` and a finite third absolute central moment.
For a corpus of `N ≥ 1` independent derivations from `s`, the total of `f`, centred at `N` times its
mean and divided by `σ√N`, is within `21/4·𝔼|X^f − 𝔼X^f|³/(σ³√N)` of the standard normal law in
Kolmogorov distance.

Reading: the law of a derivation is `CriticalSize.derivPMFOfConsistent`, the product of the
probabilities of its productions. At subcritical rows the third moment is finite of itself
(`kolmogorovDist_corpusTotal_le_and_cumulantVector`); off them its finiteness is a hypothesis here.
-/
theorem kolmogorovDist_corpusTotal_le_of_mass_eq_one {V : Type*} [Fintype V] {G : Skeleton V}
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) (f : G.ProdFun) (s : V)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : ℕ → Ω → G.Derivation s}
    (hdata : G.IsDataSample P τ
      (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons s).toMeasure)
    {σ : ℝ} (hσ : 0 < σ)
    (hvar : variance (fun t : G.Derivation s => t.pathStat f)
      (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons s).toMeasure = σ ^ 2)
    (h3 : Integrable (fun t : G.Derivation s => |t.pathStat f - ∫ t', t'.pathStat f
      ∂(CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons s).toMeasure| ^ 3)
      (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons s).toMeasure)
    {N : ℕ} (hN : N ≠ 0) :
    let μ := (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons s).toMeasure
    kolmogorovDist (P.map fun ω => (σ * √(N : ℝ))⁻¹ *
        (∑ k ∈ Finset.range N, (τ k ω).pathStat f - N * ∫ t, t.pathStat f ∂μ))
        (gaussianReal 0 1) ≤
      (21 / 4 * ∫ t, |t.pathStat f - ∫ t', t'.pathStat f ∂μ| ^ 3 ∂μ) / (σ ^ 3 * √(N : ℝ)) := by
  classical
  exact Skeleton.kolmogorovDist_corpusTotal_le_of_mass_eq_one hQ hcons f s hdata hσ hvar h3 hN

/-- **E-VI-46, the first bound at any law on the derivations** (VI.46). Let `μ` be a law on the
derivations from `s` and `X` a real function of a derivation with mean `a`, variance `σ² > 0` and a
finite third absolute central moment. For a corpus of `N ≥ 1` independent derivations with law `μ`,
the total of `X`, centred at `N·a` and divided by `σ√N`, is within `21/4·𝔼|X − a|³/(σ³√N)` of the
standard normal law in Kolmogorov distance.

Reading: `X` need not be a sum over productions. -/
theorem kolmogorovDist_sum_le {V : Type*} [Fintype V] {G : Skeleton V} {s : V}
    {μ : Measure (G.Derivation s)}
    (X : G.Derivation s → ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : ℕ → Ω → G.Derivation s} (hdata : G.IsDataSample P τ μ)
    {σ : ℝ} (hσ : 0 < σ) (hvar : variance X μ = σ ^ 2)
    (h3 : Integrable (fun t => |X t - ∫ t', X t' ∂μ| ^ 3) μ) {N : ℕ} (hN : N ≠ 0) :
    kolmogorovDist (P.map fun ω => (σ * √(N : ℝ))⁻¹ *
        (∑ k ∈ Finset.range N, X (τ k ω) - N * ∫ t, X t ∂μ)) (gaussianReal 0 1) ≤
      (21 / 4 * ∫ t, |X t - ∫ t', X t' ∂μ| ^ 3 ∂μ) / (σ ^ 3 * √(N : ℝ)) := by
  classical
  exact Skeleton.IsDataSample.kolmogorovDist_sum_le X hdata hσ hvar h3 hN

/-- **E-VI-46, counts need no moment** (VI.46). Let `μ` be a law on the derivations from `s` and `E`
a set of derivations of probability `0 < q < 1`. For a corpus of `N ≥ 1` independent derivations
with law `μ`, the number of them in `E`, centred at `N·q` and divided by `√(q(1 − q))·√N`, is within
`21/4/(√(q(1 − q))·√N)` of the standard normal law in Kolmogorov distance.

Reading: the number is the sum of the indicator of `E`. -/
theorem kolmogorovDist_count_le {V : Type*} [Fintype V] {G : Skeleton V} {s : V}
    {μ : Measure (G.Derivation s)}
    (E : Set (G.Derivation s)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : ℕ → Ω → G.Derivation s} (hdata : G.IsDataSample P τ μ)
    {q : ℝ} (hq : μ.real E = q) (hq0 : 0 < q) (hq1 : q < 1) {N : ℕ} (hN : N ≠ 0) :
    kolmogorovDist (P.map fun ω => (√(q * (1 - q)) * √(N : ℝ))⁻¹ *
        (∑ k ∈ Finset.range N, E.indicator 1 (τ k ω) - N * q)) (gaussianReal 0 1) ≤
      21 / 4 / (√(q * (1 - q)) * √(N : ℝ)) := by
  classical
  exact Skeleton.IsDataSample.kolmogorovDist_count_le E hdata hq hq0 hq1 hN

/-- **E-VI-46, the uses at the root at a law that finishes with probability one** (VI.46). In the
setting of `kolmogorovDist_corpusTotal_le_of_mass_eq_one`, for a production `p` of `s` of
probability `0 < q < 1`: the number of derivations of the corpus whose root applies `p`, centred at
`N·q` and divided by `√(q(1 − q))·√N`, is within `21/4/(√(q(1 − q))·√N)` of the standard normal law.

Reading: `q` is `Q s p`; no moment is assumed. -/
theorem kolmogorovDist_rootCount_le_of_mass_eq_one {V : Type*} [Fintype V] {G : Skeleton V}
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) (s : V) (p : G.Production s)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : ℕ → Ω → G.Derivation s}
    (hdata : G.IsDataSample P τ
      (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons s).toMeasure)
    (h0 : 0 < Q s p) (h1 : Q s p < 1) {N : ℕ} (hN : N ≠ 0) :
    kolmogorovDist (P.map fun ω => (√(Q s p * (1 - Q s p)) * √(N : ℝ))⁻¹ *
        (∑ k ∈ Finset.range N,
          ({t | ∃ ch, t = .node p ch} : Set (G.Derivation s)).indicator 1 (τ k ω) - N * Q s p))
        (gaussianReal 0 1) ≤
      21 / 4 / (√(Q s p * (1 - Q s p)) * √(N : ℝ)) := by
  classical
  exact Skeleton.kolmogorovDist_rootCount_le_of_mass_eq_one hQ hcons s p hdata h0 h1 hN

end DistanceToTheNormalLaw

end DistanceToTheNormalLaw

section DrawnShareVectors

section DrawnShareVectors

/-! #### VI.15(d) — at any law on share vectors: the expected size when the share vector is drawn -/

open BranchingDivergence AveragedSizeWitness in
/-- **E-VI-15(d), witness: the expected size at one share vector** (VI.15(d)). On `S → ⟨S⟩⟨S⟩ | ε`
at the unit charge, for every `0 < u < 2` the shares `(u, 2 − u)` (`u` on `⟨S⟩⟨S⟩`) are a share
vector; on either arm the expected size of a derivation from `S` drawn from its pricing is the
finite number `(1 + √(9 − 4u))/(2(2 − u))`; that number is `Γ̄(S)`; and `Γ̄(S) ≥ 1/(2 − u)`.

Reading: the skeleton is `BranchingDivergence.treeSkeleton` (one rule `()`, production `true` is
`⟨S⟩⟨S⟩`, production `false` is `ε`); the shares `(u, 2 − u)` are `AveragedSizeWitness.branchShares
u`; the arm is `cut : Bool` and the law drawn from the pricing is `shareLaw cut unitCharge`; on this
skeleton the cut skeleton is the skeleton itself (`AveragedSizeWitness.treeSkeleton_cutIf`), so
`Γ̄` is `chargedLfp` at the unit charge on either arm; the size is the number of nodes
`DerivationLaw.nodeCount`, its expectation a lower integral in `[0, ∞]`, equal to the real number
`ENNReal.ofReal …` (so finite). -/
theorem witness_treeSkeleton_chargedLfp_branchShares :
    ∀ u : ℝ, 0 < u → u < 2 →
      treeSkeleton.IsShareVector (branchShares u) ∧
      (∀ cut : Bool, ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
          ∂treeSkeleton.shareLaw cut treeSkeleton.unitCharge (branchShares u) ()
        = ENNReal.ofReal ((1 + Real.sqrt (9 - 4 * u)) / (2 * (2 - u)))) ∧
      treeSkeleton.chargedLfp treeSkeleton.unitCharge (branchShares u) ()
        = (1 + Real.sqrt (9 - 4 * u)) / (2 * (2 - u)) ∧
      (2 - u)⁻¹ ≤ treeSkeleton.chargedLfp treeSkeleton.unitCharge (branchShares u) () := by
  exact fun _ h0 h2 => ⟨isShareVector_branchShares h0 h2,
    fun cut => lintegral_nodeCount_shareLaw_branchShares cut h0 h2,
    chargedLfp_branchShares h0 h2, inv_two_sub_le_chargedLfp h0 h2⟩

open BranchingDivergence AveragedSizeWitness in
/-- **E-VI-15(d), witness: a share vector drawn, then a derivation — infinite expected size**
(VI.15(d)). On `S → ⟨S⟩⟨S⟩ | ε` at the unit charge, on either arm: for every law `ν` on `u` carried
by `(0, 2)` with `c · (length on (a, 2)) ≤ ν` for some `a < 2` and `c > 0`, drawing `u` by `ν` and
then a derivation from `S` from the pricing of `(u, 2 − u)` gives a law of infinite expected size.

Reading: as in `witness_treeSkeleton_chargedLfp_branchShares`; the law on `u` is `ν : Measure ℝ`,
carried by `(0, 2)` (`∀ᵐ u ∂ν, u ∈ Set.Ioo 0 2`); the length measure on `(a, 2)` is
`volume.restrict (Set.Ioo a 2)` and `c` a nonzero multiplier in `[0, ∞]`; the law of the drawn share
vector is `ν.map branchShares` and the law of the derivation drawn from its pricing is
`(ν.map branchShares).bind (fun m => shareLaw cut unitCharge m ())`.

Widened: `ν` is any measure with these two properties (the clause: a probability law). -/
theorem witness_treeSkeleton_lintegral_nodeCount_bind_eq_top :
    ∀ (cut : Bool) (ν : Measure ℝ), (∀ᵐ u ∂ν, u ∈ Set.Ioo 0 2) → ∀ a : ℝ, a < 2 →
      ∀ c : ℝ≥0∞, c ≠ 0 → c • volume.restrict (Set.Ioo a 2) ≤ ν →
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂((ν.map branchShares).bind fun m =>
          treeSkeleton.shareLaw cut treeSkeleton.unitCharge m ()) = ⊤ := by
  exact fun cut _ hν _ ha _ hc hνc => lintegral_nodeCount_bind_eq_top cut hν ha hc hνc

open BranchingDivergence AveragedSizeWitness in
/-- **E-VI-15(d), witness: the uniform law** (VI.15(d)). On `S → ⟨S⟩⟨S⟩ | ε` at the unit charge, on
either arm, the uniform law on `u ∈ (0, 2)`, read on the share vectors `(u, 2 − u)`, is a
probability law carried by share vectors; the law of a derivation drawn from the pricing of a share
vector drawn by it is a probability law; almost every drawn share vector prices a law of finite
expected size; and the drawn law does not have finite expected size.

Reading: as in `witness_treeSkeleton_lintegral_nodeCount_bind_eq_top`; the uniform law read on the
share vectors is `AveragedSizeWitness.uniformSegmentLaw` (the image of `(1/2)·volume` on `(0, 2)`
under `u ↦ (u, 2 − u)`); finite expected size is `HasFiniteMeanSize`. -/
theorem witness_treeSkeleton_not_hasFiniteMeanSize_bind :
    ∀ cut : Bool,
      IsProbabilityMeasure uniformSegmentLaw ∧
      (∀ᵐ m ∂uniformSegmentLaw, treeSkeleton.IsShareVector m) ∧
      IsProbabilityMeasure (uniformSegmentLaw.bind fun m =>
        treeSkeleton.shareLaw cut treeSkeleton.unitCharge m ()) ∧
      (∀ᵐ m ∂uniformSegmentLaw,
        treeSkeleton.HasFiniteMeanSize (treeSkeleton.shareLaw cut treeSkeleton.unitCharge m ())) ∧
      ¬ treeSkeleton.HasFiniteMeanSize (uniformSegmentLaw.bind fun m =>
        treeSkeleton.shareLaw cut treeSkeleton.unitCharge m ()) := by
  exact fun cut => uniformSegmentLaw_witness cut

open BranchingDivergence AveragedSizeWitness in
/-- **E-VI-15(d), witness: the uniform law is among them** (VI.15(d)). The uniform law on `(0, 2)`
is among the laws of `witness_treeSkeleton_lintegral_nodeCount_bind_eq_top`: it is a probability law
carried by `(0, 2)`, at least a positive multiple of the length measure on an interval `(a, 2)`, and
its image on the share vectors `(u, 2 − u)` is the law of
`witness_treeSkeleton_not_hasFiniteMeanSize_bind`.

Reading: the uniform law on `(0, 2)` is `(1/2) · volume` restricted to `(0, 2)`
(`(2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Ioo 0 2)`); the hypotheses are those of
`witness_treeSkeleton_lintegral_nodeCount_bind_eq_top` (`a = 0`, `c = 1/2`); its image under `u ↦
(u, 2 − u)` is `AveragedSizeWitness.uniformSegmentLaw` by definition. -/
theorem witness_treeSkeleton_uniformSegmentLaw_mem :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Ioo (0 : ℝ) 2)) ∧
      (∀ᵐ u ∂((2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Ioo (0 : ℝ) 2)), u ∈ Set.Ioo 0 2) ∧
      (∃ a : ℝ, a < 2 ∧ ∃ c : ℝ≥0∞, c ≠ 0 ∧
        c • volume.restrict (Set.Ioo a 2) ≤ (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Ioo (0 : ℝ) 2)) ∧
      uniformSegmentLaw =
        ((2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Ioo (0 : ℝ) 2)).map branchShares := by
  exact uniformSegmentLaw_mem

open BranchingDivergence AveragedSizeWitness in
/-- **E-VI-15(d), witness: the pricing of no share vector** (VI.15(d)). On `S → ⟨S⟩⟨S⟩ | ε`, the law
of a derivation drawn, on either arm, from the pricing at the unit charge of a share vector drawn by
the uniform law is not the law of a derivation drawn from the pricing of any share vector at any
charge, on either arm.

Reading: the reason is the expected size, infinite for the drawn law
(`witness_treeSkeleton_not_hasFiniteMeanSize_bind`) and finite for every pricing of a share vector
(`anchoredFlow_instances`); the laws are as in `witness_treeSkeleton_not_hasFiniteMeanSize_bind`; a
charge is positive (`IsPositiveCharge`, I.D4); the arms are `cut` (of the drawn law) and `cut'` (of
the pricing compared with it). -/
theorem witness_treeSkeleton_uniformSegmentLaw_bind_ne_shareLaw :
    ∀ (cut cut' : Bool) (γ m : treeSkeleton.ProdFun), treeSkeleton.IsPositiveCharge γ →
      treeSkeleton.IsShareVector m →
        (uniformSegmentLaw.bind fun m' => treeSkeleton.shareLaw cut treeSkeleton.unitCharge m' ())
          ≠ treeSkeleton.shareLaw cut' γ m () := by
  exact fun cut cut' _ _ hγ hm => uniformSegmentLaw_bind_ne_shareLaw cut cut' hγ hm

end DrawnShareVectors

end DrawnShareVectors

/-! ### Supporting mathematics (VI.M1–VI.M8) -/

/-- **E-VI-M1** (VI.M1, the data-processing inequality). For finite measures `μ`, `μ′` on a
countable set, let `KL(μ ‖ μ′) := Σ_x [μ{x} ln(μ{x}/μ′{x}) − μ{x} + μ′{x}] ∈ [0, ∞]`, a summand
read `μ′{x}` where `μ{x} = 0` and `∞` where `μ{x} > 0 = μ′{x}`. For a map `f` from one countable
set to another, `KL(f_*μ ‖ f_*μ′) ≤ KL(μ ‖ μ′)`, `f_*` the image measure.

Reading: the source is `α`, countable with measurable points; `μ`, `μ′` are finite measures `μ`, `ν`
on it; `KL` is `InformationTheory.discDiv` of the point-mass tables `x ↦ μ{x}`, `x ↦ ν{x}`: the sum
in `[0, ∞]` of `InformationTheory.klTerm (μ{x}) (ν{x})`, which is
`μ{x} ln(μ{x}/ν{x}) − μ{x} + ν{x}`, `ν{x}` at `μ{x} = 0` and `⊤` at `μ{x} > 0 = ν{x}`, as the clause
reads the summand; `f_*μ` is `Measure.map f μ` (every map out of `α` is measurable, every set of `α`
being a countable union of measurable points).

Widened: the target `β` is any measurable space with measurable points, not
only a countable set. -/
theorem discDiv_map_le {α : Type*} {β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (f : α → β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    InformationTheory.discDiv (fun b => Measure.map f μ {b}) (fun b => Measure.map f ν {b}) ≤
      InformationTheory.discDiv (fun a => μ {a}) (fun a => ν {a}) := by
  exact InformationTheory.discDiv_map_le f μ ν

/-- **E-VI-M2** (VI.M2, a weighted strong law under pairwise independence and a second moment).
Let `a_0, a_1, …` be positive numbers with `n a_i / Σ_{k<n} a_k` bounded over all `n` and `i < n`.
Let `X_0, X_1, …` be real random variables on one probability space, square-integrable, pairwise
independent and identically distributed. Then almost surely
`(Σ_{i<n} a_i X_i) / (Σ_{i<n} a_i) → 𝔼X_0` as `n → ∞`.

Reading: the weights `a_i` are `w i`; the bound is a real `C` with `n w_i ≤ C Σ_{k<n} w_k` for all
`n` and `i < n` (`ProbabilityTheory.NegligibleRate w C`; the totals are positive, so this is the
boundedness of the ratios); `Σ_{i<n} a_i` is `Budget.spend w n`; the probability space is `Ω`
with the law `μ`; square-integrable is `MemLp (X i) 2 μ`; pairwise independent is `IndepFun`
on every pair of distinct indices; identically distributed is `IdentDistrib (X i) (X 0)`;
`𝔼X_0` is `∫ X 0 dμ`. -/
theorem ae_tendsto_weightedAverage {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {w : ℕ → ℝ} {C : ℝ} (hw : ∀ i, 0 < w i)
    (hrate : ProbabilityTheory.NegligibleRate w C) (hmem : ∀ i, MemLp (X i) 2 μ)
    (hindep : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, w i * X i ω) / Budget.spend w n)
      atTop (𝓝 (∫ ω, X 0 ω ∂μ)) := by
  exact ProbabilityTheory.ae_tendsto_weightedAverage hw hrate hmem hindep hident

/-- **E-VI-M3** (VI.M3, the Berry–Esseen theorem with the constant 21/4). Let `X_0, X_1, …` be
independent and identically distributed real random variables with `𝔼|X_0|³ < ∞`, `𝔼X_0 = 0` and
`𝔼X_0² = 1`. For every `n ≥ 1`, the Kolmogorov distance (the largest gap between the two
distribution functions) from the law of `n^{−1/2} Σ_{k<n} X_k` to the standard normal law is at
most `21/4 𝔼|X_0|³ / √n`.

Reading: the variables live on `Ω` with the law `P`; independence is mutual (`iIndepFun X P`);
identically distributed is `IdentDistrib (X i) (X 0)`; `𝔼|X_0|³ < ∞` is the integrability of
`|X 0|³`; the law of the scaled sum is the image measure `P.map`; the standard normal law is
`gaussianReal 0 1`; the Kolmogorov distance is `ProbabilityTheory.kolmogorovDist`, the supremum
over `z` of the gap between the two distribution functions at `z`; `n ≥ 1` is `n ≠ 0`. -/
theorem kolmogorovDist_inv_sqrt_mul_sum_le_21_div_4 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (h3 : Integrable (fun ω => |X 0 ω| ^ 3) P)
    (hm1 : ∫ ω, X 0 ω ∂P = 0) (hm2 : ∫ ω, X 0 ω ^ 2 ∂P = 1) {n : ℕ} (hn : n ≠ 0) :
    kolmogorovDist (P.map fun ω => (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, X k ω)
        (gaussianReal 0 1)
      ≤ 21 / 4 * (∫ ω, |X 0 ω| ^ 3 ∂P) / Real.sqrt n := by
  exact ProbabilityTheory.BerryEsseen.kolmogorovDist_inv_sqrt_mul_sum_le_21_div_4 hindep hident
    h3 hm1 hm2 hn

open BoundedContinuousFunction in
/-- **E-VI-M4** (VI.M4, Hájek's convolution theorem). Let `d ≥ 1` and, for every `n`, laws
`P_{n,h}` (`h ∈ ℝ^d`) on a space `Ω_n`, with `P_{n,h}` and `P_{n,0}` mutually absolutely
continuous for all large `n`, at every `h`. Let the family be locally asymptotically normal at a
positive definite information matrix `I`: there are statistics `ℓ̇_n` with
`ln(dP_{n,h}/dP_{n,0}) − hᵀℓ̇_n + hᵀIh/2 → 0` in `P_{n,0}`-probability for every `h`, and the law
of `ℓ̇_n` under `P_{n,0}` tends to `𝒩(0, I)`. Let `T_n` be statistics on `Ω_n` with values in
`ℝ^d`, regular: for every `h` the law of `T_n − h` under `P_{n,h}` tends to one law `L`. Then
`L = 𝒩(0, I^{-1}) ∗ L′` for a law `L′` on `ℝ^d`.

Reading: `ℝ^d` is `EuclideanSpace ℝ ι` for a finite `ι`; the experiments are `P n h`; the local
asymptotic normality is the structure `ProbabilityTheory.IsLocallyAsymptoticallyNormal P Λ Δ I`:
`I` positive definite, `P n 0` a law at every `n` and `P n h` a law for all large `n`, and for all
large `n` `P n h = (P n 0).withDensity (exp ∘ Λ n h)` (a density positive everywhere: this is the
mutual absolute continuity, `Λ n h` a real version of `ln(dP_{n,h}/dP_{n,0})`), `Λ n h` and the
score `ℓ̇_n = Δ n` measurable up to `P n 0`-null sets, the expansion in `P n 0`-probability, and
the law of `Δ n` under `P n 0` converging to `multivariateGaussian 0 I` (against every bounded
continuous function); the statistics `T_n` are `S n`, measurable up to `P n 0`-null sets; the
regularity `hreg` is read at a matrix `A`, the law of `S n − A h` under `P n h` converging to `L`
against every bounded continuous function; the convolution is `∗`. At `A = 1` (`κ = ι`) the
conclusion is `L = 𝒩(0, I⁻¹) ∗ L′`, the clause's.

Widened: the statistics may take values in `EuclideanSpace ℝ κ` and be regular
for any matrix `A : Matrix κ ι ℝ` (the limit is then `𝒩(0, A I⁻¹ Aᵀ) ∗ L′`); `d = 0` (an empty
`ι`) is allowed; `P n h` need be a law only for all large `n`. -/
theorem isLocallyAsymptoticallyNormal_exists_eq_conv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, EuclideanSpace ℝ ι → Measure (Ω n)} {Λ : ∀ n, EuclideanSpace ℝ ι → Ω n → ℝ}
    {Δ : ∀ n, Ω n → EuclideanSpace ℝ ι} {I : Matrix ι ι ℝ} {κ : Type*} [Fintype κ]
    [DecidableEq κ] (hP : ProbabilityTheory.IsLocallyAsymptoticallyNormal P Λ Δ I)
    (A : Matrix κ ι ℝ) {S : ∀ n, Ω n → EuclideanSpace ℝ κ}
    (hS : ∀ n, AEMeasurable (S n) (P n 0)) {L : Measure (EuclideanSpace ℝ κ)}
    [IsProbabilityMeasure L]
    (hreg : ∀ (h : EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ κ →ᵇ ℝ),
      Tendsto (fun n => ∫ ω, g (S n ω - WithLp.toLp 2 (A.mulVec (WithLp.ofLp h))) ∂P n h)
        atTop (𝓝 (∫ y, g y ∂L))) :
    ∃ M : Measure (EuclideanSpace ℝ κ), IsProbabilityMeasure M ∧
      L = multivariateGaussian 0 (A * I⁻¹ * A.transpose) ∗ M := by
  exact ProbabilityTheory.IsLocallyAsymptoticallyNormal.exists_eq_conv hP A hS hreg

open BoundedContinuousFunction in
/-- **E-VI-M5** (VI.M5, Le Cam's third lemma, Gaussian form). For every `n` let `P_n` and `P′_n` be
laws on a space `Ω_n`, `P′_n` with the density `e^{Λ_n}` against `P_n` for all large `n`, `Λ_n`
real. Let `d ≥ 1`, `S` a positive semidefinite `d × d` matrix, `a ∈ ℝ^d`, `E` a topological space
with its Borel sets, `f : ℝ^d → E` continuous and `X_n` statistics on `Ω_n` with values in `E`. If
under `P_n` the law of `(X_n, Λ_n)` tends to the law of `(f(Y), aᵀY − aᵀSa/2)`, `Y` of law
`𝒩(0, S)`, then under `P′_n` the law of `X_n` tends to the law of `f(Y′)`, `Y′` of law `𝒩(Sa, S)`.

Reading: `ℝ^d` is `EuclideanSpace ℝ κ` for a finite `κ`; `n → ∞` is a filter `l` on the index type
`ι` (`atTop` on `ℕ`); `P_n`, `P′_n` are `P i`, `Q i` on `Ω i`; the density is
`Q i = (P i).withDensity (ω ↦ e^{Λ i ω})` for all large `i` (`hQ`), and `Q i` is a law for all
large `i` (`hQprob`); `a` is `b`, `aᵀY` is `inner ℝ y b` and `aᵀSa` is
`WithLp.ofLp b ⬝ᵥ S.mulVec (WithLp.ofLp b)`; `𝒩(m, S)` is `multivariateGaussian m S`, with `Sa`
the vector `WithLp.toLp 2 (S.mulVec (WithLp.ofLp b))`; the statistics `X_n` and the log-densities
`Λ_n` are measurable up to `P_n`-null sets (`hX`, `hΛ`); convergence in law is the convergence of
the integral of every bounded continuous function (`F` on `E × ℝ` in the hypothesis, `g` on `E`
in the conclusion, which is stated at each `g`).

Widened: any index type and filter in place of `n → ∞`; the `P_n` need only be
finite measures, and `P′_n` need be a law with the density `e^{Λ_n}` only for all large `n`;
`d = 0` (an empty `κ`) is allowed; the statistics need only be measurable up to null sets. -/
theorem tendsto_integral_withDensity_exp_of_tendsto_gaussian {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P Q : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)]
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] {l : Filter ι}
    {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Matrix κ κ ℝ} (hS : S.PosSemidef)
    (b : EuclideanSpace ℝ κ) {f : EuclideanSpace ℝ κ → E} (hf : Continuous f)
    {X : ∀ i, Ω i → E} {Λ : ∀ i, Ω i → ℝ} (hX : ∀ i, AEMeasurable (X i) (P i))
    (hΛ : ∀ i, AEMeasurable (Λ i) (P i))
    (hQ : ∀ᶠ i in l, Q i = (P i).withDensity fun ω => ENNReal.ofReal (Real.exp (Λ i ω)))
    (hQprob : ∀ᶠ i in l, IsProbabilityMeasure (Q i))
    (h : ∀ F : E × ℝ →ᵇ ℝ, Tendsto (fun i => ∫ ω, F (X i ω, Λ i ω) ∂P i) l
      (𝓝 (∫ y, F (f y, inner ℝ y b - WithLp.ofLp b ⬝ᵥ S.mulVec (WithLp.ofLp b) / 2)
        ∂multivariateGaussian 0 S)))
    (g : E →ᵇ ℝ) :
    Tendsto (fun i => ∫ ω, g (X i ω) ∂Q i) l
      (𝓝 (∫ y, g (f y) ∂multivariateGaussian (WithLp.toLp 2 (S.mulVec (WithLp.ofLp b))) S)) := by
  exact ProbabilityTheory.tendsto_integral_withDensity_exp_of_tendsto_integral_gaussian hS b hf
    hX hΛ hQ hQprob h g

/-- **E-VI-M6** (VI.M6, the log-sum inequality at two terms, strict). Let `x_1, x_2 ≥ 0` and
`y_1, y_2 > 0` with `x_1/y_1 ≠ x_2/y_2`; a term `0 · ln(0/y)` reads `0`, as in V.M2. Then
`(x_1 + x_2) ln((x_1 + x_2)/(y_1 + y_2)) < x_1 ln(x_1/y_1) + x_2 ln(x_2/y_2)`.

Reading: `x_i` is `u_i` and `y_i` is `v_i`; `ln` is `Real.log`, with `Real.log 0 = 0`, so a term
`0 · ln(0/y)` reads `0` as in the clause. The clause's inequality is the statement at `a = b = 1`.

Widened: at positive weights `a`, `b`,
`(a x_1 + b x_2) ln((a x_1 + b x_2)/(a y_1 + b y_2)) < a x_1 ln(x_1/y_1) + b x_2 ln(x_2/y_2)`. -/
theorem mul_log_div_add_lt {u₁ u₂ v₁ v₂ a b : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hv₁ : 0 < v₁)
    (hv₂ : 0 < v₂) (ha : 0 < a) (hb : 0 < b) (hne : u₁ / v₁ ≠ u₂ / v₂) :
    (a * u₁ + b * u₂) * Real.log ((a * u₁ + b * u₂) / (a * v₁ + b * v₂)) <
      a * (u₁ * Real.log (u₁ / v₁)) + b * (u₂ * Real.log (u₂ / v₂)) := by
  exact PricedGrammars.Skeleton.mul_log_div_add_lt hu₁ hu₂ hv₁ hv₂ ha hb hne

/-- **E-VI-M7(a)** (VI.M7(a), the spectral radius of a lumped matrix, the whole matrix). Let `M ≥ 0`
be a real square matrix on a finite nonempty set `V` of indices, `V′` a finite set of indices,
`ψ : V → V′` onto, and `M′` a real square matrix on `V′` whose rows are the rows of `M` summed
along `ψ`: at every `i ∈ V` and `i′ ∈ V′`, `Σ_{j : ψ(j) = i′} M_{ij} = M′_{ψ(i) i′}`. Then
`ρ(M) = ρ(M′)`.

Reading: `M` is `M : Matrix V V ℝ` and `M′` is `M' : Matrix W W ℝ` on finite index types `V`, `W`
(`W` is the clause's `V′`); `ψ` onto is `hψ` and `M ≥ 0` is `hM`. The condition on the rows is `h`,
the matrix equation `M Ψ = Ψ M′` with `Ψ = (1 : Matrix W W ℝ).submatrix ψ id`, the `0/1` matrix with
`Ψ_{ii′} = 1` iff `ψ i = i′`: its entry at `(i, i′)` is the sum of `M_{ij}` over `ψ j = i′` on the
left and `M′_{ψ(i) i′}` on the right (`Matrix.mul_one_submatrix_apply`,
`Matrix.one_submatrix_mul_apply`). The spectral radius `ρ` of a real matrix read as a complex matrix
is `spectralRadius ℂ (M.map Complex.ofReal)` in `[0, ∞]`.

Widened: the index types carry no `Nonempty`. -/
theorem spectralRadius_eq_of_lumping {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {ψ : V → W} (hψ : Function.Surjective ψ) {M : Matrix V V ℝ}
    {M' : Matrix W W ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (h : M * (1 : Matrix W W ℝ).submatrix ψ id = (1 : Matrix W W ℝ).submatrix ψ id * M') :
    spectralRadius ℂ (M.map Complex.ofReal) = spectralRadius ℂ (M'.map Complex.ofReal) := by
  exact Matrix.spectralRadius_eq_of_lumping hψ hM h

/-- **E-VI-M7(b)** (VI.M7(b), the spectral radius of a lumped matrix, block by block). Let `M ≥ 0`
be a real square matrix on a finite nonempty set `V` of indices, `V′` a finite set of indices,
`ψ : V → V′` onto, and `M′` a real square matrix on `V′` whose rows are the rows of `M` summed
along `ψ`: at every `i ∈ V` and `i′ ∈ V′`, `Σ_{j : ψ(j) = i′} M_{ij} = M′_{ψ(i) i′}`. For every
set `C` of indices of `V′`, `ρ(M|_{ψ^{-1}(C)}) = ρ(M′|_C)`, where `ψ^{-1}(C)` is the set of
indices of `V` that `ψ` sends into `C`.

Reading: as in `spectralRadius_eq_of_lumping`; `C` is `C : Set W` and `ψ^{-1}(C)` is `ψ ⁻¹' C`; the
principal block `M|_S` of a matrix on a set `S` of indices, with zeros outside `S × S`, is
`Matrix.blockOn M S`.

Widened: the index types carry no `Nonempty`. -/
theorem spectralRadius_blockOn_preimage_eq_of_lumping {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {ψ : V → W} (hψ : Function.Surjective ψ) {M : Matrix V V ℝ}
    {M' : Matrix W W ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (h : M * (1 : Matrix W W ℝ).submatrix ψ id = (1 : Matrix W W ℝ).submatrix ψ id * M')
    (C : Set W) :
    spectralRadius ℂ ((Matrix.blockOn M (ψ ⁻¹' C)).map Complex.ofReal)
      = spectralRadius ℂ ((Matrix.blockOn M' C).map Complex.ofReal) := by
  exact Matrix.spectralRadius_blockOn_preimage_eq_of_lumping hψ hM h C

/-! #### VI.M8 — the standard theorems named in Volume III -/

section TextbookTheorems

open scoped ENNReal NNReal Matrix

/-- **E-VI-M8(c)** (VI.M8(c), Hoeffding's lemma). Let `μ` be a probability law and `X` a real
random variable with `a ≤ X ≤ b` almost surely. Then `X − E X` is sub-Gaussian with parameter
`((b − a)/2)²`: at every real `t`, `e^{t(X − E X)}` is integrable and
`E e^{t(X − E X)} ≤ e^{((b − a)/2)² t²/2}`.

Reading: sub-Gaussian with parameter `c` is `HasSubgaussianMGF Y c μ` (integrability of `e^{tY}`
and `mgf Y μ t ≤ exp (c t² / 2)` at every `t`); `(b − a)/2` enters as `‖b − a‖₊ / 2`. -/
theorem hasSubgaussianMGF_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {a b : ℝ} (hm : AEMeasurable X μ)
    (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) :
    HasSubgaussianMGF (fun ω => X ω - μ[X]) ((‖b - a‖₊ / 2) ^ 2) μ := by
  exact ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hm hb

/-- **E-VI-M8(d)** (VI.M8(d), Hoeffding's inequality). Let `X_i` (`i` in a set) be independent
real random variables, `s` a finite set of indices, and each `X_i`, `i ∈ s`, sub-Gaussian with
parameter `c_i` (as in (c)). Then for every `ε ≥ 0`, `μ{Σ_{i∈s} X_i ≥ ε} ≤ e^{−ε²/(2 Σ_{i∈s} c_i)}`.

Reading: independence is `iIndepFun X μ`; the measure is read in `ℝ` (`μ.real`); the parameters
`c_i` are nonnegative (`ℝ≥0`).

Widened: that `μ` is a probability measure is not asked: independent variables live on one, or on
the zero measure, where the bound is trivial. -/
theorem measure_sum_ge_le_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {c : ι → ℝ≥0}
    {s : Finset ι} (h_subG : ∀ i ∈ s, HasSubgaussianMGF (X i) (c i) μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-ε ^ 2 / (2 * ∑ i ∈ s, c i)) := by
  exact HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h_indep h_subG hε

/-- **E-VI-M8(e)** (VI.M8(e), the strong law of large numbers). Let `X_0, X_1, …` be real random
variables, pairwise independent and identically distributed, with `X_0` integrable. Then
`(X_0 + ⋯ + X_{n−1})/n → E X_0` almost surely. -/
theorem strong_law_ae_real {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} (X : ℕ → Ω → ℝ)
    (hint : Integrable (X 0) μ) (hindep : Pairwise (Function.onFun (fun f g => f ⟂ᵢ[μ] g) X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, X i ω) / n) atTop
      (𝓝 (∫ x, X 0 x ∂μ)) := by
  exact ProbabilityTheory.strong_law_ae_real X hint hindep hident

/-- **E-VI-M8(f)** (VI.M8(f), the multivariate central limit theorem). Let `Y_0, Y_1, …` be
independent, identically distributed, square-integrable random vectors in `ℝ^ι` (`ι` finite), and
`S` a positive semidefinite matrix with `Var⟨Y_0, a⟩ = aᵀ S a` at every `a`. Then
`n^{−1/2} (Y_0 + ⋯ + Y_{n−1} − n E Y_0)` converges in law to the centred Gaussian law of
covariance `S`. -/
theorem tendstoInDistribution_clt_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hindep : iIndepFun Y P) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hL2 : MemLp (Y 0) 2 P)
    (hvar : ∀ a : EuclideanSpace ℝ ι,
      variance (fun ω => inner ℝ (Y 0 ω) a) P = a.ofLp ⬝ᵥ S.mulVec a.ofLp) :
    TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ •
        (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) • ∫ ω, Y 0 ω ∂P)) atTop id (fun _ => P)
      (multivariateGaussian 0 S) := by
  exact ProbabilityTheory.tendstoInDistribution_clt_multivariateGaussian hS hindep hident hL2
    hvar

/-- **E-VI-M8(g)** (VI.M8(g), the delta method: `g` measurable). Let `c_n ≠ 0` with `1/c_n → 0`,
`X_n` random vectors in a second countable real normed space with `c_n (X_n − a)` converging in
law to `Z`, and `g` measurable and differentiable at `a` with derivative `L`. Then
`c_n (g(X_n) − g(a))` converges in law to `L Z`.

Reading: along any countably generated filter; `E`, `F` second countable real normed spaces with
their Borel structure. -/
theorem tendstoInDistribution_deltaMethod {ι E F Ω Ω' : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {X : ι → Ω → E} {Z : Ω' → E} {a : E} {cn : ι → ℝ} {g : E → F}
    {L : E →L[ℝ] F} (hg : HasFDerivAt g L a) (hgm : Measurable g) (hc : ∀ n, cn n ≠ 0)
    (hc0 : Tendsto (fun n => (cn n)⁻¹) l (𝓝 0))
    (hX : TendstoInDistribution (fun n ω => cn n • (X n ω - a)) l Z (fun _ => μ) μ') :
    TendstoInDistribution (fun n ω => cn n • (g (X n ω) - g a)) l (fun ω => L (Z ω))
      (fun _ => μ) μ' := by
  exact ProbabilityTheory.tendstoInDistribution_deltaMethod hg hgm hc hc0 hX

/-- **E-VI-M8(g)** (VI.M8(g), the delta method: the scaled differences measurable). Let `c_n ≠ 0`
with `1/c_n → 0`, `X_n` random vectors in a second countable real normed space with
`c_n (X_n − a)` converging in law to `Z`, `g` differentiable at `a` with derivative `L`, and every
`c_n (g(X_n) − g(a))` measurable up to null sets. Then `c_n (g(X_n) − g(a))` converges in law to
`L Z`.

Reading: as for the form above. -/
theorem tendstoInDistribution_deltaMethod_of_aemeasurable {ι E F Ω Ω' : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {X : ι → Ω → E} {Z : Ω' → E} {a : E} {cn : ι → ℝ} {g : E → F}
    {L : E →L[ℝ] F} (hg : HasFDerivAt g L a) (hc : ∀ n, cn n ≠ 0)
    (hc0 : Tendsto (fun n => (cn n)⁻¹) l (𝓝 0))
    (hX : TendstoInDistribution (fun n ω => cn n • (X n ω - a)) l Z (fun _ => μ) μ')
    (hm : ∀ n, AEMeasurable (fun ω => cn n • (g (X n ω) - g a)) μ) :
    TendstoInDistribution (fun n ω => cn n • (g (X n ω) - g a)) l (fun ω => L (Z ω))
      (fun _ => μ) μ' := by
  exact ProbabilityTheory.tendstoInDistribution_deltaMethod_of_aemeasurable hg hc hc0 hX hm

/-- **E-VI-M8(h)** (VI.M8(h), Slutsky's lemma). Let `X_n` converge in law to `Z`, and `Y_n − X_n`
converge to `0` in probability, every `Y_n` measurable up to null sets, all on one probability
space, with values in a second countable seminormed group. Then `Y_n` converges in law to `Z`.

Reading: along any countably generated filter; "in probability" is `TendstoInMeasure … 0`. -/
theorem tendstoInDistribution_of_tendstoInMeasure_sub {ι E Ω' Ω'' : Type*}
    {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {m'' : MeasurableSpace Ω''} {μ'' : Measure Ω''} [IsProbabilityMeasure μ'']
    {mE : MeasurableSpace E} {l : Filter ι} [SeminormedAddCommGroup E]
    [SecondCountableTopology E] [BorelSpace E] {X : ι → Ω'' → E} [l.IsCountablyGenerated]
    (Y : ι → Ω'' → E) (Z : Ω' → E) (hX : TendstoInDistribution X l Z (fun _ => μ'') μ')
    (hYX : TendstoInMeasure μ'' (Y - X) l 0) (hY : ∀ i, AEMeasurable (Y i) μ'') :
    TendstoInDistribution Y l Z (fun _ => μ'') μ' := by
  exact MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub Y Z hX hYX hY

/-- **E-VI-M8(i)** (VI.M8(i), the Cauchy–Schwarz inequality in a real inner product space).
`⟨u, v⟩ ≤ ‖u‖ ‖v‖`. -/
theorem real_inner_le_norm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (u v : F) :
    inner ℝ u v ≤ ‖u‖ * ‖v‖ := by
  exact _root_.real_inner_le_norm u v

/-- **E-VI-M8(j)** (VI.M8(j), the matrix Cauchy–Schwarz inequality). Let `μ` be a finite measure
(a probability law in particular) and `X = (X_i)`, `Y = (Y_j)` finite families of
square-integrable real random variables. Then `Cov(X, Y) Cov(Y)⁻¹ Cov(X, Y)ᵀ ⪯ Cov(X)`: their
difference is positive semidefinite.

Reading: `Cov(X)` is `covMatrix X μ`, `Cov(X, Y)` is `crossCovMatrix X Y μ`; `⁻¹` is the matrix
inverse (`0` at a singular matrix). -/
theorem posSemidef_covMatrix_sub_crossCovMatrix {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [Finite ι] [Fintype κ] [DecidableEq κ]
    {X : ι → Ω → ℝ} {Y : κ → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 μ) (hY : ∀ j, MemLp (Y j) 2 μ) :
    (covMatrix X μ
      - crossCovMatrix X Y μ * (covMatrix Y μ)⁻¹ * (crossCovMatrix X Y μ)ᵀ).PosSemidef := by
  exact ProbabilityTheory.posSemidef_covMatrix_sub_crossCovMatrix hX hY

/-- **E-VI-M8(k)** (VI.M8(k), the inequality of arithmetic and geometric means, weighted). For
weights `w_i ≥ 0` of sum one and `z_i ≥ 0` (`i` in a finite set), `Π z_i^{w_i} ≤ Σ w_i z_i`. -/
theorem geom_mean_le_arith_mean_weighted {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) (hz : ∀ i ∈ s, 0 ≤ z i) :
    ∏ i ∈ s, z i ^ w i ≤ ∑ i ∈ s, w i * z i := by
  exact Real.geom_mean_le_arith_mean_weighted s w z hw h1 hz

/-- **E-VI-M8(l)** (VI.M8(l), Taylor's bounds for the exponential series). Let `x ≥ 0` and `n` a
natural number. If `x ≤ 1` and `n ≥ 1`, `e^x ≤ Σ_{k<n} x^k/k! + x^n (n + 1)/(n! n)`; and
`Σ_{k<n} x^k/k! ≤ e^x`. -/
theorem exp_bound_and_sum_le_exp {x : ℝ} (h1 : 0 ≤ x) (n : ℕ) :
    (x ≤ 1 → 0 < n → Real.exp x ≤
      ∑ m ∈ Finset.range n, x ^ m / m.factorial + x ^ n * (n + 1) / (n.factorial * n)) ∧
    ∑ i ∈ Finset.range n, x ^ i / i.factorial ≤ Real.exp x := by
  exact ⟨fun h2 hn => Real.exp_bound' h1 h2 hn, Real.sum_le_exp_of_nonneg h1 n⟩

/-- **E-VI-M8(n)** (VI.M8(n), differentiation of a series term by term: several variables). Let
`U` be an open connected set of a real normed space `E`, `f_k` (`k` in a set) functions on `E`
with values in a complete real normed space, each differentiable at every `x ∈ U` with derivative
`f_k'(x)`, `‖f_k'(x)‖ ≤ b(k)` at every `x ∈ U` for a summable `b`, and `Σ_k f_k(x_0)` convergent
at one `x_0 ∈ U`. Then at every `x ∈ U`, `Σ_k f_k` is differentiable with derivative
`Σ_k f_k'(x)`.

Reading: connected is `IsPreconnected` (with `x_0 ∈ U`, `U` is nonempty); derivatives are Fréchet
derivatives (`HasFDerivAt`). -/
theorem hasFDerivAt_tsum_of_isPreconnected {α E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [CompleteSpace F] [NormedSpace ℝ F] {b : α → ℝ}
    {f : α → E → F} {f' : α → E → E →L[ℝ] F} {U : Set E} {x₀ x : E} (hb : Summable b)
    (hU : IsOpen U) (hU' : IsPreconnected U) (hf : ∀ k, ∀ y ∈ U, HasFDerivAt (f k) (f' k y) y)
    (hf' : ∀ k, ∀ y ∈ U, ‖f' k y‖ ≤ b k) (hx₀ : x₀ ∈ U) (hf0 : Summable fun k => f k x₀)
    (hx : x ∈ U) : HasFDerivAt (fun y => ∑' k, f k y) (∑' k, f' k x) x := by
  exact _root_.hasFDerivAt_tsum_of_isPreconnected hb hU hU' hf hf' hx₀ hf0 hx

/-- **E-VI-M8(n)** (VI.M8(n), differentiation of a series term by term: one variable). Let `U` be
an open interval of reals (an open connected set), `f_k` (`k` in a set) real-variable functions
with values in a complete real normed space, each differentiable at every `x ∈ U` with derivative
`f_k'(x)`, `‖f_k'(x)‖ ≤ b(k)` at every `x ∈ U` for a summable `b`, and `Σ_k f_k(x_0)` convergent
at one `x_0 ∈ U`. Then at every `x ∈ U`, `Σ_k f_k` has derivative `Σ_k f_k'(x)`. -/
theorem hasDerivAt_tsum_of_isPreconnected {α F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    [NormedSpace ℝ F] {b : α → ℝ} {f f' : α → ℝ → F} {U : Set ℝ} {x₀ x : ℝ} (hb : Summable b)
    (hU : IsOpen U) (hU' : IsPreconnected U) (hf : ∀ k, ∀ y ∈ U, HasDerivAt (f k) (f' k y) y)
    (hf' : ∀ k, ∀ y ∈ U, ‖f' k y‖ ≤ b k) (hx₀ : x₀ ∈ U) (hf0 : Summable fun k => f k x₀)
    (hx : x ∈ U) : HasDerivAt (fun y => ∑' k, f k y) (∑' k, f' k x) x := by
  exact _root_.hasDerivAt_tsum_of_isPreconnected hb hU hU' hf hf' hx₀ hf0 hx

/-- **E-VI-M8(o)** (VI.M8(o), the mean value inequality). Let `s` be a convex set of a real normed
space, `f` a function with values in a real normed space, with derivative `f'(z)` within `s` at
every `z ∈ s`, and `φ` a continuous linear map with `‖f'(z) − φ‖ ≤ C` at every `z ∈ s`. Then
`‖f(y) − f(x) − φ(y − x)‖ ≤ C ‖y − x‖` for `x, y ∈ s`. -/
theorem norm_image_sub_le_of_norm_hasFDerivWithin_le' {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} {C : ℝ} {s : Set E}
    {x y : E} {f' : E → E →L[ℝ] G} {φ : E →L[ℝ] G} (hf : ∀ z ∈ s, HasFDerivWithinAt f (f' z) s z)
    (bound : ∀ z ∈ s, ‖f' z - φ‖ ≤ C) (hs : Convex ℝ s) (xs : x ∈ s) (ys : y ∈ s) :
    ‖f y - f x - φ (y - x)‖ ≤ C * ‖y - x‖ := by
  exact hs.norm_image_sub_le_of_norm_hasFDerivWithin_le' hf bound xs ys

/-- **E-VI-M8(p)** (VI.M8(p), Kleene's fixed-point theorem). Let `F` be a monotone map of a
complete lattice that commutes with the supremum of every increasing sequence. Then the least
fixed point of `F` is `sup_n F^n(⊥)`, the supremum of the iterates from the bottom. -/
theorem lfp_eq_iSup_iterate {α : Type*} [CompleteLattice α] (F : α →o α)
    (hF : ∀ x : ℕ → α, Monotone x → F (⨆ n, x n) = ⨆ n, F (x n)) :
    OrderHom.lfp F = ⨆ n, (⇑F)^[n] ⊥ := by
  exact OrderHom.lfp_eq_iSup_iterate F hF

/-- **E-VI-M8(q)** (VI.M8(q), the second Borel–Cantelli lemma). Let `A_0, A_1, …` be measurable
sets, independent under `μ`, with `Σ_n μ(A_n) = ∞`. Then the set of the points that lie in
infinitely many of the `A_n` has measure one.

Reading: independence is `iIndepSet` (mutual independence of the sets), which makes `μ` a
probability law; the set of the points in infinitely many `A_n` is `limsup A atTop`. -/
theorem measure_limsup_eq_one {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {s : ℕ → Set Ω} (hsm : ∀ n, MeasurableSet (s n)) (hs : iIndepSet s μ)
    (hs' : ∑' n, μ (s n) = ∞) : μ (limsup s atTop) = 1 := by
  exact ProbabilityTheory.measure_limsup_eq_one hsm hs hs'

/-- **E-VI-M8(r)** (VI.M8(r), Stirling's formula). `n! / (√(2n) (n/e)^n) → √π`.

Reading: the sequence is `Stirling.stirlingSeq`. -/
theorem tendsto_stirlingSeq_sqrt_pi :
    Tendsto Stirling.stirlingSeq atTop (𝓝 (Real.sqrt Real.pi)) := by
  exact Stirling.tendsto_stirlingSeq_sqrt_pi

/-- **E-VI-M8(s)** (VI.M8(s), inclusion–exclusion for a finite union). For measurable sets `s_i` of
finite measure, `i` in a finite set `t`, `μ(⋃_i s_i)` is the sum over the nonempty `u ⊆ t` of
`(-1)^{|u|+1} μ(⋂_{i ∈ u} s_i)`. -/
theorem measureReal_biUnion_eq_sum_powerset {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {t : Finset ι} {s : ι → Set X} (hs : ∀ i ∈ t, MeasurableSet (s i))
    (hf : ∀ i ∈ t, μ (s i) ≠ ∞) :
    μ.real (⋃ i ∈ t, s i) = ∑ u ∈ t.powerset with u.Nonempty,
      (-1 : ℝ) ^ (u.card + 1) * μ.real (⋂ i ∈ u, s i) := by
  exact MeasureTheory.measureReal_biUnion_eq_sum_powerset hs hf

/-- **E-VI-M8(s)** (VI.M8(s), the inclusion–exclusion inequality). For a finite measure `μ` and
measurable sets `A_i`, `i` in a finite linearly ordered set `s`,
`Σ_i μ(A_i) − Σ_{j < i} μ(A_j ∩ A_i) ≤ μ(⋃_i A_i)`. -/
theorem sum_measureReal_sub_sum_measureReal_inter_le_measureReal_biUnion {Ω ι : Type*}
    [MeasurableSpace Ω] [LinearOrder ι] (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset ι)
    {A : ι → Set Ω} (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    ∑ i ∈ s, μ.real (A i) - ∑ i ∈ s, ∑ j ∈ s with j < i, μ.real (A j ∩ A i)
      ≤ μ.real (⋃ i ∈ s, A i) := by
  exact MeasureTheory.sum_measureReal_sub_sum_measureReal_inter_le_measureReal_biUnion μ s hA

/-- **E-VI-M8(t)** (VI.M8(t), Riesz's subsequence theorem). If the functions `f_n`, with values in a
metric space, converge to `g` in measure, a subsequence converges to `g` almost everywhere.

Reading: the distance may take the value `∞` and may vanish at different points. -/
theorem exists_seq_tendsto_ae {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [PseudoEMetricSpace E] {f : ℕ → α → E} {g : α → E} (hfg : TendstoInMeasure μ f atTop g) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ, Tendsto (fun i => f (ns i) x) atTop (𝓝 (g x)) := by
  exact TendstoInMeasure.exists_seq_tendsto_ae hfg

/-- **E-VI-M8(u)** (VI.M8(u), a power series is analytic inside its radius of convergence). Let
`a_n ≥ 0` be real, let `Σ_n a_n x₁^n` converge, and let `|x₀| < x₁`. Then `x ↦ Σ_n a_n x^n` is
analytic at `x₀`. -/
theorem analyticAt_tsum_pow_mul {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {x₀ x₁ : ℝ}
    (hs : Summable fun n => x₁ ^ n * a n) (hx : |x₀| < x₁) :
    AnalyticAt ℝ (fun x => ∑' n, x ^ n * a n) x₀ := by
  exact RealAlgebraicFunction.analyticAt_tsum_pow_mul ha hs hx

/-- **E-VI-M8(v)** (VI.M8(v), Farkas's lemma). Let `f` and `b_i`, `i` in a finite set, be linear
forms on a vector space over an ordered field, with `f(x) ≥ 0` at every `x` at which every
`b_i(x) ≥ 0`. Then `f = Σ_i z_i b_i` with numbers `z_i ≥ 0`. -/
theorem exists_nonneg_eq_sum_of_forall_nonneg {𝕜 E ι : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [Fintype ι] (b : ι → E →ₗ[𝕜] 𝕜)
    (f : E →ₗ[𝕜] 𝕜) (h : ∀ x, (∀ i, 0 ≤ b i x) → 0 ≤ f x) :
    ∃ z : ι → 𝕜, (∀ i, 0 ≤ z i) ∧ ∀ x, f x = ∑ i, z i * b i x := by
  exact LinearMap.exists_nonneg_eq_sum_of_forall_nonneg b f h

/-- **E-VI-M8(w)** (VI.M8(w), Tychonoff's theorem). A product of compact sets, over any index set,
is compact in the product topology. -/
theorem isCompact_univ_pi {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {s : ∀ i, Set (X i)} (h : ∀ i, IsCompact (s i)) : IsCompact (Set.univ.pi s) := by
  exact _root_.isCompact_univ_pi h

end TextbookTheorems

end PricedGrammars.Book.ChapterVI

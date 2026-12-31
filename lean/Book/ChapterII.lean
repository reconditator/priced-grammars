/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars

/-!
# Statements — Chapter II: Measurement

This file states, as one Lean theorem per clause, the results labelled II.1, … of *Stochastic
Context-Free Grammars and the Harmonic Mean*. Each theorem's docstring opens with its label and the
statement. Each theorem is proved by `exact` with a term that names declarations of the library
`PricedGrammars`, so the theorem is the library's result assembled into the statement. Each
theorem's name says what the theorem proves, in the library's words; where the theorem restates one
theorem of the library it carries that theorem's name, with a word added where the bare name would
mislead or would repeat another statement's name. A statement about a witness grammar has a name
that begins `witness_` and names the grammar. The docstring head carries a key, such as E-II-1, and
a label, II.1, by which these docstrings cite the statement; the printed book numbers its results by
their place in its chapters. Two paragraphs recur in the docstrings. `Reading:` says how the binders
encode the sentence: which Lean object each symbol is, and how a quantifier or hypothesis is
carried. `Widened:` says where the theorem is more general than its clause in the chapter's usual
setting: a hypothesis it does not use, a wider range, or a fact it adds; the clause in that setting
follows. A name in backticks beside a hypothesis that is not read, such as `hprod`, is only a name
for it; the theorem has no such binder. The clause is the statement a label names; words in
quotation marks after a label, or set beside the clause, are the wording the theorem formalises.
Other labels name other things: `W-II.6` a witness grammar of II.6, `II.M1` a theorem of the
supporting mathematics, `II.D13` or `I.D8` a definition (listed under `Modeling decisions`), and
`II.20(c)′`, with a prime, a supplement to II.20(c). A label of another chapter, such as I.21, is
stated in that chapter's file, under the key E-I-21.

## Main results

* `solvedCharge_eq_statMean_charge`, `hasSum_transpose_pow_expectedVisits` (II.1, II.2): at every
  priced grammar a derivation from `R` is finite almost surely, the solved charge `Γ̄(R)` is its
  expected charge, and the visitation `v_s` is finite and is the Neumann series of the mean matrix.
* `statistic_moment_system`, `cumulantVector_partitionSource_system`,
  `one_sub_realRadius_mul_dotProduct_eq_source`, `dotProduct_variance_charge_mul_chargePerNode`
  (II.5, II.7): every moment of a statistic is finite, and the cumulants solve the nonsingular
  systems `(I − M) cum_k = b_k`.
* `witness_pathRule_spread_lt_one`, `witness_pathRule_isPathClassFrom`,
  `witness_splitRule_spread_eq_sub_inv`, `witness_splitRule_exists_spread_gt`,
  `witness_stayRule_exists_solvedCharge_eq` (II.6): witness W-II.6: the relative spread of the size.
* `entropyLedger_eq_derivationEntropy`, `poweredSum_least_fixedPoint_poweredStep`,
  `lintegral_collisionCount_of_isDrawnRows` (II.9, II.11, II.13): the entropy ledger in pricing
  form, the powered system, and the exact collision count `𝔼[coll_N] = C(N,2)·Y_2(s)`.
* `zero_lt_censusGrowth_iff_not_isRigid`, `limsup_log_countingFunction_eq_discoveryExponent` (II.16,
  II.19): at every admissible grammar the census growth `b` is positive exactly when some cyclic
  component reachable from `s` is not rigid; at every priced grammar the counting exponent is the
  discovery exponent `β*`, and `ln U(N)/ln N → β*` almost surely.
* the clauses E-II-21(a)–(f) (II.21): the pressure in closed form at one linear rule, at one
  branching rule and at a closed set of linear rules, its bounds by the powered stay masses on a
  linear reach, and pricings of two skeletons with the same solved charges and rows and different
  pressures.
* `witness_twoWord_discoveryExponent_lt_cert` (II.24): a certificate at a finite horizon can lie
  above `β*`.
* `isSubcriticalLaw_of_isPositiveLaw_of_pathClass`,
  `witness_unreachedRuleGrammar_not_isSubcriticalLaw` (II.26): the path class is safe.
* `integral_pathStat_piece_eq_solvedCharge` (II.27): at every cut pricing, the solved charge of the
  cut pricing at a rule is the mean of the accumulated cut charge over the piece of a derivation
  that the cut prices.
* `treeDivergence_eq_sum_treeLawVisitation_rowKL`, `cross_reading_output`,
  `indepFun_selectedChild_cond_of_isProperLaw` (II.28, II.30, II.32): the divergence between two
  pricing outputs is the visit-weighted sum of the row divergences; one law is read in a second
  charge by one solve; siblings are independent under every proper law.
* `expected_siblingMutualInfo_empiricalMeasure_pos_iff`, `expected_plugIn_mutualInfo_pos_iff`
  (II.32, the plug-in value on a finite corpus): the expected mutual information of the empirical
  law of `n ≥ 2` independent draws of two independent variables, siblings among them, is positive
  exactly when neither is almost surely constant.
* `isSubcriticalLaw_of_realRadius_selectionMatrix_lt_one` (II.31(c)): a proper strictly positive
  law whose choice matrices have radius below one is subcritical.
* `witness_selfLoop_poweredSum_zero_eq_top`, `witness_twoWord_escortRows_eq_rowwise`,
  `witness_twoWord_geometricMixtureRows_face` (II.38, II.39(c)): the order zero on a self-loop, an
  escort that is renormalised rule by rule, and a mask mixture that no share vector prices.
* `maxEntropy_existsUnique`, `prob_escortRows_eq_rpow_div_poweredSum`,
  `prob_geometricMixtureRows_eq_geometricMixtureLaw` (II.37–II.39): the maximum-entropy law at a
  target expected charge, the escort and the geometric mixture are pricings within their stated
  ranges.
* `witness_crossedLoops_maxEntropy_eq_zero`, `witness_crossedLoops_two_laws_maxEntropy` (II.37(f),
  witnesses): among proper laws of one spectral radius a law of greatest entropy can have a zero,
  and there can be two of them.
* `exists_isLeast_and_isLUB_entropyPerChargeRates`,
  `existsUnique_chargeCensus_eq_one_or_wall_le_one`, `not_wall_le_one_of_chargeCensus_eq_one`,
  `tsum_negMulLog_le_mul_of_chargeCensus_eq_one`,
  `neg_log_prob_maxEntropyRows_of_chargeCensus_eq_one`, `tsum_negMulLog_lt_mul_of_wall_le_one`,
  `tendsto_maxEntropy_rate_nhdsGT`, `witness_stayRule_mem_entropyPerChargeRates`,
  `witness_stayRule_not_mem_entropyPerChargeRates` (II.37(g), the best rate of entropy per unit of
  charge): at an admissible grammar the best rate of entropy per unit of expected charge is the
  least point at which the charge census is at most one; it is attained by the maximum-entropy law
  where the census reaches one above its abscissa of convergence, and otherwise is only approached,
  with a witness of each.
* `uses_eq_visits_mul`, `lawVisitation_tsum_prob_mul_pathStat` (II.42, II.43): the visitation
  identity holds at every proper law from which a derivation finishes with probability one.
* `unrank_bijection_rank_recursion`, `probRank_bijection`,
  `derivationMeasure_forall_notMem_uses_eq_keptProb` (II.48–II.50): ranking and unranking enumerate
  the derivations of each length; the derivations that avoid a finite set of productions have an
  exact mass, the tree total of the rows with those productions left out.
* `lintegral_tsum_node_charge`, `chargePointedLaw_singleton_eq_div_solvedCharge` (II.51, II.52): the
  charge-pointed derivations from `s` have total mass `Γ̄(s)`, and normalised they form the
  charge-pointed law.
* `interior_natDomain_eq_safe` (II.53): on a productive skeleton preconditioned at `s`, a
  table of the natural domain lies in its interior exactly when the law it names is subcritical, and
  every safe law is named by an interior table.
* `lawExponent_map_le_discoveryExponent_poweredSum`, `prod_setOf_comp_eq_tsum_fiber_mul`,
  `collisionProbability_le_tsum_fiber_mul` (II.54): mapping derivations to images never raises the
  discovery exponent.
* the clauses E-II-54(f) (II.54): where few derivations of large probability share an image, so in
  particular where words have polynomially many parses, the image exponent is the discovery exponent
  and the limits of discovery hold for the images.
* the clauses E-II-57(a)–(c) (II.57): the share at a share scale is the root choice of
  a unit of discounted charge (laws that finish) and of a charge-pointed derivation of the thinned
  law (every law); its ends at infinity and at the spectral radius.
* the clauses E-II-58(a)–(c)(ii) (II.58): the move from every strictly positive law
  to the safe target named for it — shares at the target's expected charges, the move per
  production, the excess per rule and the divergence ledger — with its witnesses.
* the clauses E-II-59(a)–(d) (II.59): a strictly positive critical law has pressure zero at one,
  critical exponent one and a positive left entropy; the size tilt adds a linear term to the
  pressure; the left entropy is positive at every safe law whose normaliser is finite at the wall.
* the clauses E-II-60(a)–(f) (II.60): the bottleneck charge is the greatest solution of its
  minimax system; it brackets the solved charge up to a factor reading the skeleton and the
  shares only; the row bound; the steep limit against maximum entropy.
* `flowRows_realRadius_eq_one`, `bijOn_flowRows` (II.61(e), flow tables): the rows of a flow table
  have a mean matrix of spectral radius one, and where every rule reaches every rule, the strictly
  positive flow tables are in bijection with the proper strictly positive laws of radius one.
* `witness_branchOrHalt_chargedLfp`, `witness_branchOrHalt_energy`,
  `witness_branchOrHalt_extinctionVector`, `witness_branchOrHalt_tsum_prob_mul_bill`,
  `witness_branchOrHalt_tsum_prob_mul_bill_lt_solvedCharge`, `witness_hub_extinctionVector_eq_one`,
  `witness_hub_energy_eq_top` (II.63, witnesses): on one grammar the finished derivations pay less
  than the solved charge, and on another the energy is infinite although every derivation finishes.
* `forall_bill_eq_iff_eq_pricingOutput`, `bill_pricingOutput_chargedLfp`, `treeBill_pricingOutput`,
  `lintegral_treeBill`, `tsum_prob_mul_bill_le_energy`, `energy_eq_tsum_prob_mul_bill`,
  `energy_eq_tsum_prob_mul_bill_iff` (II.63(a), (b), the bill and the energy): on the rules a start
  reaches the pricing output is the one proper law that bills every derivation alike, at the solved
  charge, and the energy of a proper law is the expected bill of its trees, finished or not; a
  finite energy is the sum over the finished derivations exactly when finishing has probability one.
* `energy_eq_add_energyGap`, `conductance_eq_add_conductanceGap`,
  `conductance_eq_inv_chargedLfp_iff`, `forall_conductance_eq_inv_chargedLfp_iff`,
  `energy_mul_conductance_eq_one_iff` (II.63(c), (d), energy and conductance): the energy of a law
  is the solved charge plus a gap and the conductance of a policy its reciprocal plus a gap, the
  solved policy being the only optimal one, and both optima hold at once exactly at the pricing
  output and the solved policy.
* `solved_mul_prodAlong_mul_chance`, `tsum_planChance_mul_eq_inv`, `tsum_planMass_of_isPositiveLaw`,
  `energy_eq_tsum_stoppedPath`, `conductance_eq_tsum_stoppedPath`,
  `energy_eq_mul_one_add_tsum_chiSq`, `conductance_eq_mul_one_add_tsum_chiSq` (II.63(e), (f),
  stopped paths): every plan of descent stops and reads the same solved charge, the energy and the
  conductance are sums over stopped paths, and they are the solved charge and its reciprocal, each
  times one plus a chi-squared divergence of laws on these paths.
* `pathPrice_solved`, `hasSum_pathMass_mul_log_pathPrice_policy`,
  `hasSum_pathMass_mul_log_pathPrice_law`, `tsum_log_pathPrice_policy_le`,
  `log_le_tsum_log_pathPrice_law`, `tsum_log_pathPrice_policy_eq_iff`,
  `tsum_log_pathPrice_law_eq_iff`, `tsum_log_pathPrice_law_le_log_energy` (II.63(g), the price of a
  stopped path): under the pricing output and the solved policy every stopped path has the price of
  the solved charge, a change of policy lowers and a change of law raises the expected logarithm of
  the price by expected relative entropies, with the equality cases.
* `tendsto_exchangeRate_of_critical_class_heightOne`,
  `tendsto_entropyRatePerCharge_of_critical_class_heightOne`,
  `exists_isLeftPerronVector_of_critical_class`, `exists_eq_mul_of_critical_class_heightOne`,
  `tendsto_discountedExpectedCharge_div_of_last_class`,
  `witness_chainedClasses_tendsto_exchangeRate` (II.64(a), one critical class of height one): where
  every critical class within reach leads to one critical class, the exchange rate and the entropy
  per unit of expected charge have limits at the wall read from its left Perron vector.
* `setOf_tendsto_exchangeRate_eq_Icc`, `setOf_tendsto_entropyRatePerCharge_eq_Icc`,
  `witness_pathDependentWall_exists_tendsto_exchangeRate` (II.64(b), several critical components):
  the limits of the exchange rate and of the entropy rate along safe laws that tend to the law are
  exactly the closed interval spanned by the critical components of height one.
* `witness_refOrStop_isSubcriticalLaw_scaledLaw`, `witness_refOrStop_strictAntiOn_logDiversity`
  (II.65, the pricing output at a share scale): on a witness the pricing output at every share scale
  is proper and subcritical, and on share scales from one half up the entropy falls as the scale
  rises.
* the clauses E-II-100(a)–(g) with their witnesses (II.100): the largest of `N` independent
  derivations is of order `ln N` at a safe law with a cyclic component below the start, and over
  `N²` it converges in law to a Fréchet law at a critical law in which no critical class reaches
  another.
* `witness_criticalChain_criticalHeight_two`, `witness_branchBeside_sizePeriod_ne_span` (II.100,
  witnesses): a chain of two critical rules has critical height two, and a size period differs from
  a span at a law with a zero.
* `conditionedDerivPMF_apply_and_apply_of_finishes`,
  `sizeConstant_div_Gamma_pos_and_eq_sizeAmplitude`,
  `tendsto_rpow_mul_measureReal_lt_nodeCount_of_criticalHeight`,
  `tendsto_sampleMax_nodeCount_of_criticalHeight`,
  `exists_exp_moment_and_ae_prefixMax_le_of_criticalHeight_zero`,
  `sizePeriod_eq_componentReturnSpan_of_mem_class` (II.100(h), (i), any number of critical classes):
  at every proper law, on derivations conditioned on finishing, the largest of `N` sizes over
  `N^{2^k}` tends in law to a Fréchet law at critical height `k ≥ 1` and grows at most
  logarithmically at height zero, and at a law positive at every production the size period of a
  class is its span.
* `tsum_eq_one_of_tendsto_one_sub_div_rpow`, `tendsto_rpow_mul_tsum_tail`,
  `ae_tendsto_prefixMax_div_log`, `ae_tendsto_prefixMax_div_log_zero`,
  `tendsto_measureReal_sampleMax_le`, `tendsto_cdf_sampleMax_frechetMeasure`,
  `tendsto_measureReal_sampleMax_le_zero` (II.M100, II.M101): the tail of a law on `ℕ` from its
  generating function at one, and the largest of `N` independent values.
* the clauses E-II-160(a)–(d) with their witnesses (II.160): the number of distinct derivations
  among `N` draws is of order `N / √(ln N)` at a critical law in which no critical class reaches
  another, and so is the number of distinct words where a bounded number of derivations share one.
* `witness_branchPassHalt_distinctCount_yield` (II.160, the witness on words): on a witness the
  number of distinct words times `√(ln N)/N` tends to a constant, and no bound holds on the
  derivations that share a word.
* `tendsto_one_sub_chargeTransform_div_rpow`, `tendsto_rpow_mul_tail_pathStat`,
  `exists_exp_tail_pathStat` (II.161(a), (b), the total charge): given that the derivation finishes,
  one minus the transform of its total charge, over `t^{2^{−k}}`, tends to the charge constant as
  `t → 0` at critical height `k`; the tail times `x^{2^{−k}}` has a limit at `k ≥ 1`, and at height
  zero the tail is at most exponential.
* `draws_of_one_le_criticalHeight`, `tendsto_cdf_realSampleMax_pathStat`,
  `eventually_distinctCount_comp_le_conditionedDerivPMF`,
  `eventually_le_distinctCount_comp_conditionedDerivPMF` (II.161(c)–(e), draws): at positive
  critical height the largest size among `N` draws, and the largest total charge at a positive
  charge constant, have Fréchet limits, and the number of distinct draws is of order `N / (ln N)^a`;
  that of their images is at most of this order, and at least of it where boundedly many derivations
  share an image.
* the clauses E-II-M160(a)–(g) (II.M160): the number of distinct values among `N` draws at a power
  tail of the size.
* `tendsto_distinctCount_and_newValueProb_div_rareMass` (II.M161, the occupancy theorem): where the
  mass of the values of probability at most `1/x` is slowly varying, the number of distinct values
  among `N` independent draws over `N` times that mass, and the chance of a new value over it, tend
  to one.
* `evalENNReal_ne_top_of_lt_radiusENNReal`, `evalENNReal_eq_top_of_radiusENNReal_lt`,
  `fekete_bddAbove_slopes`, `fekete_exists_forall_abs_sub_le`, `convexOn_log_componentRadius`,
  `sum_mul_log_div_sum_sub_nonneg_and_eq`, `gibbs_comparison`, `sum_negMulLog_add_le_log_sum`,
  `sum_negMulLog_add_eq_log_sum_iff`,
  `exists_eq_mul_log_of_mul_add_of_tendsto_sub`,
  `measure_abs_sub_integral_ge_le_of_boundedDifferences`, `ae_tendsto_distinctCountUpto_div_nuR`,
  `spectralRadius_lt_of_entrywise_lt`, `ae_eventually_abs_sub_lt`,
  `ae_eventually_half_integral_lt` (II.M1–II.M9): the supporting
  mathematics — the
  Cauchy–Hadamard theorem in `[0, ∞]`, the limit of a superadditive function on an additively
  closed set of sizes, Kingman's theorem on a principal block, Gibbs' inequality with counts,
  on a countable set and against positive masses, completely additive functions with vanishing
  differences, McDiarmid's
  inequality, Karlin's law for the number of distinct values, the strict rise of the spectral
  radius with an entry of an irreducible matrix and the almost-sure closeness to the mean, and the
  staying above half the mean, of a sequence of square-integrable variables with positive means,
  variance at most the mean and summable Chebyshev costs
  (Chebyshev's inequality and the first Borel–Cantelli lemma at a fraction of the mean).
* `hasDerivAt_realRadius` (II.M120): the derivative of the Perron root along a curve of irreducible
  matrices.

## Modeling decisions

Each theorem's `Reading:` paragraph repeats the conventions below that it uses.

* **Skeleton and admissibility.** `{V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)`.
  Admissibility is `G.IsAdmissibleGrammar s γ`: `preconditioned` (every rule reachable
  from the start `s`), `productive`, `activeCharge` (the charge positive on every active
  production); nothing else is assumed. A measurement is stated at every rule `R` and every start
  `s` (II.D1: "a start `s` is any rule"), so the clauses it needs are carried directly:
  `hprod : G.Productive` where the statement shows it (a theorem whose
  proof does not need it says so in a `Widened:` line and carries only the binders its statement
  shows), with `activeCharge` supplied by the priced grammar itself (its charge is positive on
  every production). `preconditioned` is assumed only by a theorem whose statement shows it: through
  `G.IsAdmissibleGrammar s γ` (the II.37 statements among them), or as `hpre : G.IsPreconditioned s`
  (the II.38, II.53 and II.59 statements among them).
* **Priced grammar (II.D1, I.D8).** `P : G.PricedGrammar` — a charge `P.charge` positive on every
  production (the general charge), a share vector `P.shares` (general shares), and a nonnegative
  fixed point `P.solvedCharge` of `Φ_{γ,m}`. The symbols: `Γ̄ = P.solvedCharge`, `Γ̄(·) =
  P.prodSolvedCharge`, `P(p|R) = P.output R p` (definitionally `m_p·Γ̄(R)/(n_R·Γ̄(p))`), `M =
  P.meanMat`, `d = P.chargePerNode`; `⟨g⟩_R = G.pricedAvg P.output R g`, `Var_R`, `Cov_R` =
  `G.pricedCov`; `ū^m_R = G.shareAvg`, `Gap^m_R = G.shareGap`, `mom^m_ξ = G.shareMoment`, `L^m_ξ =
  G.shareLehmer`, `ψ^m_R = G.rowGen`, `P_min = G.leastOutput` (`G.leastCharge Q` when the statement
  is at a row assignment `Q`).
* **The derivation law (II.D2) and its readings.** Derivations from `R` are `G.Derivation R`
  (finite trees: "finite almost surely" is that the derivation measure is a probability measure);
  the law is `G.derivationMeasure Q hQ R` (junk: the zero measure off subcriticality, so every
  almost-sure or expectation clause is paired with a non-junk conjunct); `P(τ) = Derivation.prob Q`;
  `|τ| = DerivationLaw.nodeCount τ`. A statistic (II.D3) is a signed `f : G.ProdFun` and
  `X^f_R = Derivation.pathStat f`; `φ^f = statMean f`, `y^f = condStat f`, the offspring aggregate
  `br_j = offspringAggregate f j`, `cum_k = cumulantVector f k`, `b_k = partitionSource f k`,
  `d_V = varSource`, `d_C = covSource` (II.D5), `𝒯_d = visitTensor` (II.D3).
* **Visitation (II.D4) in pricing coordinates.** At a priced grammar
  `v_s = G.meanTreeLawVisitation P.charge P.shares s` (the Neumann solve of `Mᵀ` at the from-zero
  solve, which is `P.solvedCharge` there, I.10), at a cut law
  `cp.drawnMeanᵀ.neumannSolve (Pi.single s 1)`; the law reading `Skeleton.expectedVisits` is
  identified with it in `hasSum_transpose_pow_expectedVisits`. `t_s(p) = expectedUses`.
* **Entropy and powered sums (II.D6, II.D7).** `H_R = rowEntropy` (the pricing form),
  `H(·) = entropyLedger`, `H(s) = derivationEntropy`, `eff = derivationDiversity`,
  `Y_k = poweredSum`, `eff_k = renyiDiversity`, `eff_∞ = maxDiversity`,
  `Y_2 = collisionProbability`, `k_c = criticalOrder` (in `EReal`, so `−∞` is `⊥`),
  `M_β = poweredMatrix`, `ρ(·|C) = componentRadius · C`, the path class
  `Condensation.IsPathClassFrom`; `coll_N`, `N − U(N)` are `Draws.collisionCount`,
  `Draws.repeats`, `U(N)` is `Occupancy.distinctCount`.
* **Census and pressure (II.D8, II.D10, II.D11).** `S_n(β) = strataSum`, `|Der_n(s)| = census`,
  `𝒫 = pressure` (in `EReal`) with its real reading `realPressure` (junk `0` at `⊥`),
  `b = censusGrowth`, `r = sizeDecayRate`, `β* = discoveryExponent`, `ν = countingFunction`,
  `h = tangentIntercept`, `h_− = leftTangentIntercept`, `λ(1) = leftSlopeAtOne`,
  `λ(β*) = slopeAtExponent`, `𝒫′_± = ConvexPressure.rightDeriv`, `ConvexPressure.leftDeriv`;
  (CR), (CReg), (RV) are `CensusRegularBelow`, `CountingRegular`, `CountingRegularlyVarying`; the
  grid and its certificate are `WideningGrid`, `WideningGrid.flooredCertExponent` (II.D11 reads
  the largest positive qualifying value, else zero; the unfloored `WideningGrid.certExponent` can
  be negative and is not that object).
* **Cut pricings and their cut laws (II.D13; the standing clause).** `cp : G.CutPricing` is a priced
  grammar of `Condensation.cutGraph G`; its cut triple is `(cp.shares, cp.solvedCharge,
  cp.prodSolvedCharge)` read on the cut skeleton, its drawn rows on `G` are `cp.drawnRows` (=
  `cp.output`), the mean matrix on `G` is `cp.drawnMean`. A drawn law, a law the program draws, is
  the law of a pricing output or the cut law of a cut pricing. The standing clause says which
  statements about a priced grammar hold at a cut law as well: under (i), the statements about the
  law itself and the row identities read at the cut triple hold as they stand; under (ii), the
  statements about expected accumulated charges on `G` hold after the re-chart, that is at the
  shares and solved charges that price the drawn rows on `G`. So a statement is carried at the cut
  law in one of three ways: a clause under (i) in a theorem of its own, whose name says `drawn`; a
  clause under (ii) through the re-chart, which is `integral_pathStat_piece_eq_solvedCharge`(b); or
  a statement stated once at every drawn row assignment (below). A theorem stated at
  `P : G.PricedGrammar` whose docstring names none of these routes
  (`output_eq_shares_mul_rpow_neg_one_div_sum` is one) is claimed at priced grammars only.
  Statements purely about the law are stated once, at every row assignment `Q` with
  `IsDrawnRows G Q` (a pricing output or drawn rows); `hQp : G.IsProperLaw Q` is then a typing
  argument of the derivation measure, implied by `IsDrawnRows` (the library's
  `PricedGrammar.output_isProperLaw`), not a restriction.
* **Draws.** `N` i.i.d. draws from `s` are the first `N` coordinates of
  `Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQ s)` (the library's
  `ProbabilityTheory.Occupancy.prefixSample`, `distinctCountUpto`, `Occupancy.distinctCount`).
* **Junk values.** Where an object of the library has a junk value (a default value where its
  defining series or limit does not exist: Neumann solves, matrix inverses, `realPressure` at `⊥`),
  the theorem adds the conjunct that excludes it (`HasSum`, `IsUnit`, `Integrable`,
  `IsProbabilityMeasure`) or the hypothesis the clause carries (a real pressure where `𝒫′` is read).
* **Unclaimed cases** assert nothing: a case that is not claimed is named as such in a docstring,
  after what the theorem beside it proves.
* **Witnesses** are concrete skeletons with their charges, such as `stayGrammar` and `fiveRule`,
  built only from the `Skeleton` constructor, or witnesses of the library.
* **Two pricings on one skeleton (II.D14).** `P`, `Q` are row assignments (`IsDrawnRows`; the
  mask case of `P` is `IsMaskPricingRows` or its unpacked hypotheses: a kept set `A` passing the
  gate at `s`, the library's `G.maskLaw γ A m'` on the rules the start reaches in `G_A`); a pricing
  triple is `IsDrawnTriple G Q m Γ w`. `s_P = Derivation.codeLength P`, `code = codeStat P`,
  `lr = logRatioStat P Q`, the shift `X^{lr} = pathStat (logRatioStat P Q)`,
  `KL_R = VisitKL.rowKL G P Q R`, `KL_s = VisitKL.treeDivergence G s P Q` (averaged law first),
  `Z^{(α)} = twoLawPoweredSum P Q α` with operator `twoLawPoweredStep` and iterates
  `twoLawPoweredIter`, `D_α = renyiDivergence P Q α s` (`EReal`), `α_c = twoLawDivergenceOrder`,
  `v^P_s = treeLawVisitation P s` (Neumann solve, paired with its `HasSum`).
* **The cross-reading (II.D15).** `Γ̄^{γ′}_Q = expectedCharge B Q`,
  `Γ̄^{γ′}_Q(·) = prodChargeAtExpected B Q`, `m_{γ→γ′} = chartInv B Q`, `m_{γ→γ′}|_R/n_R` =
  `workShare B Q` at `R`, `res_R = agreementResidual B Q R`, `res_s = agreementResidualFrom B Q s`;
  `Γ̄_{γ,m} = chargedLfp γ m`, the pricing output at `(γ, m)` is `chart γ m`.
* **Power means and Rényi entropies of a row (II.D16).** `pm^m_{−α}(R) = sharePowerMean m w α R`,
  `H_α = rowRenyiEntropy Q α` (`H_1` the Shannon entropy `DerivationLaw.ruleEntropy`),
  `H_∞ = rowMinEntropy Q`.
* **The other definitions the labels name.** Of Chapter I: I.D8 a priced grammar; I.D11 the expected
  charge of a given law; I.D12 the chart; I.D13 a mask and its shares; I.D18 the derivation sets and
  their sizes; I.D19 the tree system and the tree totals of a coefficient table; I.D20 the tree
  Jacobian; I.D21 a weight table and the law it names; I.D22 to I.D24 the share scale, the chart at
  it, and the thinned skeleton and law; I.D25 the Perron vectors and the size-biased production law.
  Of this chapter: II.D9 a rigid component; II.D12 the component pressure, the completed returns,
  the span, the occupied residues and the dominant components; II.D17 the candidate charge and the
  inference region; II.D18 the mutual information of siblings; II.D19 the census graded by charge,
  the entropy rate per unit charge and the exchange rate; II.D20 the charge census at order zero and
  the maximum-entropy law; II.D21 the geometric mixture; II.D22 the cross collision system; II.D24
  the canonical order with rank and unrank; II.D26 the bottleneck charge.
* **The pricing of II.63.** The statements that hold at any nonnegative fixed point of the pricing
  map take `Γ` with `G.IsNonnegFixedPoint γ m Γ`. `Φ` is `G.chargedPhiAtShares γ m`, `γ_x(p)` the
  charge of `p` plus the values at `x` of its references (`G.prodCharge`), `P` the pricing output
  and `θ*` the solved policy; along a stopped path a product `Π` runs over the productions it
  applies, and `Πθ` over the choices of the policy `θ`. The energy, the conductance, their gaps and
  the bill of a tree live in `ℝ≥0∞`, real quantities being compared through `ENNReal.ofReal`. The
  reach of a rule is what it reaches through references, whatever their probability (`G.Reach`,
  `Condensation.Refs`); where a rule reaches another through productions of positive probability,
  the statement says so. A law that is not a pricing output occurs only in a comparison with one.
* **Laws that may not finish (II.100(h), (i), II.161).** `Q` is any proper law and `q_R` is
  `G.extinctionVector Q R`; for `q_R > 0` the law `Q_R` conditioned on finishing is
  `G.conditionedDerivPMF Q hQ R hR`. The `N` independent derivations are a point of the `N`-fold
  product of that law, the largest size being `sampleMax nodeCount N ω`, and the almost sure
  statement is on the infinite product, with `prefixMax`. The critical height is
  `G.criticalHeight Q R`, `c^size_R` is `G.sizeConstant Q hQ R`, `2^{−k}` is written
  `((2 : ℝ) ^ k)⁻¹` and `κ^size_R = c^size_R / Γ(1 − 2^{−k})`. `c^γ` is the charge constant, and a
  charge is nonnegative unless a statement says otherwise.

## Scope

This file proves nothing new: every theorem is `exact` of a term over the library. The claim of each
theorem is its type; a `Reading:` paragraph explains how the type encodes the sentence and adds
nothing to it. Besides the theorems, the file defines the witness grammars it names, with their
charges and rows, and a few predicates and abbreviations of library objects (`IsDrawnTriple`,
`IsMaskPricingRows`, …); the facts about the witnesses are proved in the library, much of it under
`PricedGrammars/Witness/`. A case that is not claimed, or a question that is open, is not stated;
where a docstring names one beside a theorem, nothing is claimed for it. The statements read
derivations, not strings. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal BigOperators

universe u

namespace PricedGrammars.Book.ChapterII

open PricedGrammars Skeleton

/-! ### Abbreviations of library objects, local to this file -/

/-! ### A. Expected charge and visitation -/

/-- **E-II-1** (II.1, the solved charge `Γ̄` is the expected charge). At every priced grammar
and every rule `R`: (a) the derivation from `R` is finite almost surely; (b) `𝔼[X^γ_R] = Γ̄(R)`,
finite; (c) `Γ̄` is the unique real solution of `x = d + M x` with `d(R) = ⟨γ⟩_R`, and `Γ̄ = Σ_k M^k
d`; (d) every production carries the share `P(p|R) Γ̄(p) = m_p Γ̄(R)/n_R`; (e) for every signed
statistic `f`, `𝔼[X^f_R] = Σ_k (M^k f̄)(R)` with `f̄ = ⟨f⟩`; (f) `Σ_R v_s(R) d(R) = Γ̄(s)`. The
cut-law arm is `isProbabilityMeasure_derivationMeasure_drawnRows` and
`integral_pathStat_piece_eq_solvedCharge`.

Reading: (a) is `IsProbabilityMeasure` of the derivation measure (derivations are finite trees);
"finite" in (b), (e) is integrability; `Γ̄ = Σ_k M^k d` is a `HasSum` in `V → ℝ`; `f̄(S)` is the
priced average `pricedAvg P.output S (f S)`; `v_s` is `meanTreeLawVisitation` (pricing coordinates).

Widened: productivity of `G` (`hprod`) is not read. -/
theorem solvedCharge_eq_statMean_charge {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.PricedGrammar) :
    (∀ R, IsProbabilityMeasure (P.derivationMeasure R)) ∧
    (∀ R, Integrable (fun τ : G.Derivation R => τ.pathStat P.charge) (P.derivationMeasure R) ∧
      P.statMean P.charge R = P.solvedCharge R) ∧
    (P.solvedCharge = P.chargePerNode + P.meanMat *ᵥ P.solvedCharge ∧
      (∀ x : V → ℝ, x = P.chargePerNode + P.meanMat *ᵥ x → x = P.solvedCharge) ∧
      HasSum (fun k : ℕ => (P.meanMat ^ k) *ᵥ P.chargePerNode) P.solvedCharge) ∧
    (∀ (R : V) (p : G.Production R),
      P.output R p * P.prodSolvedCharge R p = P.shares R p * P.solvedCharge R / (G.n R : ℝ)) ∧
    (∀ (f : G.ProdFun) (R : V),
      Integrable (fun τ : G.Derivation R => τ.pathStat f) (P.derivationMeasure R) ∧
      HasSum (fun k : ℕ => ((P.meanMat ^ k) *ᵥ fun S => G.pricedAvg P.output S (f S)) R)
        (P.statMean f R)) ∧
    ∀ s : V, ∑ R,
        G.meanTreeLawVisitation P.charge P.shares s R * P.chargePerNode R = P.solvedCharge s := by
  exact ⟨fun R => PricedGrammar.isProbabilityMeasure_derivationMeasure P R,
      fun R =>
      ⟨P.integrable_pathStat P.charge R,
      P.statMean_charge_eq_solvedCharge_apply R⟩,
      ⟨P.solvedCharge_eq_chargePerNode_add_meanMat_mulVec, fun x hx =>
      PricedGrammar.eq_solvedCharge_of_affine P x hx,
      P.hasSum_pow_mulVec_chargePerNode⟩, P.output_mul_prodSolvedCharge, fun f R
      => ⟨P.integrable_pathStat f R,
      P.hasSum_pow_mulVec_pricedAvg f
      R⟩, P.sum_meanTreeLawVisitation_mul_chargePerNode⟩

/-- **E-II-1, cut-law arm** (II.1 with standing clause (i)). At the cut law on `G` of every
cut pricing: (a) the derivation from `R` is finite almost surely; (d) as an identity at the cut
triple, `P^cut(p|R) Γ̄^cut(p) = m_p Γ̄^cut(R)/n_R`; (e) for every signed statistic `f`,
`𝔼[X^f_R] = Σ_k (M^k f̄)(R)` with `M` the mean matrix on `G` of the drawn rows. Clauses (b), (c),
(f) hold at the cut law only through the re-chart: `integral_pathStat_piece_eq_solvedCharge`(b); at
the cut triple only for the piece: `integral_pathStat_piece_eq_solvedCharge`(a).

Reading: as `solvedCharge_eq_statMean_charge`; the law is `derivationMeasure cp.drawnRows` on `G`
(all references of `G`).

Widened: productivity of `G` (`hprod`) is not read. -/
theorem isProbabilityMeasure_derivationMeasure_drawnRows {V : Type*} [Fintype V] [DecidableEq V] (G
    : Skeleton V)
    (cp : G.CutPricing) :
    (∀ R, IsProbabilityMeasure (G.derivationMeasure cp.drawnRows cp.output_isProperLaw R)) ∧
    (∀ (R : V) (p : G.Production R),
      cp.output R p * cp.prodSolvedCharge R p = cp.shares R p * cp.solvedCharge R
          / (G.n R : ℝ)) ∧
    ∀ (f : G.ProdFun) (R : V),
      Integrable (fun τ : G.Derivation R => τ.pathStat f)
          (G.derivationMeasure cp.drawnRows cp.output_isProperLaw R) ∧
        HasSum (fun k : ℕ => ((cp.drawnMean ^ k) *ᵥ fun S => G.pricedAvg cp.drawnRows S (f S)) R)
          (G.statMean cp.drawnRows cp.output_isProperLaw f R) := by
  exact ⟨fun R => CutPricing.isProbabilityMeasure_drawnRows cp R,
      cp.output_mul_prodSolvedCharge, fun f R => ⟨CutPricing.integrable_pathStat_drawnRows
      cp f R, CutPricing.hasSum_pow_mulVec_pricedAvg_drawnRows cp f R⟩⟩

/-- **E-II-2** (II.2, visitation is the Neumann series of the mean matrix). At every priced
grammar and start `s`: `v_s` is finite, the unique solution of `v = 𝟙_s + Mᵀ v`, equals `Σ_k (Mᵀ)^k
𝟙_s`; the iteration `v ← 𝟙_s + Mᵀ v` converges from every start; `t_s(p) = v_s(R) m_p Γ̄(R)/(n_R
Γ̄(p))`.

Reading: `v_s(R)` is the law reading `expectedVisits` (expected number of nodes labelled `R`),
"finite" is finiteness of its lower integral, and it is identified with the pricing-coordinate
`meanTreeLawVisitation`; `t_s(p)` is `expectedUses`.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem hasSum_transpose_pow_expectedVisits {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.PricedGrammar) (s : V) :
    (∀ R, ∫⁻ τ, (τ.visitCount R : ℝ≥0∞) ∂P.derivationMeasure s ≠ ⊤) ∧
    (fun R => P.expectedVisits s R) = G.meanTreeLawVisitation P.charge P.shares s ∧
    (fun R => P.expectedVisits s R) =
      (Pi.single s 1 : V → ℝ) + P.meanMatᵀ *ᵥ (fun R => P.expectedVisits s R) ∧
    (∀ x : V → ℝ, x = (Pi.single s 1 : V → ℝ) + P.meanMatᵀ *ᵥ x →
      x = fun R => P.expectedVisits s R) ∧
    HasSum (fun k : ℕ => (P.meanMatᵀ ^ k) *ᵥ (Pi.single s 1 : V → ℝ))
      (fun R => P.expectedVisits s R) ∧
    (∀ x₀ : V → ℝ,
      Tendsto (fun t : ℕ => (fun x => (Pi.single s 1 : V → ℝ) + P.meanMatᵀ *ᵥ x)^[t] x₀)
        atTop (𝓝 fun R => P.expectedVisits s R)) ∧
    ∀ (R : V) (p : G.Production R), P.expectedUses s p =
      P.expectedVisits s R * (P.shares R p * P.solvedCharge R / ((G.n R : ℝ)
          * P.prodSolvedCharge R p)) := by
  exact ⟨fun R => VisitationNeumann.lintegral_visitCount_ne_top_of_pricedGrammar G P s R,
      VisitationNeumann.expectedVisits_eq_meanTreeLawVisitation G P s,
      VisitationNeumann.expectedVisits_eq_single_add_transpose_of_pricedGrammar G P s, fun x hx =>
      VisitationNeumann.eq_expectedVisits_of_affine_of_pricedGrammar G P s x hx,
      VisitationNeumann.hasSum_transpose_pow_single_of_pricedGrammar G P s, fun x₀ =>
      VisitationNeumann.tendsto_expectedVisits_iter_of_pricedGrammar G P s x₀, fun _ p =>
      VisitationNeumann.expectedUses_eq_of_pricedGrammar G P s p⟩

/-- **E-II-2, cut-law arm** (II.2 with standing clause (i)). At the cut law on `G` of every
cut pricing and start `s`: `v_s` is finite, the unique solution of `v = 𝟙_s + Mᵀ v` (`M` on `G`),
equals `Σ_k (Mᵀ)^k 𝟙_s`; the iteration converges from every start;
`t_s(p) = v_s(R) m_p Γ̄^cut(R)/(n_R Γ̄^cut(p))` at the cut triple.

Reading: as `hasSum_transpose_pow_expectedVisits`; the tree-law visitation on `G` is the Neumann
solve of `cp.drawnMeanᵀ`.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem hasSum_transpose_pow_expectedVisits_drawnRows {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (cp : G.CutPricing) (s : V) :
    (∀ R, ∫⁻ τ, (τ.visitCount R : ℝ≥0∞)
      ∂G.derivationMeasure cp.drawnRows cp.output_isProperLaw s ≠ ⊤) ∧
    (fun R => G.expectedVisits cp.drawnRows cp.output_isProperLaw s R) =
      cp.drawnMeanᵀ.neumannSolve (Pi.single s 1) ∧
    (fun R => G.expectedVisits cp.drawnRows cp.output_isProperLaw s R) =
      (Pi.single s 1 : V → ℝ) +
        cp.drawnMeanᵀ *ᵥ (fun R => G.expectedVisits cp.drawnRows cp.output_isProperLaw s R) ∧
    (∀ x : V → ℝ, x = (Pi.single s 1 : V → ℝ) + cp.drawnMeanᵀ *ᵥ x →
      x = fun R => G.expectedVisits cp.drawnRows cp.output_isProperLaw s R) ∧
    HasSum (fun k : ℕ => (cp.drawnMeanᵀ ^ k) *ᵥ (Pi.single s 1 : V → ℝ))
      (fun R => G.expectedVisits cp.drawnRows cp.output_isProperLaw s R) ∧
    (∀ x₀ : V → ℝ,
      Tendsto (fun t : ℕ => (fun x => (Pi.single s 1 : V → ℝ) + cp.drawnMeanᵀ *ᵥ x)^[t] x₀)
        atTop (𝓝 fun R => G.expectedVisits cp.drawnRows cp.output_isProperLaw s R)) ∧
    ∀ (R : V) (p : G.Production R), G.expectedUses cp.drawnRows cp.output_isProperLaw s p =
      G.expectedVisits cp.drawnRows cp.output_isProperLaw s R *
        (cp.shares R p * cp.solvedCharge R / ((G.n R : ℝ) * cp.prodSolvedCharge R p)) := by
  exact ⟨fun R => VisitationNeumann.lintegral_visitCount_ne_top_of_cutPricing G cp s R,
      VisitationNeumann.expectedVisits_eq_neumannSolve_of_cutPricing G cp s,
      VisitationNeumann.expectedVisits_eq_single_add_transpose_of_cutPricing G cp s,
      fun x hx
      => VisitationNeumann.eq_expectedVisits_of_affine_of_cutPricing G cp s x hx,
      VisitationNeumann.hasSum_transpose_pow_single_of_cutPricing G cp s, fun x₀ =>
      VisitationNeumann.tendsto_expectedVisits_iter_of_cutPricing G cp s x₀, fun _ p =>
      VisitationNeumann.expectedUses_eq_of_cutPricing G cp s p⟩

/-- **E-II-3** (II.3, exponential moment of the size).
At every priced grammar (and every cut law) there is `t > 0` with `𝔼[e^{t|τ_R|}] < ∞` at
every rule; hence every moment of `X^f_R` is finite for every statistic. The supremum of such `t`
is the size decay rate `r` of II.15(c).

Reading: `|τ| = DerivationLaw.nodeCount τ` (the number of production applications); the
exponential moment is the lower integral, so "< ∞" is `≠ ⊤` and no integrability has to be assumed;
"every moment of `X^f_R` is finite" is integrability of every natural power of `pathStat f`; the
supremum of the admissible `t > 0` is taken in `EReal` and `r` is the library's `sizeDecayRate` from
`s` (`IsLUB` determines its value, which is `⊤` when no cyclic component is reachable from `s`).

Widened: productivity of `G` (`hprod`) is not read. -/
theorem exists_exponential_moment_nodeCount {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) :
    (∃ t : ℝ, 0 < t ∧ ∀ R : V,
      ∫⁻ τ : G.Derivation R,
          ENNReal.ofReal (Real.exp (t * (DerivationLaw.nodeCount τ : ℝ)))
          ∂G.derivationMeasure Q hQp R ≠ ⊤) ∧
    (∀ (f : G.ProdFun) (R : V) (j : ℕ),
      Integrable (fun τ : G.Derivation R => τ.pathStat f ^ j) (G.derivationMeasure Q hQp R)) ∧
    ∀ s : V, IsLUB ((fun t : ℝ => (t : EReal)) ''
        {t : ℝ | 0 < t ∧ ∫⁻ τ : G.Derivation s,
            ENNReal.ofReal (Real.exp (t * (DerivationLaw.nodeCount τ : ℝ)))
            ∂G.derivationMeasure Q hQp s ≠ ⊤})
      (G.sizeDecayRate Q s) := by
  exact ⟨exists_pos_lintegral_exp_nodeCount_ne_top_of_isDrawnRows hQ hQp, fun f R j =>
      integrable_pow_pathStat_of_isDrawnRows hQ hQp f R j, fun s =>
      isLUB_sizeDecayRate_of_isDrawnRows hQ hQp s⟩

/-- **E-II-4** (II.4, fringe decomposition). At
every priced grammar (and every cut law), for nonnegative measurable `χ_S` on `Der(S)` with `χ̄(S)
:= 𝔼[χ_S]`:
`𝔼[Σ_{u∈τ_s, R_u = S} χ_S((τ_s)_u)] = v_s(S) χ̄(S)` in `[0,∞]`. The node set must be chosen by
ancestry: `witness_stayGrammar_fringeAncestry` (W-II.4).

Reading: the sum over the `S`-nodes of `τ` of `χ_S` at the subtree hanging from the node is the
library's `DerivationLaw.derivFringeTotal χ S`; both sides are lower integrals in `[0,∞]`, so no
finiteness is assumed; `v_s(S)` is the law reading `expectedVisits` (identified with the tree-law
visitation in `hasSum_transpose_pow_expectedVisits`).

Widened: measurability of `χ_S` is not assumed; `χ` is any family of `[0, ∞]`-valued functions. -/
theorem lintegral_derivFringeTotal_eq_expectedVisits_mul {V : Type*} [Fintype V] [DecidableEq V] (G
    : Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) (χ : ∀ T : V, G.Derivation T → ℝ≥0∞) (s S : V) :
    ∫⁻ τ : G.Derivation s, DerivationLaw.derivFringeTotal χ S τ
        ∂G.derivationMeasure Q hQp s =
      ENNReal.ofReal (G.expectedVisits Q hQp s S) *
        ∫⁻ σ : G.Derivation S, χ S σ ∂G.derivationMeasure Q hQp S := by
  exact lintegral_derivFringeTotal_eq_ofReal_mul hQp
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) χ s S

/-- **W-II.4** (the skeleton of the witness of E-II-4): one rule `S`, `S → a⟨S⟩ | ε` (production
`true` the stay, `false` the exit). -/
def stayGrammar : Skeleton Unit where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if p then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The shares of W-II.4**: `(3/2, 1/2)` on `S → a⟨S⟩ | ε`. -/
noncomputable def stayGrammarShares : stayGrammar.ProdFun :=
  fun (_ : Unit) (p : Bool) => if p then 3 / 2 else 1 / 2

/-- **E-II-4, witness W-II.4** (II.4: the node set must be chosen by ancestry). On
`S → a⟨S⟩ | ε` at the unit charge and shares `(3/2, 1/2)` (pricing output `(1/2, 1/2)`, `Γ̄ = 2`):
over the `S`-nodes whose subtree has at least two applications, the expected total subtree size is
`3`, while the expected count of those nodes (`1`) times the expected derivation size (`2`) is `2`.

Reading: the priced grammar exists and the values hold at every priced grammar with that charge
and those shares; "subtree has at least two applications" is `2 ≤ nodeCount` of the subtree; the
three values are lower integrals in `[0,∞]`, and the failure of the product rule is stated as the
inequality of the two sides. -/
theorem witness_stayGrammar_fringeAncestry :
    (∃ P : stayGrammar.PricedGrammar,
      P.charge = stayGrammar.unitCharge ∧ P.shares = stayGrammarShares) ∧
    ∀ P : stayGrammar.PricedGrammar,
      P.charge = stayGrammar.unitCharge → P.shares = stayGrammarShares →
      (∀ p : Bool, P.output () p = 1 / 2) ∧ P.solvedCharge () = 2 ∧
      ∫⁻ τ : stayGrammar.Derivation (),
          DerivationLaw.derivFringeTotal
            (fun _ σ => if 2 ≤ DerivationLaw.nodeCount σ then
              (DerivationLaw.nodeCount σ : ℝ≥0∞) else 0) () τ
          ∂P.derivationMeasure () = 3 ∧
      ∫⁻ τ : stayGrammar.Derivation (),
          DerivationLaw.derivFringeTotal
            (fun _ σ => if 2 ≤ DerivationLaw.nodeCount σ then 1 else 0) () τ
          ∂P.derivationMeasure () = 1 ∧
      ∫⁻ τ : stayGrammar.Derivation (), (DerivationLaw.nodeCount τ : ℝ≥0∞)
          ∂P.derivationMeasure () = 2 := by
  exact BlockLift.fringeAncestry_witness

/-! ### B. Moments and cumulants -/

/-- **E-II-5** (II.5, moment semantics). At every priced grammar, for every pair of real
(signed) statistics `f`, `f′`: every moment of `X^f_R` is finite; `φ^f` is the unique solution of `φ
= f̄ + Mφ`, `f̄(R) := ⟨f⟩_R`; `σ² := Var(X^f_·) = (I − M)^{-1} d_V`; `Cov(X^f_·, X^{f′}_·) = (I −
M)^{-1} d_C`; read from a start, `σ²(s) = Σ_R v_s(R) d_V(R)`.

Reading: "every moment finite" is integrability of every natural power; `φ^f = P.statMean f`;
`d_V`, `d_C` are the library `varSource`, `covSource` at the output and the mean vectors (II.D5);
`(I − M)^{-1}` is the matrix inverse, with its invertibility stated (non-junk).

Widened: productivity of `G` (`hprod`) is not read. -/
theorem statistic_moment_system {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.PricedGrammar) (f f' : G.ProdFun) :
    (∀ (R : V) (j : ℕ),
      Integrable (fun τ : G.Derivation R => τ.pathStat f ^ j) (P.derivationMeasure R)) ∧
    (P.statMean f = (fun R => G.pricedAvg P.output R (f R)) + P.meanMat *ᵥ P.statMean f ∧
      ∀ x : V → ℝ, x = (fun R => G.pricedAvg P.output R (f R)) + P.meanMat *ᵥ x →
        x = P.statMean f) ∧
    IsUnit (1 - P.meanMat) ∧
    (fun R => variance (fun τ : G.Derivation R => τ.pathStat f) (P.derivationMeasure R)) =
      (1 - P.meanMat)⁻¹ *ᵥ G.varSource P.output f (P.statMean f) ∧
    (fun R => covariance (fun τ : G.Derivation R => τ.pathStat f)
        (fun τ : G.Derivation R => τ.pathStat f') (P.derivationMeasure R)) =
      (1 - P.meanMat)⁻¹ *ᵥ G.covSource P.output f f' (P.statMean f) (P.statMean f') ∧
    ∀ s : V, variance (fun τ : G.Derivation s => τ.pathStat f) (P.derivationMeasure s) =
      ∑ R, G.meanTreeLawVisitation P.charge P.shares s R * G.varSource P.output f (P.statMean f) R
          := by
  exact P.statistic_moment_system f f'

/-- **E-II-5, cut-law arm** (II.5 with standing clause (i)). The same moment semantics at the
cut law on `G` of every cut pricing, with `M` the mean matrix on `G` of the drawn rows and the
sources read at the drawn rows (conditional means with every reference of `G`).

Reading: as `statistic_moment_system`; visitation on `G` is the Neumann solve of `cp.drawnMeanᵀ`.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem drawn_statistic_moment_system {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (cp : G.CutPricing) (f f' : G.ProdFun) :
    (∀ (R : V) (j : ℕ), Integrable (fun τ : G.Derivation R => τ.pathStat f ^ j)
      (G.derivationMeasure cp.drawnRows cp.output_isProperLaw R)) ∧
    (G.statMean cp.drawnRows cp.output_isProperLaw f =
        (fun R => G.pricedAvg cp.drawnRows R (f R)) +
          cp.drawnMean *ᵥ G.statMean cp.drawnRows cp.output_isProperLaw f ∧
      ∀ x : V → ℝ, x = (fun R => G.pricedAvg cp.drawnRows R (f R)) + cp.drawnMean *ᵥ x →
        x = G.statMean cp.drawnRows cp.output_isProperLaw f) ∧
    IsUnit (1 - cp.drawnMean) ∧
    (fun R => variance (fun τ : G.Derivation R => τ.pathStat f)
        (G.derivationMeasure cp.drawnRows cp.output_isProperLaw R)) =
      (1 - cp.drawnMean)⁻¹ *ᵥ
        G.varSource cp.drawnRows f (G.statMean cp.drawnRows cp.output_isProperLaw f) ∧
    (fun R => covariance (fun τ : G.Derivation R => τ.pathStat f)
        (fun τ : G.Derivation R => τ.pathStat f')
        (G.derivationMeasure cp.drawnRows cp.output_isProperLaw R)) =
      (1 - cp.drawnMean)⁻¹ *ᵥ G.covSource cp.drawnRows f f'
        (G.statMean cp.drawnRows cp.output_isProperLaw f)
        (G.statMean cp.drawnRows cp.output_isProperLaw f') ∧
    ∀ s : V, variance (fun τ : G.Derivation s => τ.pathStat f)
        (G.derivationMeasure cp.drawnRows cp.output_isProperLaw s) =
      ∑ R, cp.drawnMeanᵀ.neumannSolve (Pi.single s 1) R *
        G.varSource cp.drawnRows f (G.statMean cp.drawnRows cp.output_isProperLaw f) R := by
  exact cp.drawn_statistic_moment_system f f'

/-- **E-II-6** (II.6(a)–(e), pricing-form sources at every share vector). At every priced
grammar and rule `R`, for every production function `g`: (a) `⟨Γ̄(·) g⟩_R = Γ̄(R) ū^m_R(g)`, so
`⟨Γ̄(·)⟩_R = Γ̄(R)` and `Γ̄(R) = n_R / Σ_p m_p/Γ̄(p)`; (b) `Cov_R(Γ̄(·), g) = Γ̄(R) · Gap^m_R(g)`;
(c) for the accumulated charge, `y^γ = Γ̄(·)` and `d_V(R) = Γ̄(R)(mom^m(R) − Γ̄(R)) ≥ 0`, zero
exactly when `Γ̄(·)` is constant on `R` (at `m ≡ 1`: the harmonic mean times its gap to the
arithmetic mean); (d) against a second statistic, `d_C(R) = Γ̄(R) · Gap^m_R(y^{f′})`; (e) the
variance of the accumulated charge solves `σ² = d_V + Mσ²` (the size variance at `γ ≡ 1`). Clause
(f) is `pricedCov_self_le_with_eq_iff_of_bounded`; the cut-law arm of (a), (b) is
`pricedAvg_prodSolvedCharge_mul_eq_shareAvg_drawnRows`; (c)–(e) at a cut law hold only through the
re-chart (`integral_pathStat_piece_eq_solvedCharge`(b)).

Reading: `y^f = P.condStat f` (`prodCharge` against the law mean `statMean`); `mom^m(R)` is
`shareMoment … R 1`; the `m ≡ 1` and `γ ≡ 1` parentheticals are instances of the general clause
(equal shares and the unit charge are a share vector and a positive charge), not restated.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem pricedAvg_prodSolvedCharge_mul_eq_shareAvg {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (P : G.PricedGrammar) :
    (∀ (R : V) (g : G.Production R → ℝ),
      G.pricedAvg P.output R (fun p => P.prodSolvedCharge R p * g p) =
        P.solvedCharge R * G.shareAvg P.shares R g) ∧
    (∀ R : V, G.pricedAvg P.output R (P.prodSolvedCharge R) = P.solvedCharge R ∧
      P.solvedCharge R = (G.n R : ℝ) / ∑ p : G.Production R, P.shares R p / P.prodSolvedCharge R
          p) ∧
    (∀ (R : V) (g : G.Production R → ℝ),
      G.pricedCov P.output R (P.prodSolvedCharge R) g =
        P.solvedCharge R * G.shareGap P.charge P.shares P.solvedCharge R g) ∧
    (P.condStat P.charge = P.prodSolvedCharge ∧
      ∀ R : V,
        G.varSource P.output P.charge (P.statMean P.charge) R =
            P.solvedCharge R * (G.shareMoment P.charge P.shares P.solvedCharge R 1
                - P.solvedCharge R) ∧
          0 ≤ G.varSource P.output P.charge (P.statMean P.charge) R ∧
          (G.varSource P.output P.charge (P.statMean P.charge) R = 0 ↔
            ∀ p q : G.Production R, P.prodSolvedCharge R p = P.prodSolvedCharge R q)) ∧
    (∀ (f' : G.ProdFun) (R : V),
      G.covSource P.output P.charge f' (P.statMean P.charge) (P.statMean f') R =
        P.solvedCharge R * G.shareGap P.charge P.shares P.solvedCharge R (P.condStat f' R)) ∧
    (fun R => variance (fun τ : G.Derivation R => τ.pathStat P.charge) (P.derivationMeasure R)) =
      G.varSource P.output P.charge (P.statMean P.charge) +
        P.meanMat *ᵥ
          (fun R => variance (fun τ : G.Derivation R => τ.pathStat P.charge)
            (P.derivationMeasure R)) := by
  exact ⟨fun R g => P.pricedAvg_prodSolvedCharge_mul R g,
    fun R => ⟨P.isChargedCoherent_output.expect_prodCharge R,
      (G.isShareAccounted_prodChargeFun P.charge_pos P.isShareVector
        P.isFixedPoint).harmonic R⟩,
    fun R g => P.pricedCov_prodSolvedCharge_eq_shareGap R g,
    ⟨P.condStat_charge_eq_prodSolvedCharge,
      fun R => ⟨P.varSource_charge_eq_shareMoment R,
        P.varSource_charge_nonneg R,
        P.varSource_charge_eq_zero_iff R⟩⟩,
    fun f' R => P.covSource_charge_eq_shareGap f' R,
    P.variance_pathStat_charge_system⟩

/-- **E-II-6(a), (b), cut-law arm** (II.6 with standing clause (i)). At every cut pricing and
rule `R`, at the cut triple: `⟨Γ̄^cut(·) g⟩_R = Γ̄^cut(R) ū^m_R(g)`, `⟨Γ̄^cut(·)⟩_R = Γ̄^cut(R)`,
`Γ̄^cut(R) = n_R / Σ_p m_p/Γ̄^cut(p)`, and `Cov_R(Γ̄^cut(·), g) = Γ̄^cut(R) · Gap^m_R(g)`, the
priced averages taken under the drawn rows `P^cut`.

Reading: the share gap is read on the cut skeleton (its priced average is under `cp.output`).

Widened: productivity of `G` (`hprod`) is not read. -/
theorem pricedAvg_prodSolvedCharge_mul_eq_shareAvg_drawnRows {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V)
    (cp : G.CutPricing) :
    (∀ (R : V) (g : G.Production R → ℝ),
      G.pricedAvg cp.drawnRows R (fun p => cp.prodSolvedCharge R p * g p) =
        cp.solvedCharge R * G.shareAvg cp.shares R g) ∧
    (∀ R : V, G.pricedAvg cp.drawnRows R (cp.prodSolvedCharge R) = cp.solvedCharge R ∧
      cp.solvedCharge R = (G.n R : ℝ) / ∑ p : G.Production R,
          cp.shares R p / cp.prodSolvedCharge R p) ∧
    ∀ (R : V) (g : G.Production R → ℝ),
      G.pricedCov cp.drawnRows R (cp.prodSolvedCharge R) g =
        cp.solvedCharge R
            * (Condensation.cutGraph G).shareGap cp.charge cp.shares cp.solvedCharge R g := by
  exact ⟨fun R g => cp.pricedAvg_prodSolvedCharge_mul R g,
    fun R => ⟨cp.isChargedCoherent_output.expect_prodCharge R,
      ((Condensation.cutGraph G).isShareAccounted_prodChargeFun
        cp.charge_pos cp.isShareVector
        cp.isFixedPoint).harmonic R⟩,
    fun R g => cp.pricedCov_prodSolvedCharge_eq_shareGap R g⟩

/-- **E-II-6(f)** (II.6(f), Bhatia–Davis ceiling). For any row law and `g`
with values in `[a, b]`, `Var(g) ≤ (b − 𝔼 g)(𝔼 g − a)`, with equality iff `g` is endpoint-valued on
the support. It holds as it stands at every drawn law (standing clause (i)).

Reading: a row law is the row at a rule `R` of a proper assignment `Q`; `Var`, `𝔼` are `pricedCov`,
`pricedAvg`; the support is `{p : Q R p ≠ 0}`. -/
theorem pricedCov_self_le_with_eq_iff_of_bounded {V : Type*} [Fintype V] (G : Skeleton V) (Q :
    G.ProdFun)
    (hQ : G.IsProperLaw Q) (R : V) (g : G.Production R → ℝ) (a b : ℝ)
    (hg : ∀ p, g p ∈ Set.Icc a b) :
    G.pricedCov Q R g g ≤ (b - G.pricedAvg Q R g) * (G.pricedAvg Q R g - a) ∧
    (G.pricedCov Q R g g = (b - G.pricedAvg Q R g) * (G.pricedAvg Q R g - a) ↔
      ∀ p, Q R p ≠ 0 → g p = a ∨ g p = b) := by
  exact ⟨G.pricedCov_self_le_of_bounded Q R g (hQ.1 R) (hQ.2 R)
      (fun p => (hg p).1) (fun p => (hg p).2),
    G.pricedCov_self_eq_iff_ne_zero_of_bounded Q R g (hQ.1 R) (hQ.2 R)
      (fun p => (hg p).1) (fun p => (hg p).2)⟩

/-- **E-II-7** (II.7, cumulants; where the gap regime stops). At every priced grammar, for
every `k ≥ 2`: `(I − M) cum_k = b_k`, a nonsingular system. At `k = 2, 3, 4`: `b_2 = Var_R(y)`, `b_3
= μ_3(y) + 3 Cov_R(y, br_2)`,
`b_4 = cum_4(y) + 6 cum_3(y, y, br_2) + 3 Var_R(br_2) + 4 Cov_R(y, br_3)`. For the accumulated
charge: `b_3(R) = Γ̄(R) · Gap^m_R((Γ̄(·) − Γ̄)² + 3br_2)`,
`b_4(R) = Γ̄(R) · Gap^m_R(Q_4) + 3 Var_R(br_2)` with
`Q_4 := (Γ̄(·)−Γ̄)³ − 3 Var_R(Γ̄(·))(Γ̄(·)−Γ̄) + 6(Γ̄(·)−Γ̄)(br_2 − ⟨br_2⟩_R) + 4br_3`; every source
at `k ≤ 3` is one share gap (`b_2(R) = Γ̄(R) · Gap^m_R(Γ̄(·))`); at rules whose solved charges
through the productions are equal, `b_2 = b_3 = 0`, `b_4 = 3 Var_R(br_2)`. The visit-tensor clause
is `partitionTerm_congr_of_bigBlockCount_moments`; the cut-law arm is
`cumulantVector_partitionSource_system_drawnRows`. Order five is not gap-shaped
(`partitionSource_five_eq_pricedCov_of_const`, `witness_fiveRule_fifthSource_not_shareGap`); no
`b_k` with `k ≥ 4` is (II.7′, W-II.7, `witness_fiveRule_highSource_not_shareGap`,
`cumulantSource_every_order`).

Reading: `cum_k = P.cumulantVector f k`, `b_k = P.partitionSource f k`, `y = P.condStat f`,
`br_j = P.offspringAggregate f j`; `μ_3`, `cum_4`, `cum_3(y, y, br_2)` are the row joint cumulants
(`productionCentralThird`, `rowJointCumulant`); "nonsingular" is `IsUnit (1 − M)`; the
equal-expected-charge clause is read for the accumulated charge (its `Γ̄(·)`).

Widened: productivity of `G` (`hprod`) is not read. -/
theorem cumulantVector_partitionSource_system {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (P : G.PricedGrammar) :
    IsUnit (1 - P.meanMat) ∧
    (∀ (f : G.ProdFun) (k : ℕ), 2 ≤ k →
      (1 - P.meanMat) *ᵥ P.cumulantVector f k = P.partitionSource f k) ∧
    (∀ (f : G.ProdFun) (R : V),
      P.partitionSource f 2 R = G.pricedCov P.output R (P.condStat f R) (P.condStat f R) ∧
      P.partitionSource f 3 R = G.productionCentralThird P.output R (P.condStat f R) +
        3 * G.pricedCov P.output R (P.condStat f R) (P.offspringAggregate f 2 R) ∧
      P.partitionSource f 4 R =
        G.rowJointCumulant P.output R (fun _ : Fin 4 => P.condStat f R) +
          6 * G.rowJointCumulant P.output R
            ![P.condStat f R, P.condStat f R, P.offspringAggregate f 2 R] +
          3 * G.pricedCov P.output R (P.offspringAggregate f 2 R) (P.offspringAggregate f 2 R) +
          4 * G.pricedCov P.output R (P.condStat f R) (P.offspringAggregate f 3 R)) ∧
    ∀ R : V,
      P.partitionSource P.charge 2 R =
          P.solvedCharge R
              * G.shareGap P.charge P.shares P.solvedCharge R (P.prodSolvedCharge R) ∧
      P.partitionSource P.charge 3 R =
          P.solvedCharge R * G.shareGap P.charge P.shares P.solvedCharge R (fun p =>
            (P.prodSolvedCharge R p - P.solvedCharge R) ^ 2 + 3
                * P.offspringAggregate P.charge 2 R p) ∧
      P.partitionSource P.charge 4 R =
          P.solvedCharge R * G.shareGap P.charge P.shares P.solvedCharge R (fun p =>
            (P.prodSolvedCharge R p - P.solvedCharge R) ^ 3 -
              3 * G.pricedCov P.output R (P.prodSolvedCharge R) (P.prodSolvedCharge R) *
                (P.prodSolvedCharge R p - P.solvedCharge R) +
              6 * (P.prodSolvedCharge R p - P.solvedCharge R) *
                (P.offspringAggregate P.charge 2 R p -
                  G.pricedAvg P.output R (P.offspringAggregate P.charge 2 R)) +
              4 * P.offspringAggregate P.charge 3 R p) +
            3 * G.pricedCov P.output R (P.offspringAggregate P.charge 2 R)
              (P.offspringAggregate P.charge 2 R) ∧
      ((∀ p q : G.Production R, P.prodSolvedCharge R p = P.prodSolvedCharge R q) →
        P.partitionSource P.charge 2 R = 0 ∧ P.partitionSource P.charge 3 R = 0 ∧
        P.partitionSource P.charge 4 R = 3 * G.pricedCov P.output R
          (P.offspringAggregate P.charge 2 R) (P.offspringAggregate P.charge 2 R)) := by
  exact ⟨PricedGrammar.isUnit_one_sub_meanMat P, fun f k hk =>
      PricedGrammar.one_sub_meanMat_mulVec_cumulantVector P f hk, fun f R =>
      PricedGrammar.partitionSource_eq_rowCumulants P f R, fun R =>
      PricedGrammar.partitionSource_charge_shareGap P R⟩

/-- **E-II-7, cut-law arm** (II.7 with standing clause (i)). At the cut law on `G` of every
cut pricing, for every signed statistic and every `k ≥ 2`, `(I − M) cum_k = b_k` is a nonsingular
system (`M` on `G`), with the universal forms of `b_2, b_3, b_4`. The accumulated-charge share-gap
forms hold at a cut law only through the re-chart (`integral_pathStat_piece_eq_solvedCharge`(b)).

Reading: as `cumulantVector_partitionSource_system`, at the rows `cp.drawnRows` on `G`.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem cumulantVector_partitionSource_system_drawnRows {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (cp : G.CutPricing) :
    IsUnit (1 - cp.drawnMean) ∧
    (∀ (f : G.ProdFun) (k : ℕ), 2 ≤ k →
      (1 - cp.drawnMean) *ᵥ G.cumulantVector cp.drawnRows cp.output_isProperLaw f k =
        G.partitionSource cp.drawnRows cp.output_isProperLaw f k) ∧
    ∀ (f : G.ProdFun) (R : V),
      G.partitionSource cp.drawnRows cp.output_isProperLaw f 2 R =
          G.pricedCov cp.drawnRows R (G.condStat cp.drawnRows cp.output_isProperLaw f R)
            (G.condStat cp.drawnRows cp.output_isProperLaw f R) ∧
      G.partitionSource cp.drawnRows cp.output_isProperLaw f 3 R =
          G.productionCentralThird cp.drawnRows R (G.condStat cp.drawnRows cp.output_isProperLaw f
              R) +
            3 * G.pricedCov cp.drawnRows R (G.condStat cp.drawnRows cp.output_isProperLaw f R)
              (G.offspringAggregate cp.drawnRows cp.output_isProperLaw f 2 R) ∧
      G.partitionSource cp.drawnRows cp.output_isProperLaw f 4 R =
        G.rowJointCumulant cp.drawnRows R
            (fun _ : Fin 4 => G.condStat cp.drawnRows cp.output_isProperLaw f R) +
          6 * G.rowJointCumulant cp.drawnRows R
            ![G.condStat cp.drawnRows cp.output_isProperLaw f R,
              G.condStat cp.drawnRows cp.output_isProperLaw f R,
              G.offspringAggregate cp.drawnRows cp.output_isProperLaw f 2 R] +
          3 * G.pricedCov cp.drawnRows R (G.offspringAggregate cp.drawnRows cp.output_isProperLaw f
              2 R)
            (G.offspringAggregate cp.drawnRows cp.output_isProperLaw f 2 R) +
          4 * G.pricedCov cp.drawnRows R (G.condStat cp.drawnRows cp.output_isProperLaw f R)
            (G.offspringAggregate cp.drawnRows cp.output_isProperLaw f 3 R) := by
  exact ⟨CutPricing.isUnit_one_sub_drawnMean cp, fun f k hk =>
      CutPricing.one_sub_drawnMean_mulVec_cumulantVector cp f hk, fun f R =>
      CutPricing.drawn_partitionSource_eq_rowCumulants cp f R⟩

/-- **E-II-7, the joint-moment clause** (II.7). The term of a set partition with `e` blocks of
size `≥ 2` (every term of `b_k` among them) reads the row's joint `y`/`c` moments up to order `e`
only (`𝒯_{a,d}` with `d ≤ e`, II.D3; a singleton `y`-block mixed with larger blocks needs the mixed
moments, not `𝒯_d` alone), so `k = 4` is the first order whose sources read `𝒯_2` through offspring
aggregates alone: every set partition of `{1,…,k}` has at most one block of size `≥ 2` when `k ≤ 3`,
and `{1,…,4}` has one into at least two blocks with two.

Reading: "reads the joint `y`/`c` moments up to order `e` only" is a factorisation: with the block
quantity `y` and the cumulant vectors `κ_j` held fixed and `br_j(p) = Σ_S c_p(S) κ_j(S)`, the term
under two row assignments at `R` is the same whenever the joint moments
`𝒯_{a,d}[R; S_1,…,S_d] = ⟨y^a · c(S_1)⋯c(S_d)⟩_R` agree for all `a ≤ k`, `d ≤ e` (at `a = 0`
exactly the visit tensor `𝒯_d`). Stated at every row assignment (the clause is about which row
data the term reads), hence at every drawn law.

Widened: the premise that the partition has at least two blocks (`2 ≤
π.parts.card`) is
not read, in the first and third clauses. -/
theorem partitionTerm_congr_of_bigBlockCount_moments {V : Type*} [Fintype V] (G : Skeleton V) :
    (∀ k : ℕ, k ≤ 3 → ∀ π : Finpartition (Finset.univ : Finset (Fin k)),
      bigBlockCount π ≤ 1) ∧
    (∃ π : Finpartition (Finset.univ : Finset (Fin 4)), 2 ≤ π.parts.card ∧ bigBlockCount π = 2) ∧
    ∀ (Q Q' y : G.ProdFun) (κ : ℕ → V → ℝ) (k : ℕ)
      (π : Finpartition (Finset.univ : Finset (Fin k))) (R : V),
      (∀ a : ℕ, a ≤ k → ∀ d : ℕ, d ≤ bigBlockCount π → ∀ S : Fin d → V,
        G.pricedAvg Q R (fun p => y R p ^ a * ∏ i, (G.mult R p (S i) : ℝ)) =
          G.pricedAvg Q' R (fun p => y R p ^ a * ∏ i, (G.mult R p (S i) : ℝ))) →
      G.partitionTerm Q y (fun j T p => ∑ S, (G.mult T p S : ℝ) * κ j S) π R =
        G.partitionTerm Q' y (fun j T p => ∑ S, (G.mult T p S : ℝ) * κ j S) π R := by
  exact ⟨fun k hk π => bigBlockCount_le_one hk π, exists_bigBlockCount_eq_two,
    fun Q Q' y κ _ π R h => G.partitionTerm_congr_of_pricedAvg_eq Q Q' y κ π R h⟩

/-- **E-II-7, order five at equal solved charges** (II.7). At rules whose solved charges
through the productions are equal, every share gap vanishes and `b_5 = 10·Cov_R(br_2, br_3)`: of the
set partitions of five points into at least two blocks, each one with a singleton block has a
vanishing term (the singleton reads the constant `y`), and the ten partitions into blocks of sizes
two and three each contribute `Cov_R(br_2, br_3)`.

Reading: the first conjunct is the universal form, at every proper row assignment `Q`, every block
quantity `y` constant on the productions of `R` and every family `U`
(`G.partitionSourceOf Q y U 5 R`, `br_j = U j`); it covers every signed statistic at every priced
grammar and at the cut law of every cut pricing (there `b_k` is `partitionSourceOf` at
`y = condStat f`, the offspring aggregate `br_j = offspringAggregate f j`), at every rule where that
`y` is constant. The second conjunct is that instance at the cut law of every cut pricing, stated
(standing clause (ii): at a cut law "solved charges through the productions" are the re-chart's
`Γ̄′(·) = y^{γ′}`, a block quantity; the conjunct holds at every signed statistic whose `y` is
constant on `R`, the re-chart's accumulated charge among them). The third conjunct is the
accumulated-charge reading of the clause at a priced grammar: "solved charges through the
productions equal" is `P.prodSolvedCharge R` constant on `R`; "every share gap vanishes" is
`shareGap … R g = 0` for every `g`; `b_5 = P.partitionSource P.charge 5`,
`br_j = P.offspringAggregate P.charge j`. Widened: `G.Productive` is not assumed, and the first two
conjuncts assume nothing of the skeleton. -/
theorem partitionSource_five_eq_pricedCov_of_const {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    :
    (∀ (Q y : G.ProdFun) (U : ℕ → G.ProdFun) (R : V), G.IsProperLaw Q →
      (∀ p q : G.Production R, y R p = y R q) →
      G.partitionSourceOf Q y U 5 R = 10 * G.pricedCov Q R (U 2 R) (U 3 R)) ∧
    (∀ (cp : G.CutPricing) (f : G.ProdFun) (R : V),
      (∀ p q : G.Production R, G.condStat cp.drawnRows cp.output_isProperLaw f R p =
        G.condStat cp.drawnRows cp.output_isProperLaw f R q) →
      G.partitionSource cp.drawnRows cp.output_isProperLaw f 5 R =
        10 * G.pricedCov cp.drawnRows R (G.offspringAggregate cp.drawnRows cp.output_isProperLaw f 2
            R)
          (G.offspringAggregate cp.drawnRows cp.output_isProperLaw f 3 R)) ∧
    ∀ (P : G.PricedGrammar) (R : V), (∀ p q : G.Production R,
        P.prodSolvedCharge R p = P.prodSolvedCharge R q) →
      (∀ g : G.Production R → ℝ, G.shareGap P.charge P.shares P.solvedCharge R g = 0) ∧
      P.partitionSource P.charge 5 R =
        10 * G.pricedCov P.output R (P.offspringAggregate P.charge 2 R)
          (P.offspringAggregate P.charge 3 R) := by
  exact ⟨fun Q y U R hQ hy => partitionSourceOf_five_of_const_of_isProperLaw hQ y U R hy,
      fun
      cp f R hy => CutPricing.partitionSource_five_of_const cp f R hy, fun P R hw =>
      ⟨P.shareGap_eq_zero_of_prodSolvedCharge_const R hw,
      partitionSource_charge_five_of_prodSolvedCharge_const G P R hw⟩⟩

/-- **W-II.8(a)** (the skeleton of the witnesses of E-II-8(a)): one rule with `k` terminal
productions, for a positive `k`. -/
def oneRule (k : ℕ) [NeZero k] : Skeleton Unit where
  Production _ := Fin k
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ _ := 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The charge `(1, 2, 2, 2)`** of the first witness of E-II-8(a). -/
def oneRuleThirdNegCharge : (oneRule 4).ProdFun :=
  fun (_ : Unit) (p : Fin 4) => if p = 0 then 1 else 2

/-- **The charge `(2, 1, 1, 1)`** of the second witness of E-II-8(a). -/
def oneRuleThirdPosCharge : (oneRule 4).ProdFun :=
  fun (_ : Unit) (p : Fin 4) => if p = 0 then 2 else 1

/-- **The charge `(1, 2, 2)`** of the third witness of E-II-8(a). -/
def oneRuleThirdZeroCharge : (oneRule 3).ProdFun :=
  fun (_ : Unit) (p : Fin 3) => if p = 0 then 1 else 2

/-- **W-II.8(b)–(d)** (the skeleton of the witnesses of E-II-8(b)–(d)): rules `G = 0`, `N = 1`
(both with two terminal productions), `R = 2` with `R → ⟨G⟩ | ⟨N⟩`, `R′ = 3` with
`R′ → ⟨N⟩ | ⟨G⟩`, and `R″ = 4` with `R″ → ⟨G⟩⟨N⟩ | ε` (production `true` first, `false`
second). -/
def fiveRule : Skeleton (Fin 5) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S :=
    if (R = 2 ∧ p = true ∧ S = 0) ∨ (R = 2 ∧ p = false ∧ S = 1) ∨
      (R = 3 ∧ p = true ∧ S = 1) ∨ (R = 3 ∧ p = false ∧ S = 0) ∨
      (R = 4 ∧ p = true ∧ (S = 0 ∨ S = 1)) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The charge of W-II.8(b)**: `G` at `(3, 1)`, `N` at `(2, 6/5)`, `R` at `(1, 2)`, `R′` at
`(1, 2)`, `R″` at `(1, 1)` (unused by the clause, positive as a charge must be). -/
noncomputable def fiveRuleMarginalCharge : fiveRule.ProdFun :=
  fun (R : Fin 5) (p : Bool) =>
    if R = 0 then (if p then 3 else 1)
    else if R = 1 then (if p then 2 else 6 / 5)
    else if R = 2 ∨ R = 3 then (if p then 1 else 2)
    else 1

/-- **The charge of W-II.8(c), (d)**: `G` at `(3, 1)`, `N` at `(2, 6/5)`, `R` at `(1, 1)`, `R″` at
`(1, 4)`, `R′` at `(1, 1)` (unused by the clauses, positive as a charge must be). -/
noncomputable def fiveRuleFourthCharge : fiveRule.ProdFun :=
  fun (R : Fin 5) (p : Bool) =>
    if R = 0 then (if p then 3 else 1)
    else if R = 1 then (if p then 2 else 6 / 5)
    else if R = 4 then (if p then 1 else 4)
    else 1

/-- **E-II-8** (II.8, witnesses for the cumulant sources; all are pricings at `m ≡ 1`;
witnesses to II.7's clauses). (a) *Third source
sign-indefinite:* one rule with terminal productions of charges `(1,2,2,2)`: `b_3 = −6/125`;
`(2,1,1,1)`: `b_3 = 30/343`;
`(1,2,2)`: `b_3 = 0` while `d_V = 1/4`. (b) *Not a function of the solved-charge marginal:*
rules `G` (terminal, charges `(3,1)`), `N` (terminal, `(2, 6/5)`), `R → ⟨G⟩ | ⟨N⟩` at charges
`(1,2)`, `R′ → ⟨N⟩ | ⟨G⟩` at `(1,2)`: same multiset of solved charges `{5/2, 7/2}`, same
pricing row, same `d_V = 35/144`; `b_3(R) = −343/864`, `b_3(R′) = 413/864`. (c) *Fourth source
survives equal solved charges:* `R → ⟨G⟩ | ⟨N⟩` at charges `(1,1)`: both solved charges
`5/2`, `b_4(R) = 27/100`. (d) *Visit-tensor separation at `k = 4`* (the pair with
`cum_2(G) = 3/4`, `cum_2(N) = 3/20`): `b_4` differs by `27/80` between two rules with equal mean
rows (the rule of (c) against `R″ → ⟨G⟩⟨N⟩ | ε` at charges `(1, 4)`).

Reading: each clause states the existence of the priced grammar at that charge and equal shares
(so it is not vacuous) and the values at every such priced grammar; "same multiset of solved
charges" is read as the two unordered pairs agreeing, "same pricing row" as equality of the two
rows in production order (first production with first, second with second);
`b_k = partitionSource`, `d_V = varSource`, `cum_2 = cumulantVector · 2`; "differs by `27/80`" is
the absolute value of the difference. -/
theorem witness_cumulantSource_sign_indefinite :
    ((∃ P : (oneRule 4).PricedGrammar,
        P.charge = oneRuleThirdNegCharge ∧ P.shares = (oneRule 4).equalShares) ∧
      (∀ P : (oneRule 4).PricedGrammar, P.charge = oneRuleThirdNegCharge →
        P.shares = (oneRule 4).equalShares → P.partitionSource P.charge 3 () = -(6 / 125)) ∧
      (∃ P : (oneRule 4).PricedGrammar,
        P.charge = oneRuleThirdPosCharge ∧ P.shares = (oneRule 4).equalShares) ∧
      (∀ P : (oneRule 4).PricedGrammar, P.charge = oneRuleThirdPosCharge →
        P.shares = (oneRule 4).equalShares → P.partitionSource P.charge 3 () = 30 / 343) ∧
      (∃ P : (oneRule 3).PricedGrammar,
        P.charge = oneRuleThirdZeroCharge ∧ P.shares = (oneRule 3).equalShares) ∧
      ∀ P : (oneRule 3).PricedGrammar, P.charge = oneRuleThirdZeroCharge →
        P.shares = (oneRule 3).equalShares →
        P.partitionSource P.charge 3 () = 0 ∧
          (oneRule 3).varSource P.output P.charge (P.statMean P.charge) () = 1 / 4) ∧
    ((∃ P : fiveRule.PricedGrammar,
        P.charge = fiveRuleMarginalCharge ∧ P.shares = fiveRule.equalShares) ∧
      ∀ P : fiveRule.PricedGrammar, P.charge = fiveRuleMarginalCharge →
        P.shares = fiveRule.equalShares →
        ({P.prodSolvedCharge 2 true,
            P.prodSolvedCharge 2 false} : Multiset ℝ) = {5 / 2, 7 / 2} ∧
          ({P.prodSolvedCharge 3 true,
              P.prodSolvedCharge 3 false} : Multiset ℝ) = {5 / 2, 7 / 2} ∧
          P.output 2 true = P.output 3 true ∧ P.output 2 false = P.output 3 false ∧
          fiveRule.varSource P.output P.charge (P.statMean P.charge) 2 = 35 / 144 ∧
          fiveRule.varSource P.output P.charge (P.statMean P.charge) 3 = 35 / 144 ∧
          P.partitionSource P.charge 3 2 = -(343 / 864) ∧
          P.partitionSource P.charge 3 3 = 413 / 864) ∧
    (∃ P : fiveRule.PricedGrammar,
      P.charge = fiveRuleFourthCharge ∧ P.shares = fiveRule.equalShares) ∧
    ∀ P : fiveRule.PricedGrammar, P.charge = fiveRuleFourthCharge →
      P.shares = fiveRule.equalShares →
      P.prodSolvedCharge 2 true = 5 / 2 ∧ P.prodSolvedCharge 2 false = 5 / 2 ∧
        P.partitionSource P.charge 4 2 = 27 / 100 ∧
        P.cumulantVector P.charge 2 0 = 3 / 4 ∧ P.cumulantVector P.charge 2 1 = 3 / 20 ∧
        (∀ S : Fin 5, P.meanMat 2 S = P.meanMat 4 S) ∧
        |P.partitionSource P.charge 4 2 - P.partitionSource P.charge 4 4| = 27 / 80 := by
  exact CumulantSourceWitness.cumulantSource_witnesses

/-- **E-II-8(e), witness** (II.7's order-five clause on II.8(c)'s rule; witness to II.7's
clauses). On the rule `R → ⟨G⟩ | ⟨N⟩` at charges `(1, 1)` of
`witness_cumulantSource_sign_indefinite`(c) (both solved charges `5/2`), the fifth source is `b_5(R)
= 27/25 ≠ 0`, so the source of order five is not gap-shaped: no production function `g` gives `b_5 =
Γ̄ · Gap^m(g)` at every rule (at `R` every share gap vanishes,
`partitionSource_five_eq_pricedCov_of_const`). A witness grammar.

Reading: the skeleton, charge and shares are those of `witness_cumulantSource_sign_indefinite`(c),
(d) (`fiveRule`, `fiveRuleFourthCharge`, `equalShares`), the rule `R = 2`; the clause states the
existence of the priced grammar (so it is not vacuous) and the values at every such priced grammar;
`b_5 = P.partitionSource P.charge 5` (the accumulated charge, as II.7's share-gap forms);
"gap-shaped" at `P` is written out: some `g` with
`b_5(R) = Γ̄(R) · Gap^m_R(g R)` at every rule `R`. The clause's "gap-shaped" quantifies over every
priced grammar (`g` may depend on the grammar); its failure is one priced grammar with no such `g`,
which this clause exhibits. -/
theorem witness_fiveRule_fifthSource_not_shareGap :
    (∃ P : fiveRule.PricedGrammar,
      P.charge = fiveRuleFourthCharge ∧ P.shares = fiveRule.equalShares) ∧
    ∀ P : fiveRule.PricedGrammar, P.charge = fiveRuleFourthCharge →
      P.shares = fiveRule.equalShares →
      P.partitionSource P.charge 5 2 = 27 / 25 ∧
        ¬ ∃ g : fiveRule.ProdFun, ∀ R, P.partitionSource P.charge 5 R =
          P.solvedCharge R
              * fiveRule.shareGap P.charge P.shares P.solvedCharge R (g R) := by
  exact CumulantSourceWitness.fifthSource_witness

/-- **E-II-8(e), witness: the cumulants of the two rules** (II.7, "`cum_3(G) = 3/4`,
`cum_3(N) = 3/100`"; II.8(d)). At every priced grammar of
`witness_fiveRule_fifthSource_not_shareGap`, the accumulated charge from `G` has second and third
cumulants `3/4` and `3/4`, and from `N` second and third cumulants `3/20` and `3/100`. A witness
grammar.

Reading: `G` is the rule `0` (charges `(3, 1)`), `N` the rule `1` (charges `(2, 6/5)`);
`cum_k(R) = P.cumulantVector P.charge k R`. -/
theorem witness_fiveRule_cumulantVector_two_three :
    ∀ P : fiveRule.PricedGrammar, P.charge = fiveRuleFourthCharge →
      P.shares = fiveRule.equalShares →
      P.cumulantVector P.charge 2 0 = 3 / 4 ∧ P.cumulantVector P.charge 2 1 = 3 / 20 ∧
        P.cumulantVector P.charge 3 0 = 3 / 4 ∧ P.cumulantVector P.charge 3 1 = 3 / 100 := by
  exact fun P hc hs => (CumulantSourceWitness.leaf_values P hs (fun p => by rw [hc]; rfl)
    (fun p => by rw [hc]; rfl)).2.2

/-! ### C. Entropy, diversity, powered sums, collisions -/

/-- **E-II-9** (II.9, the entropy ledger in pricing form). At every priced grammar:
(a) `H_R = ln(n_R/Γ̄(R)) + ⟨ln Γ̄(·)⟩_R − ⟨ln m⟩_R = ln n_R − ⟨ln m⟩_R − KL(P(·|R) ‖ m/n_R)`, and
`KL(P(·|R) ‖ m/n_R) = ln Γ̄(R) − ⟨ln Γ̄(·)⟩_R`; `0 ≤ H_R ≤ ln n_R`, with equality on the right
exactly when `Γ̄(p) ∝ m_p` on `R`; (b) the Shannon entropy of the law from `s` is
`H(s) = Σ_R v_s(R) H_R`, finite; (c) `H(·)` is the unique solution of `H(·) = H_· + M H(·)`, so
`eff(s) = exp(Σ_R v_s(R) H_R)`; (d) `eff(R) = e^{H_R} Π_S eff(S)^{M(R,S)}`, and conditioned on its
root applying a production `p`, the law from `R` has diversity `Π_S eff(S)^{c_p(S)}`, the product of
the diversities of the rules `p` references, once per occurrence.

Reading: `H_R` is the library's `rowEntropy`, in pricing form, and (a) also states it is the Shannon
entropy `Σ_p −P ln P` of the row (II.D6); `KL` is written as `Σ_p P(p|R) ln(P(p|R)/(m_p/n_R))`;
"finite" in (b) is summability; `H(·) = Σ M^k H_·` is a `HasSum`; `c_p(S)` is `G.mult R p S`, and
the product is `1` at a production with no reference; the conditioned law is
`ProbabilityTheory.cond` on the event "the root applies `p`", its diversity `exp Σ_τ −μ{τ} ln μ{τ}`
(a measurement).

Widened: productivity of `G` (`hprod`) is not read. -/
theorem entropyLedger_eq_derivationEntropy {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.PricedGrammar) :
    (∀ R : V,
      P.rowEntropy R = ∑ p : G.Production R, Real.negMulLog (P.output R p) ∧
      P.rowEntropy R = Real.log ((G.n R : ℝ) / P.solvedCharge R) +
          G.pricedAvg P.output R (fun p => Real.log (P.prodSolvedCharge R p)) -
          G.pricedAvg P.output R (fun p => Real.log (P.shares R p)) ∧
      P.rowEntropy R = Real.log (G.n R : ℝ) -
          G.pricedAvg P.output R (fun p => Real.log (P.shares R p)) -
          ∑ p : G.Production R, P.output R p * Real.log (P.output R p / (P.shares R p / (G.n R :
              ℝ))) ∧
      ∑ p : G.Production R, P.output R p * Real.log (P.output R p / (P.shares R p / (G.n R : ℝ))) =
          Real.log (P.solvedCharge R) - G.pricedAvg P.output R (fun p =>
              Real.log (P.prodSolvedCharge R p)) ∧
      0 ≤ P.rowEntropy R ∧ P.rowEntropy R ≤ Real.log (G.n R : ℝ) ∧
      (P.rowEntropy R = Real.log (G.n R : ℝ) ↔
        ∃ c : ℝ, ∀ p : G.Production R, P.prodSolvedCharge R p = c * P.shares R p)) ∧
    (∀ s : V, Summable (fun τ : G.Derivation s => Real.negMulLog (τ.prob P.output)) ∧
      P.derivationEntropy s = ∑ R, G.meanTreeLawVisitation P.charge P.shares s R * P.rowEntropy R) ∧
    (HasSum (fun k : ℕ => (P.meanMat ^ k) *ᵥ P.rowEntropy) P.entropyLedger ∧
      P.entropyLedger = P.rowEntropy + P.meanMat *ᵥ P.entropyLedger ∧
      (∀ x : V → ℝ, x = P.rowEntropy + P.meanMat *ᵥ x → x = P.entropyLedger) ∧
      ∀ s : V, P.entropyLedger s = P.derivationEntropy s ∧
        P.derivationDiversity s =
          Real.exp (∑ R, G.meanTreeLawVisitation P.charge P.shares s R * P.rowEntropy R)) ∧
    (∀ R : V, P.derivationDiversity R =
      Real.exp (P.rowEntropy R) * ∏ S, P.derivationDiversity S ^ P.meanMat R S) ∧
    ∀ (R : V) (p : G.Production R),
      Real.exp (∑' τ : G.Derivation R, Real.negMulLog
          ((ProbabilityTheory.cond (P.derivationMeasure R)
            {σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch}) {τ}).toReal) =
        ∏ S, P.derivationDiversity S ^ G.mult R p S := by
  exact ⟨fun R =>
      ⟨SolvedChargeEntropy.rowEntropy_eq_sum_negMulLog P R,
        SolvedChargeEntropy.rowEntropy_eq_expect P R,
        SolvedChargeEntropy.rowEntropy_eq_log_n_sub P R,
        SolvedChargeEntropy.sum_output_mul_log_ratio_eq P R,
        SolvedChargeEntropy.rowEntropy_nonneg P R,
        SolvedChargeEntropy.rowEntropy_le_log_n P R,
        SolvedChargeEntropy.rowEntropy_eq_log_n_iff P R⟩,
    fun s =>
      ⟨EntropyLedger.summable_negMulLog_prob G P.output_isProperLaw
          (P.isSubcriticalLaw_output) s,
        EntropyLedger.derivationEntropy_eq_sum_meanTreeLawVisitation_mul G P s⟩,
    ⟨EntropyLedger.hasSum_pow_mulVec_rowEntropy G P,
      EntropyLedger.entropyLedger_eq_add_mulVec G P,
      fun x hx => EntropyLedger.eq_entropyLedger_of_affine G P x hx,
      fun s =>
        ⟨EntropyLedger.entropyLedger_apply_eq_derivationEntropy G P s,
          EntropyLedger.derivationDiversity_eq_exp_sum_meanTreeLawVisitation_mul G P s⟩⟩,
    fun R => EntropyLedger.derivationDiversity_eq_exp_rowEntropy_mul_prod G P R,
    fun R p => RootConditioning.exp_tsum_negMulLog_cond_priced G P R p⟩

/-- **E-II-9, cut-law arm** (II.9 with standing clause (i)). (a) at the cut triple (row
entropy of `P^cut` in pricing form); (b)–(d) at the cut law on `G` of every cut pricing, with `M`
the mean matrix on `G`, `v_s` its tree-law visitation and `H(·) = Σ_k M^k H^cut`.

Reading: as `entropyLedger_eq_derivationEntropy`; `H^cut = cp.rowEntropy` (cut triple), `H(·)` is
the Neumann solve of `cp.drawnMean` against it, whose value is stated by `HasSum`.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem neumannSolve_rowEntropy_eq_derivationEntropy_drawnRows {V : Type*} [Fintype V] [DecidableEq
    V] (G : Skeleton V)
    (cp : G.CutPricing) :
    (∀ R : V,
      cp.rowEntropy R = ∑ p : G.Production R, Real.negMulLog (cp.output R p) ∧
      cp.rowEntropy R = Real.log ((G.n R : ℝ) / cp.solvedCharge R) +
          G.pricedAvg cp.drawnRows R (fun p => Real.log (cp.prodSolvedCharge R p)) -
          G.pricedAvg cp.drawnRows R (fun p => Real.log (cp.shares R p)) ∧
      cp.rowEntropy R = Real.log (G.n R : ℝ) -
          G.pricedAvg cp.drawnRows R (fun p => Real.log (cp.shares R p)) -
          ∑ p : G.Production R,
            cp.output R p * Real.log (cp.output R p / (cp.shares R p / (G.n R : ℝ))) ∧
      ∑ p : G.Production R, cp.output R p * Real.log (cp.output R p / (cp.shares R p / (G.n R : ℝ)))
          =
          Real.log (cp.solvedCharge R) -
            G.pricedAvg cp.drawnRows R (fun p => Real.log (cp.prodSolvedCharge R p)) ∧
      0 ≤ cp.rowEntropy R ∧ cp.rowEntropy R ≤ Real.log (G.n R : ℝ) ∧
      (cp.rowEntropy R = Real.log (G.n R : ℝ) ↔
        ∃ c : ℝ, ∀ p : G.Production R, cp.prodSolvedCharge R p = c * cp.shares R p)) ∧
    (∀ s : V, Summable (fun τ : G.Derivation s => Real.negMulLog (τ.prob cp.drawnRows)) ∧
      G.derivationEntropy cp.drawnRows s =
        ∑ R, cp.drawnMeanᵀ.neumannSolve (Pi.single s 1) R * cp.rowEntropy R) ∧
    (HasSum (fun k : ℕ => (cp.drawnMean ^ k) *ᵥ cp.rowEntropy)
        (cp.drawnMean.neumannSolve cp.rowEntropy) ∧
      (∀ x : V → ℝ, x = cp.rowEntropy + cp.drawnMean *ᵥ x →
        x = cp.drawnMean.neumannSolve cp.rowEntropy) ∧
      cp.drawnMean.neumannSolve cp.rowEntropy =
        cp.rowEntropy + cp.drawnMean *ᵥ cp.drawnMean.neumannSolve cp.rowEntropy ∧
      ∀ s : V, cp.drawnMean.neumannSolve cp.rowEntropy s = G.derivationEntropy cp.drawnRows s ∧
        G.derivationDiversity cp.drawnRows s =
          Real.exp (∑ R, cp.drawnMeanᵀ.neumannSolve (Pi.single s 1) R * cp.rowEntropy R)) ∧
    (∀ R : V, G.derivationDiversity cp.drawnRows R =
      Real.exp (cp.rowEntropy R) * ∏ S, G.derivationDiversity cp.drawnRows S ^ cp.drawnMean R S) ∧
    ∀ (R : V) (p : G.Production R),
      Real.exp (∑' τ : G.Derivation R, Real.negMulLog
          ((ProbabilityTheory.cond (G.derivationMeasure cp.drawnRows cp.output_isProperLaw R)
            {σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch}) {τ}).toReal) =
        ∏ S, G.derivationDiversity cp.drawnRows S ^ G.mult R p S := by
  exact ⟨fun R =>
      ⟨DrawnLedger.rowEntropy_apply cp R,
        DrawnLedger.rowEntropy_eq_expect cp R,
        DrawnLedger.rowEntropy_eq_log_n_sub cp R,
        DrawnLedger.sum_output_mul_log_ratio_eq cp R,
        DrawnLedger.rowEntropy_nonneg cp R,
        DrawnLedger.rowEntropy_le_log_n cp R,
        DrawnLedger.rowEntropy_eq_log_n_iff cp R⟩,
    fun s =>
      ⟨DrawnLedger.summable_negMulLog_prob cp s,
        DrawnLedger.derivationEntropy_eq_sum cp s⟩,
    ⟨DrawnLedger.hasSum_pow_mulVec_rowEntropy cp,
      fun x hx => DrawnLedger.eq_neumannSolve_of_affine cp x hx,
      DrawnLedger.neumannSolve_eq_add_mulVec cp,
      fun s =>
        ⟨DrawnLedger.neumannSolve_apply_eq_derivationEntropy cp s,
          DrawnLedger.derivationDiversity_eq_exp_sum cp s⟩⟩,
    fun R => DrawnLedger.derivationDiversity_eq_exp_rowEntropy_mul_prod cp R,
    fun R p => DrawnLedger.exp_tsum_negMulLog_cond cp R p⟩

/-- **E-II-10(a), the Shannon rung** (II.10(a)). At
every priced grammar (and every cut law) and start `s` the compounding identity
`eff_k(s) = Π_R eff_k(P(·|R))^{v_s(R)}` holds at `k = 1`. Over the orders `k ∈ [0,∞] ∖ {1}` it
fails on one priced grammar: `witness_strictLadder_maxDiversity_ne_renyiDiversity` (W-II.10).

Reading: `eff_1(s) = derivationDiversity`, `eff_1(P(·|R)) = DerivationLaw.rowRenyi Q 1 R` (the
Rényi diversity of order one of the row), `v_s(R) = expectedVisits`, and the exponent is a real
power.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem derivationDiversity_eq_prod_rowRenyi_one_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq
    V] (G : Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) (s : V) :
    G.derivationDiversity Q s =
      ∏ R : V, DerivationLaw.rowRenyi G Q 1 R ^ G.expectedVisits Q hQp s R := by
  exact Skeleton.derivationDiversity_eq_prod_rowRenyi_one hQp
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) s

/-- **W-II.10** (the skeleton of the witness read by E-II-10(a) and E-II-12(a)): rules `S = true`,
`A = false`; `S → ⟨A⟩ | ε` (productions `true`, `false` of `S`), `A → a | b` (both terminal). -/
def strictLadder : Skeleton Bool where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if R = true ∧ p = true ∧ S = false then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The charge of W-II.10**: `(1, 2)` on `S → ⟨A⟩ | ε`, `(1, 1)` on `A → a | b`. -/
def strictLadderCharge : strictLadder.ProdFun :=
  fun (R : Bool) (p : Bool) => if R = true ∧ p = false then 2 else 1

/-- **E-II-10(a), witness W-II.10** (II.10(a): the compounding identity fails away from the
Shannon rung). On `S → ⟨A⟩ | ε` at charges `(1, 2)`, `A → a | b` at charges `(1,1)`, equal shares
(`Γ̄(A) = 1`, both solved charges through the productions of `S` equal `2`, both rows uniform):
`eff_∞(S) = 2`, the compounded value is `2^{3/2}` at every order, and
`Y_k(S) − 2^{3(1−k)/2} = 2^{−k}(2^{(1−k)/2} − 1)²`.

Reading: the priced grammar exists and the values hold at every priced grammar with that charge
and equal shares; the compounded value is `Π_R eff_k(P(·|R))^{v_S(R)}` read with
`DerivationLaw.rowRenyi` at real orders `k ≥ 0`; `Y_k(S)` is finite here (three derivations), so the
identity is stated in `ℝ` together with `Y_k(S) ≠ ⊤`; the failure is `eff_k(S) ≠ 2^{3/2}` at every
real `k ≥ 0` with `k ≠ 1` and at the endpoint `∞`.

Kept, though the proof does not read it: `k ≥ 0`. The Rényi diversities are read at orders `≥ 0`. -/
theorem witness_strictLadder_maxDiversity_ne_renyiDiversity :
    (∃ P : strictLadder.PricedGrammar,
      P.charge = strictLadderCharge ∧ P.shares = strictLadder.equalShares) ∧
    ∀ P : strictLadder.PricedGrammar,
      P.charge = strictLadderCharge → P.shares = strictLadder.equalShares →
      P.maxDiversity true = 2 ∧
      (∀ k : ℝ, 0 ≤ k →
        ∏ R : Bool, DerivationLaw.rowRenyi strictLadder P.output k R ^ P.expectedVisits true R =
          (2 : ℝ) ^ (3 / 2 : ℝ)) ∧
      (∀ k : ℝ, 0 ≤ k → P.poweredSum k true ≠ ⊤ ∧
        (P.poweredSum k true).toReal - (2 : ℝ) ^ (3 * (1 - k) / 2) =
          (2 : ℝ) ^ (-k) * ((2 : ℝ) ^ ((1 - k) / 2) - 1) ^ 2) ∧
      P.maxDiversity true ≠ ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ)) ∧
      ∀ k : ℝ, 0 ≤ k → k ≠ 1 →
        P.renyiDiversity k true ≠ ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ)) := by
  exact ⟨StrictLadderWitness.compounding_exists_pricedGrammar_charge_eq,
      StrictLadderWitness.compounding_maxDiversity_ne_renyiDiversity⟩

/-- **E-II-10(b), Faddeev** (II.10(b)). A symmetric
functional, continuous at each arity, obeying the grouping recursion at every arity and worth
`ln n` on the uniform law of arity `n`, is the Shannon entropy.

Reading: "a functional" is a family `ψ n` on `ℝ^n`, one per arity, read only on probability
vectors (entries `≥ 0`, sum `1`): symmetry (`hsym`) and continuity (`hcont`, `ContinuousOn` the
simplex of arity `n`) are asked there only, so a functional defined or continuous on laws alone is
covered; the grouping recursion (`hgroup`) and the value `ln n` at the uniform law of arity `n`
(`hcal`) are the fields of `Faddeev.SatisfiesFaddeevAxioms`, both already read at probability
vectors. The conclusion is equality with `Σ_i −p_i ln p_i` on every probability vector of every
arity. The axioms are read on probability vectors only (the library's
`Faddeev.SatisfiesFaddeevAxioms` asks symmetry and continuity on all of `ℝ^n`). -/
theorem eq_sum_negMulLog_of_faddeev_on_simplex (ψ : (n : ℕ) → (Fin n → ℝ) → ℝ)
    (hsym : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) →
      ∑ i, p i = 1 → ψ n (p ∘ σ) = ψ n p)
    (hcont : ∀ n : ℕ, ContinuousOn (ψ n) {p : Fin n → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1})
    (hgroup : ∀ (n : ℕ) (r : Fin n → ℝ) (x y : ℝ), (∀ i, 0 ≤ r i) → 0 ≤ x → 0 ≤ y →
      0 < x + y → (∑ i, r i) + (x + y) = 1 →
      ψ (n + 2) (Fin.snoc (Fin.snoc r x) y)
        = ψ (n + 1) (Fin.snoc r (x + y)) + (x + y) * ψ 2 ![x / (x + y), y / (x + y)])
    (hcal : ∀ n : ℕ, 0 < n → ψ n (fun _ => ((n : ℝ))⁻¹) = Real.log n)
    (n : ℕ) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ψ n p = ∑ i, Real.negMulLog (p i) := by
  exact Faddeev.eq_sum_negMulLog_of_faddeev_on_simplex ψ hsym hcont hgroup hcal n p hp hsum

/-- **E-II-10(c), Faddeev's theorem** (II.10(c)). A
symmetric functional obeying the grouping recursion at every arity, whose two-outcome restriction
`t ↦ ψ(t, 1 − t)` is continuous on `[0, 1]` and worth `ln 2` at the fair coin `t = 1/2`, is the
Shannon entropy at every law of every arity.

Reading: as in (b), "a functional" is a family `ψ n` on `ℝ^n`, one per arity, read only on
probability vectors (entries `≥ 0`, sum `1`); symmetry (`hsym`) is asked there at every arity, and
the grouping recursion (`hgroup`) is the one of (b), at `0 < x + y`. The continuity of the
two-outcome restriction is read as `ContinuousOn (ψ 2)` on the simplex of arity `2` (`hcont`),
equivalent since `t ↦ ![t, 1 − t]` is a homeomorphism of `[0, 1]` onto that simplex; the value at
the fair coin is `hfair`. No continuity and no calibration is asked at any other arity. The
conclusion is equality with `Σ_i −p_i ln p_i` on every probability vector of every arity; (b) is
the instance where continuity and the calibration `ln n` are given at every arity. -/
theorem faddeev_eq_sum_negMulLog_of_two_outcome (ψ : (n : ℕ) → (Fin n → ℝ) → ℝ)
    (hsym : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) →
      ∑ i, p i = 1 → ψ n (p ∘ σ) = ψ n p)
    (hcont : ContinuousOn (ψ 2) {p : Fin 2 → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1})
    (hgroup : ∀ (n : ℕ) (r : Fin n → ℝ) (x y : ℝ), (∀ i, 0 ≤ r i) → 0 ≤ x → 0 ≤ y →
      0 < x + y → (∑ i, r i) + (x + y) = 1 →
      ψ (n + 2) (Fin.snoc (Fin.snoc r x) y)
        = ψ (n + 1) (Fin.snoc r (x + y)) + (x + y) * ψ 2 ![x / (x + y), y / (x + y)])
    (hfair : ψ 2 ![1 / 2, 1 / 2] = Real.log 2)
    (n : ℕ) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ψ n p = ∑ i, Real.negMulLog (p i) := by
  exact Faddeev.eq_sum_negMulLog_of_two_outcome ψ hsym hcont hgroup hfair n p hp hsum

/-- **E-II-11** (II.11, the powered system; convergent at every order `≥ 1`; the floor). At
every priced grammar (and every cut law) and rule `R`: (a) for every real `k ≥ 0`, `Y_k(R) = Σ_p
P(p|R)^k Π_S Y_k(S)^{c_p(S)}` in `[0,∞]`, `Y_k` is its least solution, and the iteration from zero
increases to it; (b) for every `k ≥ 1`, `Y_k ∈ (0, 1]` and `Y_1 = 1`; (c) `k ↦ Y_k(R)` is
nonincreasing; `Y_k(R) < ∞` for `k > k_c(R)` and `= ∞` for `k < k_c(R)`; `k_c(R) < 1`; (d) `k_c(R) =
−∞` exactly when no rule reachable from `R` lies in a cyclic component, and `k_c(R) ∈ [0,1)`
otherwise, in which case `k_c(R) = β*`.

Reading: `Q` ranges over the rows of the drawn laws (`IsDrawnRows`), which in pricing form are
`m_p Γ̄(R)/(n_R Γ̄(p))` (at a cut pricing, at the cut triple); `k_c` is `criticalOrder` in `EReal`
over real orders (so `−∞` is `⊥`), hence (c)'s monotonicity is stated over all real `k`; "reachable
from `R`" is reflexive (`Condensation.IsAcyclicBelow`); `β*` in (d) is the discovery exponent from
the same rule.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem poweredSum_least_fixedPoint_poweredStep {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) :
    (∀ k : ℝ, 0 ≤ k →
      G.poweredStep Q k (G.poweredSum Q k) = G.poweredSum Q k ∧
      (∀ Y : V → ℝ≥0∞, G.poweredStep Q k Y = Y → G.poweredSum Q k ≤ Y) ∧
      Monotone (G.poweredIter Q k) ∧ ∀ R : V, ⨆ t : ℕ, G.poweredIter Q k t R = G.poweredSum Q k R) ∧
    (∀ (R : V) (k : ℝ), 1 ≤ k → 0 < G.poweredSum Q k R ∧ G.poweredSum Q k R ≤ 1) ∧
    (∀ R : V, G.poweredSum Q 1 R = 1) ∧
    (∀ R : V, Antitone (fun k : ℝ => G.poweredSum Q k R) ∧
      (∀ k : ℝ, G.criticalOrder Q R < (k : EReal) → G.poweredSum Q k R ≠ ⊤) ∧
      (∀ k : ℝ, (k : EReal) < G.criticalOrder Q R → G.poweredSum Q k R = ⊤) ∧
      G.criticalOrder Q R < 1) ∧
    ∀ R : V, (G.criticalOrder Q R = ⊥ ↔ Condensation.IsAcyclicBelow G R) ∧
      (¬ Condensation.IsAcyclicBelow G R →
        0 ≤ G.criticalOrder Q R ∧ G.criticalOrder Q R = (G.discoveryExponent Q R : EReal)) := by
  exact ⟨fun k hk => ⟨BatchCollision.poweredStep_poweredSum_of_isDrawnRows hQ hk,
      fun Y hY =>
      BatchCollision.poweredSum_le_of_poweredStep_eq_of_isDrawnRows hQ hk hY,
      BatchCollision.poweredIter_monotone Q k, fun R =>
      BatchCollision.iSup_poweredIter_of_isDrawnRows hQ hk R⟩, fun R k hk =>
      ⟨BatchCollision.poweredSum_pos_of_isDrawnRows hQ k R,
      BatchCollision.poweredSum_le_one_of_isDrawnRows hQ hk R⟩, fun R =>
      BatchCollision.poweredSum_one_of_isDrawnRows hQ R, fun R =>
      ⟨BatchCollision.poweredSum_antitone_of_isDrawnRows hQ R, fun _ hlt =>
      BatchCollision.poweredSum_ne_top_of_criticalOrder_lt_of_isDrawnRows hQ hlt,
      fun _ hlt =>
      BatchCollision.poweredSum_eq_top_of_lt_criticalOrder_of_isDrawnRows hQ hlt,
      BatchCollision.criticalOrder_lt_one_of_isDrawnRows hQ R⟩, fun R =>
      ⟨BatchCollision.criticalOrder_eq_bot_iff_isAcyclicBelow hQ R, fun hcyc =>
      ⟨BatchCollision.zero_le_criticalOrder_of_not_isAcyclicBelow hQ hcyc,
      BatchCollision.criticalOrder_eq_discoveryExponent hQ hcyc⟩⟩⟩

/-- **E-II-12** (II.12, the Rényi ladder near and above the Shannon rung). At
every priced grammar (and every cut law) and rule `R`: (a) `k ↦ eff_k(R)` is nonincreasing on
`[1,∞]`: `eff_∞ ≤ eff_2 ≤ eff_1`, each an equality iff the law from `R` is uniform on `Der(R)`,
which forces `Der(R)` finite; (b) the code length `−ln P(τ)` has a finite variance `varent(R)`;
`ln Y_k(R)` is its cumulant generating function read at `1 − k`, finite near `k = 1`;
`eff_k → eff_1` and `d/dk ln eff_k(R)|_{k=1} = −varent(R)/2`. The strictness on W-II.10
(`2 < 8/3 < 2^{3/2}`) is `witness_strictLadder_maxDiversity_lt_renyiDiversity`.

Reading: `Q` as in `poweredSum_least_fixedPoint_poweredStep`; the endpoint `∞` of the ladder is
`maxDiversity`; "uniform on `Der(R)`" is equal probability of all derivations; "finite variance" is
`MemLp 2`; the CGF identity is stated wherever `Y_k(R)` is finite, and finiteness near `1`
separately; `ln eff_k` is read in `ℝ` (`toReal`), finite near `k = 1`.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem antitoneOn_renyiDiversity_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) :
    (∀ R : V,
      AntitoneOn (fun k : ℝ => G.renyiDiversity Q k R) (Set.Ici 1) ∧
      (∀ k : ℝ, 1 ≤ k → G.maxDiversity Q R ≤ G.renyiDiversity Q k R) ∧
      G.maxDiversity Q R ≤ G.renyiDiversity Q 2 R ∧
      G.renyiDiversity Q 2 R ≤ G.renyiDiversity Q 1 R ∧
      (G.maxDiversity Q R = G.renyiDiversity Q 2 R ↔
        ∀ τ τ' : G.Derivation R, τ.prob Q = τ'.prob Q) ∧
      (G.renyiDiversity Q 2 R = G.renyiDiversity Q 1 R ↔
        ∀ τ τ' : G.Derivation R, τ.prob Q = τ'.prob Q) ∧
      ((∀ τ τ' : G.Derivation R, τ.prob Q = τ'.prob Q) → Finite (G.Derivation R))) ∧
    ∀ R : V,
      MemLp (fun τ : G.Derivation R => τ.codeLength Q) 2 (G.derivationMeasure Q hQp R) ∧
      (∀ k : ℝ, G.poweredSum Q k R ≠ ⊤ →
        Real.log (G.poweredSum Q k R).toReal =
          cgf (fun τ : G.Derivation R => τ.codeLength Q) (G.derivationMeasure Q hQp R) (1 - k)) ∧
      (∀ᶠ k in 𝓝 (1 : ℝ), G.poweredSum Q k R ≠ ⊤) ∧
      Tendsto (fun k : ℝ => G.renyiDiversity Q k R) (𝓝[≠] 1) (𝓝 (G.renyiDiversity Q 1 R)) ∧
      HasDerivAt (fun k : ℝ => Real.log (G.renyiDiversity Q k R).toReal)
        (-(G.varentropy Q hQp R) / 2) 1 := by
  exact ⟨fun R => ⟨BatchCollision.renyiDiversity_antitoneOn hQ R, fun _ hk =>
      BatchCollision.maxDiversity_le_renyiDiversity hQ hk R,
      BatchCollision.maxDiversity_le_renyiDiversity_two_of_isDrawnRows hQ R,
      BatchCollision.renyiDiversity_two_le_renyiDiversity_one hQ R,
      BatchCollision.maxDiversity_eq_renyiDiversity_two_iff hQ R,
      BatchCollision.renyiDiversity_two_eq_renyiDiversity_one_iff hQ R, fun h =>
      BatchCollision.finite_derivation_of_forall_prob_eq hQ h⟩, fun R =>
      ⟨BatchCollision.memLp_two_codeLength hQ hQp R, fun _ hfin =>
      BatchCollision.log_poweredSum_eq_cgf_codeLength hQ hQp R hfin,
      BatchCollision.eventually_poweredSum_ne_top hQ R,
      BatchCollision.tendsto_renyiDiversity_one hQ R,
      BatchCollision.hasDerivAt_log_renyiDiversity_one hQ hQp R⟩⟩

/-- **E-II-12, witness W-II.10** (II.12(a) strictness). On `S → ⟨A⟩ | ε` at
charges `(1, 2)`, `A → a | b` at charges `(1, 1)`, equal shares, the priced grammar exists and
`eff_∞(S) = 2 < eff_2(S) = 8/3 < eff_1(S) = 2^{3/2}`: both inequalities of the ladder are strict.

Reading: the witness is stated at every priced grammar with that charge and equal shares, together
with the existence of one (so it is not vacuous); values in `[0, ∞]`. -/
theorem witness_strictLadder_maxDiversity_lt_renyiDiversity :
    (∃ P : strictLadder.PricedGrammar,
      P.charge = strictLadderCharge ∧ P.shares = strictLadder.equalShares) ∧
    ∀ P : strictLadder.PricedGrammar,
      P.charge = strictLadderCharge → P.shares = strictLadder.equalShares →
      P.maxDiversity true = 2 ∧ P.renyiDiversity 2 true = 8 / 3 ∧
      P.renyiDiversity 1 true = ENNReal.ofReal (2 ^ (3 / 2 : ℝ)) ∧
      P.maxDiversity true < P.renyiDiversity 2 true ∧
      P.renyiDiversity 2 true < P.renyiDiversity 1 true := by
  exact ⟨StrictLadderWitness.compounding_exists_pricedGrammar_charge_eq,
      StrictLadderWitness.ladder_values_of_charge_eq⟩

/-- **E-II-13** (II.13, collisions). At every priced grammar (and every cut law), start
`s`, `N ≥ 2`: (a) `𝔼[coll_N] = C(N,2) Y_2(s)` exactly; raising `ln eff_2` by `ln K` divides the
expected collision rate by `K`; (b) `Var(coll_N) = C(N,2)(Y_2 − Y_2²) + N(N−1)(N−2)(Y_3 − Y_2²)`;
(c) in every batch the repeats are at most `coll_N`; hence `𝔼[N − U(N)] ≤ N(N−1)/(2 eff_2(s))` and
the expected repeat fraction is at most `δ` whenever `N ≤ 2δ eff_2(s) + 1`. In pricing form `Y_2`,
`Y_3` solve the system of II.11(a) with `P(p|R)^k = (m_p Γ̄(R)/(n_R Γ̄(p)))^k`.

Reading: the batch is the first `N` coordinates of the i.i.d. sequence (`infinitePi`); the second
sentence of (a) is `𝔼[coll_N] = C(N,2)/eff_2(s)` (the rate is `1/eff_2`); `Y_2 =
collisionProbability`; the pricing-form sentence is the powered system at `k = 2, 3` at the rows `Q`
(the pricing output, definitionally the pricing form); the per-batch bound is stated for every batch
`ω : Fin N → Der(s)`.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem lintegral_collisionCount_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) (s : V) (N : ℕ) (hN : 2 ≤ N) :
    (∫⁻ ω, (Draws.collisionCount (ProbabilityTheory.Occupancy.prefixSample N ω) : ℝ≥0∞)
        ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s) =
      (N.choose 2 : ℝ≥0∞) * G.collisionProbability Q s ∧
     ∫⁻ ω, (Draws.collisionCount (ProbabilityTheory.Occupancy.prefixSample N ω) : ℝ≥0∞)
        ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s) =
      (N.choose 2 : ℝ≥0∞) / G.renyiDiversity Q 2 s) ∧
    variance (fun ω : ℕ → G.Derivation s =>
        (Draws.collisionCount (ProbabilityTheory.Occupancy.prefixSample N ω) : ℝ))
        (Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s)) =
      (N.choose 2 : ℝ) * ((G.collisionProbability Q s).toReal - (G.collisionProbability Q s).toReal
          ^ 2) +
        (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) *
          ((G.poweredSum Q 3 s).toReal - (G.collisionProbability Q s).toReal ^ 2) ∧
    (∀ ω : Fin N → G.Derivation s, Draws.repeats ω ≤ Draws.collisionCount ω) ∧
    ∫⁻ ω, (Draws.repeats (ProbabilityTheory.Occupancy.prefixSample N ω) : ℝ≥0∞)
        ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s) ≤
      (N : ℝ≥0∞) * ((N : ℝ≥0∞) - 1) / (2 * G.renyiDiversity Q 2 s) ∧
    (∀ δ : ℝ≥0∞, (N : ℝ≥0∞) ≤ 2 * δ * G.renyiDiversity Q 2 s + 1 →
      (∫⁻ ω, (Draws.repeats (ProbabilityTheory.Occupancy.prefixSample N ω) : ℝ≥0∞)
        ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s)) / N ≤ δ) ∧
    G.poweredStep Q 2 (G.poweredSum Q 2) = G.poweredSum Q 2 ∧
    G.poweredStep Q 3 (G.poweredSum Q 3) = G.poweredSum Q 3 := by
  exact ⟨⟨BatchCollision.lintegral_collisionCount hQ hQp s N,
      BatchCollision.lintegral_collisionCount_eq_div hQ hQp s N⟩,
      BatchCollision.variance_collisionCount hQ hQp s N hN, fun ω =>
      BatchCollision.repeats_le_collisionCount ω,
      BatchCollision.lintegral_repeats_le hQ hQp s
      N, fun δ hδ => BatchCollision.lintegral_repeats_div_le hQ hQp s N δ hδ,
      BatchCollision.poweredStep_poweredSum_two Q hQp,
      BatchCollision.poweredStep_poweredSum_three Q hQp⟩

/-- **E-II-14** (II.14, row functionals of the solved charges).
At every priced grammar and rule `R`: (a)
`P(p|R) = m_p Γ̄(p)^{−1} / Σ_q m_q Γ̄(q)^{−1}`:
the pricing row is the member `ξ = −1` of the family `m_p Γ̄(p)^ξ / Σ_q m_q Γ̄(q)^ξ`, whose
normaliser is `ψ^m_R`; `ψ^m_R(0) = 0`, `ψ^m_R(−1) = −ln Γ̄(R)` (the fixed-point equation); `ψ^m_R`
is convex and smooth with `ψ^m_R′(ξ)` the family's mean of `ln Γ̄(·)`; (b) `ξ ↦ L^m_ξ(R)` is
nondecreasing; (c) `KL(P(·|R) ‖ m/n_R) = ln Γ̄ − ⟨ln Γ̄(·)⟩_R` and
`KL(m/n_R ‖ P(·|R)) = ū^m_R(ln Γ̄(·)) − ln Γ̄`, the tangent gaps of `ψ^m_R` at the ends of
`[−1, 0]`, both zero iff `Γ̄(·)` is constant on `R`; the KL between members `ξ`, `ξ′` is
`ψ^m_R(ξ′) − ψ^m_R(ξ) − (ξ′ − ξ)ψ^m_R′(ξ)`; (d) the Rényi divergence of order `k ≠ 1` of `P(·|R)`
from `m/n_R` is `[ψ^m_R(−k) − kψ^m_R(−1)]/(k − 1)`, tending to (c)'s first KL as `k → 1`;
(e) `Σ_p P(p|R)^k = (Γ̄(R)/n_R)^k Σ_p m_p^k Γ̄(p)^{−k}`; at `m ≡ 1`,
`n_R Σ_p P(p|R)² = L_0(R)/L_{−1}(R)`; and at every share vector
`d_V(R) = L^m_0(R)(L^m_1(R) − L^m_0(R))`.

Reading: `ψ^m_R = G.rowGen`, `mom^m_ξ = G.shareMoment`, `L^m_ξ = G.shareLehmer` (II.D1); "whose
normaliser is `ψ^m_R`" is `ln Σ_q m_q Γ̄(q)^ξ = ψ^m_R(ξ) + ln n_R` (the share moment is the
`n_R`-normalised sum); `KL(μ ‖ ν) = Σ_p μ_p ln(μ_p/ν_p)`, and the KL "between members `ξ`, `ξ′`"
is `KL(ρ_ξ ‖ ρ_{ξ′})` — the direction the stated Bregman form picks out, and the one that
returns (c)'s two identities at the ends of `[−1, 0]`; `ψ^m_R′ = deriv` (legitimate by the
smoothness in (a)); the `m ≡ 1` clause is the general clause at equal shares, stated under that
hypothesis; `d_V` is `G.varSource` at the charge; real powers are `Real.rpow`.

Kept, though the proof does not read it: `k ≠ 1`. The exponent divides by `k − 1`; at order one the
reading is the limit, which the next clause states. -/
theorem output_eq_shares_mul_rpow_neg_one_div_sum {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (P : G.PricedGrammar) (R : V) :
    ((∀ p : G.Production R, P.output R p =
        P.shares R p * P.prodSolvedCharge R p ^ (-1 : ℝ) /
          ∑ q : G.Production R, P.shares R q * P.prodSolvedCharge R q ^ (-1 : ℝ)) ∧
      (∀ ξ : ℝ, Real.log (∑ q : G.Production R, P.shares R q * P.prodSolvedCharge R q ^ ξ) =
        G.rowGen P.charge P.shares P.solvedCharge R ξ + Real.log (G.n R : ℝ)) ∧
      G.rowGen P.charge P.shares P.solvedCharge R 0 = 0 ∧
      G.rowGen P.charge P.shares P.solvedCharge R (-1) = -Real.log (P.solvedCharge R) ∧
      ConvexOn ℝ Set.univ (G.rowGen P.charge P.shares P.solvedCharge R) ∧
      ContDiff ℝ ⊤ (G.rowGen P.charge P.shares P.solvedCharge R) ∧
      ∀ ξ : ℝ, HasDerivAt (G.rowGen P.charge P.shares P.solvedCharge R)
        ((∑ p : G.Production R,
            P.shares R p * P.prodSolvedCharge R p ^ ξ * Real.log (P.prodSolvedCharge R p)) /
          ∑ p : G.Production R, P.shares R p * P.prodSolvedCharge R p ^ ξ) ξ) ∧
    Monotone (G.shareLehmer P.charge P.shares P.solvedCharge R) ∧
    ((∑ p : G.Production R, P.output R p * Real.log (P.output R p / (P.shares R p / (G.n R : ℝ))) =
        Real.log (P.solvedCharge R) - G.pricedAvg P.output R (fun p =>
            Real.log (P.prodSolvedCharge R p)) ∧
      ∑ p : G.Production R, (P.shares R p / (G.n R : ℝ)) *
          Real.log ((P.shares R p / (G.n R : ℝ)) / P.output R p) =
        G.shareAvg P.shares R (fun p =>
            Real.log (P.prodSolvedCharge R p)) - Real.log (P.solvedCharge R)) ∧
      ((∑ p : G.Production R, P.output R p * Real.log (P.output R p / (P.shares R p / (G.n R : ℝ)))
          = 0 ∧
        ∑ p : G.Production R, (P.shares R p / (G.n R : ℝ)) *
          Real.log ((P.shares R p / (G.n R : ℝ)) / P.output R p) = 0) ↔
        ∀ p q : G.Production R, P.prodSolvedCharge R p = P.prodSolvedCharge R q) ∧
      ∀ ξ ξ' : ℝ,
        ∑ p : G.Production R,
            (P.shares R p * P.prodSolvedCharge R p ^ ξ /
              ∑ q : G.Production R, P.shares R q * P.prodSolvedCharge R q ^ ξ) *
            Real.log ((P.shares R p * P.prodSolvedCharge R p ^ ξ /
                ∑ q : G.Production R, P.shares R q * P.prodSolvedCharge R q ^ ξ) /
              (P.shares R p * P.prodSolvedCharge R p ^ ξ' /
                ∑ q : G.Production R, P.shares R q * P.prodSolvedCharge R q ^ ξ')) =
          G.rowGen P.charge P.shares P.solvedCharge R ξ'
              - G.rowGen P.charge P.shares P.solvedCharge R ξ -
            (ξ' - ξ) * deriv (G.rowGen P.charge P.shares P.solvedCharge R) ξ) ∧
    ((∀ k : ℝ, k ≠ 1 →
        Real.log (∑ p : G.Production R, P.output R p ^ k * (P.shares R p / (G.n R : ℝ)) ^ (1 - k)) /
            (k - 1) =
          (G.rowGen P.charge P.shares P.solvedCharge R (-k) -
            k * G.rowGen P.charge P.shares P.solvedCharge R (-1)) / (k - 1)) ∧
      Tendsto (fun k : ℝ =>
          Real.log (∑ p : G.Production R, P.output R p ^ k * (P.shares R p / (G.n R : ℝ)) ^ (1 - k))
              /
            (k - 1)) (𝓝[≠] 1)
        (𝓝 (∑ p : G.Production R,
          P.output R p * Real.log (P.output R p / (P.shares R p / (G.n R : ℝ)))))) ∧
    (∀ k : ℝ, ∑ p : G.Production R, P.output R p ^ k =
      (P.solvedCharge R / (G.n R : ℝ)) ^ k *
        ∑ p : G.Production R, P.shares R p ^ k * P.prodSolvedCharge R p ^ (-k)) ∧
    (P.shares = G.equalShares →
      (G.n R : ℝ) * ∑ p : G.Production R, P.output R p ^ (2 : ℝ) =
          G.shareLehmer P.charge P.shares P.solvedCharge R 0 /
            G.shareLehmer P.charge P.shares P.solvedCharge R (-1)) ∧
    G.varSource P.output P.charge (P.statMean P.charge) R =
      G.shareLehmer P.charge P.shares P.solvedCharge R 0 *
        (G.shareLehmer P.charge P.shares P.solvedCharge R 1 -
          G.shareLehmer P.charge P.shares P.solvedCharge R 0) := by
  exact ⟨⟨PricedGrammar.output_eq_shares_mul_rpow_neg_one_div P R,
      PricedGrammar.log_sum_shares_mul_rpow P R, PricedGrammar.rowGen_zero P R,
      PricedGrammar.rowGen_neg_one P R, PricedGrammar.convexOn_rowGen P R,
      PricedGrammar.contDiff_rowGen P R, PricedGrammar.hasDerivAt_rowGen P R⟩,
      PricedGrammar.monotone_shareLehmer P R,
      ⟨⟨SolvedChargeEntropy.sum_output_mul_log_ratio_eq P R,
      PricedGrammar.sum_shareLaw_mul_log_ratio_eq P R⟩, PricedGrammar.kl_pair_eq_zero_iff
      P R, PricedGrammar.sum_tilt_mul_log_ratio_eq_rowGen P R⟩, ⟨fun k _ =>
      PricedGrammar.log_sum_output_rpow_div_eq P R k, PricedGrammar.tendsto_renyi_shareLaw
      P R⟩, PricedGrammar.sum_output_rpow_eq P R,
      PricedGrammar.n_mul_sum_output_sq_eq_shareLehmer_div P R,
      PricedGrammar.varSource_charge_eq_shareLehmer P R⟩

/-! ### D. Census, pressure and discovery of one priced grammar -/

/-- **E-II-15** (II.15, the pressure). At every
priced grammar (and every cut law) and start `s`: (a) `|Der_n(s)| ≤ P_min^{−n}` and
`𝒫(β) ≤ (1 + |β|) ln(1/P_min)`; `𝒫` is convex and nonincreasing on `ℝ`, and either `𝒫 ≡ −∞` (exactly
on an acyclic reach) or real everywhere; (b) `Y_β(s) < ∞` where `𝒫(β) < 0`, `= ∞` where `𝒫(β) > 0`;
(c) with a cyclic component reachable, `r = −𝒫(1) ∈ (0, ∞)` and `𝔼[e^{t|τ_s|}] < ∞` for `t < r`,
`= ∞` for `t > r`; (d) if `b > 0` and a cyclic component is reachable, `β*` is the unique root of
`𝒫` and `β* ∈ (0,1)`; if `b ≤ 0`, `β* = 0`; (e) `𝒫 = −ln z*` with `z*(β)` the radius of convergence
of `Σ_n S_n(β) z^n`.

Reading: `P_min = G.leastCharge Q` (II.D1's least output at a pricing output), which needs a
production to exist — the instance argument `[Nonempty ((R : V) × G.Production R)]` is a typing
argument, implied by `s : V`, not a restriction; "either `𝒫 ≡ −∞` or real everywhere"
is stated as the two cases, and the convexity and monotonicity of `𝒫` are read on
`realPressure` in the real case (in the other `𝒫` is the constant `⊥`, convex and
nonincreasing with nothing to state); `𝔼[e^{t|τ_s|}]` is the lower integral of
`exp (t·nodeCount)`; the unique root in (d) is over `β ≥ 0`; (e) is stated without naming `z*`: the
power series `Σ_n S_n(β) z^n` is finite where `ln z < −𝒫(β)` and infinite where `ln z > −𝒫(β)`,
which is `𝒫 = −ln z*` (Cauchy–Hadamard), read in `EReal`, infinite values included. II.15(e)'s
remaining sentences — "on the path class it is a spectral radius and off it the branching gap holds
where II.26(b) applies" — are II.26(a), (b), stated in `pathClassIdentity`.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem pressure_le_coe_leastCharge_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    [Nonempty ((R : V) × G.Production R)] (Q : G.ProdFun)
    (hQ : IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) :
    ((∀ n : ℕ, G.census Q s n ≤ ENNReal.ofReal (G.leastCharge Q)⁻¹ ^ n) ∧
      (∀ β : ℝ, G.pressure Q s β ≤
        (((1 + |β|) * Real.log (1 / G.leastCharge Q) : ℝ) : EReal)) ∧
      ((∀ β : ℝ, G.pressure Q s β = ⊥) ↔ Condensation.IsAcyclicBelow G s) ∧
      (¬ Condensation.IsAcyclicBelow G s →
        (∀ β : ℝ, G.pressure Q s β ≠ ⊥ ∧ G.pressure Q s β ≠ ⊤) ∧
          ConvexOn ℝ Set.univ (G.realPressure Q s) ∧ Antitone (G.realPressure Q s))) ∧
    (∀ β : ℝ, (G.pressure Q s β < 0 → G.poweredSum Q β s ≠ ⊤) ∧
      (0 < G.pressure Q s β → G.poweredSum Q β s = ⊤)) ∧
    (¬ Condensation.IsAcyclicBelow G s →
      G.sizeDecayRate Q s = ((-G.realPressure Q s 1 : ℝ) : EReal) ∧
        0 < -G.realPressure Q s 1 ∧
        (∀ t : ℝ, t < -G.realPressure Q s 1 →
          ∫⁻ τ : G.Derivation s,
              ENNReal.ofReal (Real.exp (t * (DerivationLaw.nodeCount τ : ℝ)))
              ∂G.derivationMeasure Q hQp s ≠ ⊤) ∧
        ∀ t : ℝ, -G.realPressure Q s 1 < t →
          ∫⁻ τ : G.Derivation s,
              ENNReal.ofReal (Real.exp (t * (DerivationLaw.nodeCount τ : ℝ)))
              ∂G.derivationMeasure Q hQp s = ⊤) ∧
    ((0 < G.censusGrowth Q s → ¬ Condensation.IsAcyclicBelow G s →
        0 < G.discoveryExponent Q s ∧ G.discoveryExponent Q s < 1 ∧
          G.realPressure Q s (G.discoveryExponent Q s) = 0 ∧
          ∀ β : ℝ, 0 ≤ β → G.realPressure Q s β = 0 → β = G.discoveryExponent Q s) ∧
      (G.censusGrowth Q s ≤ 0 → G.discoveryExponent Q s = 0)) ∧
    ∀ (β z : ℝ), 0 < z →
      (((Real.log z : ℝ) : EReal) < -G.pressure Q s β →
          ∑' n : ℕ, G.strataSum Q s n β * ENNReal.ofReal z ^ n ≠ ⊤) ∧
        (-G.pressure Q s β < ((Real.log z : ℝ) : EReal) →
          ∑' n : ℕ, G.strataSum Q s n β * ENNReal.ofReal z ^ n = ⊤) := by
  exact ⟨⟨census_le_pow_inv_leastCharge hQ s,
      pressure_le_coe_leastCharge hQ s,
      pressure_eq_bot_iff_isAcyclicBelow hQ s, fun hcyc => ⟨fun β =>
      ⟨pressure_ne_bot_of_not_isAcyclicBelow hQ hcyc β, pressure_ne_top_of_isDrawnRows
      hQ s β⟩, convexOn_realPressure hQ hcyc,
      antitone_realPressure hQ
      hcyc⟩⟩, fun β => ⟨poweredSum_ne_top_of_pressure_neg hQ β,
      poweredSum_eq_top_of_zero_lt_pressure⟩, fun hcyc =>
      ⟨sizeDecayRate_eq_coe_neg_realPressure_one hQ hcyc,
      neg_realPressure_one_pos
      hQ hcyc, fun _ ht => lintegral_exp_nodeCount_ne_top_of_lt hQ hQp hcyc ht,
      fun _ ht
      => lintegral_exp_nodeCount_eq_top_of_lt hQ hQp hcyc ht⟩, ⟨fun hb hcyc =>
      discoveryExponent_root hQ hb hcyc,
      discoveryExponent_eq_zero_of_censusGrowth_nonpos
      hQ⟩, fun β _ hz => ⟨tsum_strataSum_mul_pow_ne_top hQ s β hz,
      tsum_strataSum_mul_pow_eq_top Q s β hz⟩⟩

/-- **E-II-16** (II.16, the census by shape). At every
admissible grammar, every charge and share vector (and every cut law), from `s`: (a) `b > 0` iff
some cyclic component reachable from `s` is not rigid (in particular whenever a branching component
is reachable, or a linear one has a rule with two stays, or a stay references a rule with two
derivations); (b) if every reachable cyclic component is rigid,
`|Der_n(s)| ≤ n_max^{K_c} (n+1)^{K_c}` (`K_c := Σ_{j≤L_c} b_max^j`, `L_c` the condensation height,
`b_max` the largest total number of references of a production), `β* = 0` and
`𝔼 U(N) = O((ln N)^{K_c})`: discovery is logarithmic.

Reading: `b = censusGrowth` (`EReal`); a component `C` is reachable from `s` when one of its rules
is in `downClosure G s`; rigid is `Condensation.IsRigid`; `n_max = G.maxDeg`, `b_max = G.maxMult`
(the largest total number of references `Σ_S c_p(S)`), `L_c = Condensation.condensationHeight G`; "a
stay references a rule with two derivations" is read for a stay of a rule in a reachable cyclic
component referencing a rule outside that component
(inside a cyclic component every rule has infinitely many derivations, so the other reading would
contradict (b)); `𝔼 U(N)` is the expected distinct count of the first `N` draws, stated with the
probability-measure conjunct. -/
theorem zero_lt_censusGrowth_iff_not_isRigid {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (hprod : G.Productive) (Q : G.ProdFun) (hQ : IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) (s : V) :
    ((0 < G.censusGrowth Q s ↔ ∃ C ∈ Condensation.cycComponents G,
        (∃ R ∈ C, R ∈ Condensation.downClosure G s) ∧ ¬ Condensation.IsRigid G C) ∧
      ((∃ R ∈ Condensation.downClosure G s, Condensation.IsBranchingComponent G R) →
        0 < G.censusGrowth Q s) ∧
      ((∃ R ∈ Condensation.downClosure G s, Condensation.IsLinearComponent G R ∧
          ∃ p q : G.Production R, p ≠ q ∧ Condensation.IsStay G R p ∧ Condensation.IsStay G R q) →
        0 < G.censusGrowth Q s) ∧
      ((∃ R ∈ Condensation.downClosure G s, ¬ Condensation.IsAcyclicComponent G R ∧
          ∃ p : G.Production R, Condensation.IsStay G R p ∧ ∃ S ∉ Condensation.component G R,
            G.mult R p S ≠ 0 ∧ ∃ τ τ' : G.Derivation S, τ ≠ τ') →
        0 < G.censusGrowth Q s)) ∧
    ((∀ C ∈ Condensation.cycComponents G, (∃ R ∈ C, R ∈ Condensation.downClosure G s) →
        Condensation.IsRigid G C) →
      (∀ n : ℕ, G.census Q s n ≤
        (G.maxDeg : ℝ≥0∞) ^ (∑ j ∈ Finset.range (Condensation.condensationHeight G + 1),
            G.maxMult ^ j) *
          ((n : ℝ≥0∞) + 1) ^ (∑ j ∈ Finset.range (Condensation.condensationHeight G + 1),
            G.maxMult ^ j)) ∧
      G.discoveryExponent Q s = 0 ∧
      IsProbabilityMeasure (G.derivationMeasure Q hQp s) ∧
      (fun N : ℕ => ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto N ω
          ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s)) =O[atTop]
        (fun N : ℕ => Real.log N ^ ((∑ j ∈ Finset.range (Condensation.condensationHeight G + 1),
            G.maxMult ^ j)))) := by
  exact ⟨⟨CensusShapeTheory.zero_lt_censusGrowth_iff hprod Q s,
      CensusShapeTheory.zero_lt_censusGrowth_of_exists_isBranchingComponent hprod Q,
      CensusShapeTheory.zero_lt_censusGrowth_of_exists_two_stays hprod Q,
      CensusShapeTheory.zero_lt_censusGrowth_of_exists_exit_two_derivations hprod Q⟩, fun hrig =>
      ⟨fun n => RigidCensusPolynomial.census_le_pow hprod Q hrig n,
      CensusShapeTheory.discoveryExponent_eq_zero_of_forall_isRigid G hprod hQ hrig,
      BatchCollision.isProbabilityMeasure_derivationMeasure hQ hQp s,
      CensusShape.isBigO_integral_distinctCountUpto_of_isDrawnRows hprod hQ hQp hrig⟩⟩

/-- **E-II-17** (II.17, occupancy under independent, non-identical draws).
For independent `τ_i ∼ μ_i` on a countable set, `hits_N(τ) := Σ_{i≤N} μ_i(τ)`:
(a) `𝔼 U(N) = Σ_τ (1 − Π_i(1 − μ_i(τ)))`; (b) for `β ∈ (0,1]`,
`(1 − e^{−1}) #{τ : hits_N(τ) ≥ 1} ≤ 𝔼 U(N) ≤ Σ_τ hits_N(τ)^β`, and with `K` distinct laws of
multiplicities `n_k`, `𝔼 U(N) ≤ Σ_k n_k^β Y^{(k)}(β)`; (c) `Var U(N) ≤ 𝔼 U(N)`;
(d) `P(|U(N) − 𝔼 U(N)| ≥ y) ≤ 2e^{−2y²/N}`.

Reading: the draws are the coordinates of `Measure.pi μ` on `Fin N → T` (independence is the
product), `U(N) = Occupancy.distinctCount`, `hits_N = Occupancy.hits`; `𝔼 U(N)` is the lower
integral in (a), (b) and the Bochner integral in (c), (d) (where it is finite, `U(N) ≤ N`); the
cardinality in (b) is `Set.encard` in `ℕ∞` (no finiteness is assumed); "`K` distinct laws of
multiplicities `n_k`" is a family `ν : Fin K → Measure T` each `μ i` equal to some `ν k`, with
`n_k` the number of `i` at `ν k`, and `Y^{(k)}(β) = Σ_τ ν_k{τ}^β`. -/
theorem lintegral_distinctCount_eq_tsum {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    [Countable T]
    (N : ℕ) (μ : Fin N → Measure T) [∀ i, IsProbabilityMeasure (μ i)] :
    (∫⁻ ω : Fin N → T, (Occupancy.distinctCount ω : ℝ≥0∞) ∂Measure.pi μ =
      ∑' τ : T, (1 - ∏ i, (1 - (μ i) {τ}))) ∧
    (∀ β : ℝ, 0 < β → β ≤ 1 →
      ENNReal.ofReal (1 - Real.exp (-1)) *
          ((Set.encard {τ : T | 1 ≤ Occupancy.hits μ τ} : ℕ∞) : ℝ≥0∞) ≤
        ∫⁻ ω : Fin N → T, (Occupancy.distinctCount ω : ℝ≥0∞) ∂Measure.pi μ ∧
      ∫⁻ ω : Fin N → T, (Occupancy.distinctCount ω : ℝ≥0∞) ∂Measure.pi μ ≤
        ∑' τ : T, Occupancy.hits μ τ ^ β) ∧
    (∀ (K : ℕ) (ν : Fin K → Measure T) (mult : Fin K → ℕ), (∀ i, ∃ k, μ i = ν k) →
      (∀ k, Set.ncard {i : Fin N | μ i = ν k} = mult k) → ∀ β : ℝ, 0 < β → β ≤ 1 →
      ∫⁻ ω : Fin N → T, (Occupancy.distinctCount ω : ℝ≥0∞) ∂Measure.pi μ ≤
        ∑ k, (mult k : ℝ≥0∞) ^ β * ∑' τ : T, (ν k) {τ} ^ β) ∧
    variance (fun ω : Fin N → T => (Occupancy.distinctCount ω : ℝ)) (Measure.pi μ) ≤
      ∫ ω : Fin N → T, (Occupancy.distinctCount ω : ℝ) ∂Measure.pi μ ∧
    ∀ y : ℝ, 0 < y →
      (Measure.pi μ) {ω : Fin N → T | y ≤
          |(Occupancy.distinctCount ω : ℝ) -
            ∫ x : Fin N → T, (Occupancy.distinctCount x : ℝ) ∂Measure.pi μ|} ≤
        ENNReal.ofReal (2 * Real.exp (-2 * y ^ 2 / (N : ℝ))) := by
  exact ⟨Occupancy.lintegral_distinctCount μ,
    fun _ hβ0 hβ1 => ⟨Occupancy.mul_encard_le_lintegral_distinctCount μ,
      Occupancy.lintegral_distinctCount_le_tsum_rpow μ hβ0 hβ1⟩,
    fun _ ν mult hmem hmult _ hβ0 hβ1 =>
      Occupancy.lintegral_distinctCount_le_sum_mult_rpow μ ν mult hmem hmult hβ0 hβ1,
    Occupancy.variance_distinctCount_le μ,
    fun _ hy => Occupancy.measure_abs_sub_integral_distinctCount_ge_le μ hy⟩

/-- **E-II-18** (II.18, the discovery law of a priced grammar). At every priced grammar (and
every cut law) and start `s`, draws i.i.d. from the law: (a) *unconditional ceiling:* for `β ∈
(β*, 1)`, `ν(x) ≤ x^β Y_β(s)` and `(1 − e^{−1}) ν(N) ≤ 𝔼 U(N) ≤ N^β Y_β(s)`; almost surely `lim
sup_N ln U(N)/ln N ≤ β*`; (b) under (CReg), `ln U(N)/ln N → β*` almost surely; (c) (CReg) holds
at every priced grammar (II.19(b)), so the limit arm holds with no hypothesis, and both are stated
here; (d) if `b > 0`, a cyclic component is reachable and (RV) holds, `U(N)/ν(N) → Γ(1 − β*)`
almost surely. Without (RV) the ratio in (d) need not converge:
`witness_discoveryRatioJumpGrammar_not_exists_limit` (W-II.18′).

Reading: `ν(x) ≤ x^β Y_β(s)` is read at horizons `x > 0` and the bounds on `𝔼 U(N)` at batch sizes
`N ≥ 1` (at `x ≤ 0`, `N = 0` the count is not a horizon: with finitely many derivations the
library's `ν(0)` is their number while `U(0) = 0`); `𝔼 U(N)` is the lower integral of the distinct
count of the first `N` draws; (CReg), (CR), (RV) are `CountingRegular`, `CensusRegularBelow`,
`CountingRegularlyVarying`; the probability measure conjunct makes the a.s. clauses non-vacuous. -/
theorem ae_tendsto_log_distinctCountUpto_discoveryExponent {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V)
    (hprod : G.Productive) (Q : G.ProdFun) (hQ : IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) (s : V) :
    IsProbabilityMeasure (G.derivationMeasure Q hQp s) ∧
    (∀ β : ℝ, G.discoveryExponent Q s < β → β < 1 →
      (∀ x : ℝ, 0 < x →
        (G.countingFunction Q s x : ℝ≥0∞) ≤ ENNReal.ofReal x ^ β * G.poweredSum Q β s) ∧
      ∀ N : ℕ, 1 ≤ N →
        ENNReal.ofReal (1 - Real.exp (-1)) * (G.countingFunction Q s N : ℝ≥0∞) ≤
            ∫⁻ ω, (Occupancy.distinctCount (ProbabilityTheory.Occupancy.prefixSample N ω) : ℝ≥0∞)
              ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s) ∧
          ∫⁻ ω, (Occupancy.distinctCount (ProbabilityTheory.Occupancy.prefixSample N ω) : ℝ≥0∞)
              ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s) ≤
            (N : ℝ≥0∞) ^ β * G.poweredSum Q β s) ∧
    (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s),
      limsup (fun N : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω) / Real.log
          N) atTop
        ≤ G.discoveryExponent Q s) ∧
    (G.CountingRegular Q s →
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s),
        Tendsto (fun N : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω)
            / Real.log N)
          atTop (𝓝 (G.discoveryExponent Q s))) ∧
    G.CountingRegular Q s ∧
    (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s),
      Tendsto (fun N : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω) / Real.log
          N)
        atTop (𝓝 (G.discoveryExponent Q s))) ∧
    (0 < G.censusGrowth Q s → ¬ Condensation.IsAcyclicBelow G s → G.CountingRegularlyVarying Q s →
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s),
        Tendsto (fun N : ℕ =>
            ProbabilityTheory.Occupancy.distinctCountUpto N ω / G.countingFunctionReal Q s N)
          atTop (𝓝 (Real.Gamma (1 - G.discoveryExponent Q s)))) := by
  exact ⟨BatchCollision.isProbabilityMeasure_derivationMeasure hQ hQp s,
      PricedDiscoveryLaw.batch_bounds hQ hQp s,
      PricedDiscoveryLaw.ae_limsup_log_distinctCountUpto_le hQ hQp s,
      PricedDiscoveryLaw.ae_tendsto_log_distinctCountUpto hQ hQp s,
      Skeleton.countingRegular_of_isDrawnRows hprod hQ s,
      Skeleton.ae_tendsto_log_distinctCountUpto_of_isDrawnRows hprod hQ hQp s,
      PricedDiscoveryLaw.ae_tendsto_distinctCountUpto_div_countingFunctionReal hQ hQp s⟩

/-- **W-II.18′** (the skeleton of the witness that E-II-18(d) needs (RV)): one rule `A`,
`A → a⟨A⟩ | b⟨A⟩ | e` (productions `0`, `1` the stays, `2` the exit; the terminals `a`, `b`, `e` are
not part of the skeleton). -/
def discoveryRatioJumpGrammar : Skeleton Unit where
  Production _ := Fin 3
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if p.val ≤ 1 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The shares of W-II.18′**: `(9/8, 9/8, 3/4)` on `A → a⟨A⟩ | b⟨A⟩ | e`. -/
noncomputable def discoveryRatioJumpGrammarShares : discoveryRatioJumpGrammar.ProdFun :=
  fun (_ : Unit) (p : Fin 3) => if p.val ≤ 1 then 9 / 8 else 3 / 4

/-- **E-II-18(d), witness W-II.18′** (II.18(d): without (RV), `U(N)/ν(N)` need not converge). On `A
→ a⟨A⟩ | b⟨A⟩ | e` at the unit charge and shares `(9/8, 9/8, 3/4)` (`Γ̄ = 2`, outputs
`(1/4, 1/4, 1/2)`): the grammar is admissible, `b > 0`, a cyclic component is reachable,
`β* = 1/2`, (RV) fails, and almost surely `U(N)/ν(N)` has no finite limit. Every hypothesis of
E-II-18(d) but (RV) holds, so (RV) cannot be dropped.

Reading: the priced grammar exists, and the values hold at every priced grammar with that charge
and those shares, from `A`; admissibility is `IsAdmissibleGrammar` at the unit charge (productive,
every rule reachable, charge positive); `b > 0` is `0 < P.censusGrowth ()`; "a cyclic component is
reachable" is `¬ Condensation.IsAcyclicBelow` as in E-II-18; (RV) is `CountingRegularlyVarying`;
`U(N)` is `ProbabilityTheory.Occupancy.distinctCountUpto N`, `ν(N)` is `countingFunctionReal`; "no
finite limit" is `¬ ∃ L : ℝ, Tendsto … (𝓝 L)`; the probability-measure conjunct makes the a.s.
clause non-vacuous. -/
theorem witness_discoveryRatioJumpGrammar_not_exists_limit :
    (∃ P : discoveryRatioJumpGrammar.PricedGrammar,
      P.charge = discoveryRatioJumpGrammar.unitCharge ∧ P.shares = discoveryRatioJumpGrammarShares)
          ∧
    discoveryRatioJumpGrammar.IsAdmissibleGrammar () discoveryRatioJumpGrammar.unitCharge ∧
    ∀ P : discoveryRatioJumpGrammar.PricedGrammar,
      P.charge = discoveryRatioJumpGrammar.unitCharge → P.shares = discoveryRatioJumpGrammarShares →
      (∀ p : Fin 3, P.output () p = if p.val ≤ 1 then 1 / 4 else 1 / 2) ∧ P.solvedCharge () = 2 ∧
      0 < P.censusGrowth () ∧ ¬ Condensation.IsAcyclicBelow discoveryRatioJumpGrammar () ∧
      P.discoveryExponent () = 1 / 2 ∧ ¬ P.CountingRegularlyVarying () ∧
      IsProbabilityMeasure (P.derivationMeasure ()) ∧
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P.derivationMeasure ()),
        ¬ ∃ L : ℝ, Tendsto (fun N : ℕ =>
            ProbabilityTheory.Occupancy.distinctCountUpto N ω / P.countingFunctionReal () N)
          atTop (𝓝 L) := by
  exact PricedGrammars.DiscoveryRatioJump.discovery_ratio_jump_witness

/-- **E-II-19** (II.19, the counting exponent without census regularity). At every priced
grammar (and every cut law) and start `s`: (a) `lim sup_{x→∞} ln ν(x)/ln x = β*`
with no hypothesis on `Der(s)`, and almost surely `lim sup_N ln U(N)/ln N = β*`. (b) `lim inf_{x→∞}
ln ν(x)/ln x ≥ β*`, so the limit exists and equals `β*`, (CReg) holds, and `ln U(N)/ln N → β*`
almost surely — with no hypothesis beyond admissibility.

Reading: (a) carries no hypothesis on `Der(s)` (a finite one leaves both sides `0`); the real
`limsup`
is over `x : ℝ → ∞` (the ratio is eventually in `[0, 1]`); the probability-measure conjunct makes
the a.s. clause non-vacuous. -/
theorem limsup_log_countingFunction_eq_discoveryExponent {V : Type*} [Fintype V] [DecidableEq V] (G
    : Skeleton V)
    (hprod : G.Productive) (Q : G.ProdFun) (hQ : IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) (s : V) :
    IsProbabilityMeasure (G.derivationMeasure Q hQp s) ∧
    (limsup (fun x : ℝ => Real.log (G.countingFunction Q s x) / Real.log x) atTop =
      G.discoveryExponent Q s) ∧
    (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s),
      limsup (fun N : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω) / Real.log
          N) atTop
        = G.discoveryExponent Q s) ∧
    (G.discoveryExponent Q s ≤
        liminf (fun x : ℝ => Real.log (G.countingFunction Q s x) / Real.log x) atTop) ∧
    Tendsto (fun x : ℝ => Real.log (G.countingFunction Q s x) / Real.log x) atTop
      (𝓝 (G.discoveryExponent Q s)) ∧
    G.CountingRegular Q s ∧
    (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s),
      Tendsto (fun N : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω) / Real.log
          N)
        atTop (𝓝 (G.discoveryExponent Q s))) := by
  exact ⟨BatchCollision.isProbabilityMeasure_derivationMeasure hQ hQp s,
    CountingExponentLimsup.limsup_log_countingFunction_div_log hQ s,
    CountingExponentLimsup.ae_limsup_log_distinctCountUpto_eq hQ hQp s,
    Skeleton.le_liminf_log_countingFunction_div_log_of_isDrawnRows hprod hQ s,
    Skeleton.tendsto_log_countingFunction_div_log_of_isDrawnRows hprod hQ s,
    Skeleton.countingRegular_of_isDrawnRows hprod hQ s,
    Skeleton.ae_tendsto_log_distinctCountUpto_of_isDrawnRows hprod hQ hQp s⟩

/-- **E-II-20** (II.20(a), (b), (d), exponent bounds from the decay rate and the non-degeneracy;
ties). At every priced grammar (and every cut law) and
start `s`: (a) where `𝒫′` exists, `h(β) ∈ [0, b]` and `h′ = −β𝒫″ ≤ 0`; when a cyclic component is
reachable, `h(β) ≥ 𝒫(1) − b_∞ ≥ 0` for `β ∈ [0, 1]`, with `b_∞` the asymptotic slope of `𝒫`; if `𝒫`
is twice differentiable on `[1, 1+η)` with `𝒫″(1) > 0` (right-continuous), then `h(1) > 0`; if `𝒫`
is differentiable at `β* ∈ (0,1)`, `h(β*) = β* λ(β*) > 0`; (b) if `b > 0`: `𝒫` is
finite at every real `β`, and convex, nonincreasing and continuous on `[0,∞)`,
the left tangent at `1` lies below `𝒫` on `[0,1]`,
`h_− ≥ 0`, `λ(1) ≥ r > 0`, and `β* ≥ h_−/(h_− + r) = 1 − r/λ(1)`; (d) *ties:* if `𝒫 = max_i f_i` on
a left neighbourhood of `1` for finitely many `f_i` differentiable at `1` with `f_i(1) = 𝒫(1)`, then
`𝒫′_−(1) = min_i f_i′(1)` and `h_− = max_i (f_i(1) − f_i′(1))`. Clause (c) is
`tendsto_discoveryExponent_atTop_one`; W-II.20 (the curvature hypothesis cannot be dropped) is
`witness_tiedBranchGrammar_tangentIntercept_eq_zero`; the witness that `h ≥ 𝒫(1) − b_∞` fails for
large `β` is `witness_slopeGapGrammar_tangentIntercept_lt`. Without differentiability at
`β* ∈ (0,1)`, the one-sided forms `−β* 𝒫′_±(β*) ∈ (0, b]` hold by convexity (stated here). The
uniform bound of (c) cannot be dropped entirely: `witness_rigidSelfLoop_discoveryExponent_eq_zero`;
nor weakened to positivity at every `k`: `witness_slopeGapGrammar_tendsto_discoveryExponent_zero`.

Reading: `𝒫 = realPressure` (junk `0` at `⊥`), so "where `𝒫′` exists" carries the pressure real near
`β`; the orders are `β ≥ 0` (II.D8's range; `h′ ≤ 0` fails for `β < 0`),
except in (b)'s finiteness, which is at every real `β`; `b_∞ := lim_{β→∞} 𝒫(β)/β`,
asserted to exist; "twice differentiable on `[1, 1+η)`" is within-set differentiability of `𝒫` and
of its within-set derivative, `𝒫″` the within-set second derivative; `r = −𝒫(1)` (`sizeDecayRate` in
`EReal`, equated with the real value); `λ(1) = leftSlopeAtOne`, `λ(β*) = slopeAtExponent`,
`h_− = leftTangentIntercept`; `𝒫′_±` are `ConvexPressure.rightDeriv`, `leftDeriv`; finitely many
`f_i` are indexed by `Fin (n+1)`.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem discoveryExponent_bounds_of_tangentIntercept {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (s : V) :
    (∀ β d : ℝ, 0 ≤ β →
      (∀ᶠ β' in 𝓝 β, G.pressure Q s β' ≠ ⊥ ∧ G.pressure Q s β' ≠ ⊤) →
      HasDerivAt (G.realPressure Q s) d β →
      0 ≤ G.tangentIntercept Q s β ∧ (G.tangentIntercept Q s β : EReal) ≤ G.censusGrowth Q s) ∧
    (∀ β d₂ : ℝ, 0 ≤ β →
      (∀ᶠ β' in 𝓝 β, (G.pressure Q s β' ≠ ⊥ ∧ G.pressure Q s β' ≠ ⊤) ∧
        DifferentiableAt ℝ (G.realPressure Q s) β') →
      HasDerivAt (deriv (G.realPressure Q s)) d₂ β →
      HasDerivAt (G.tangentIntercept Q s) (-β * d₂) β ∧ -β * d₂ ≤ 0) ∧
    (¬ Condensation.IsAcyclicBelow G s → ∃ bInf : ℝ,
      Tendsto (fun β => G.realPressure Q s β / β) atTop (𝓝 bInf) ∧
      0 ≤ G.realPressure Q s 1 - bInf ∧
      ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ d : ℝ, HasDerivAt (G.realPressure Q s) d β →
        G.realPressure Q s 1 - bInf ≤ G.tangentIntercept Q s β) ∧
    (∀ η : ℝ, 0 < η →
      (∀ β ∈ Set.Ico (1 : ℝ) (1 + η), G.pressure Q s β ≠ ⊥ ∧ G.pressure Q s β ≠ ⊤) →
      DifferentiableOn ℝ (G.realPressure Q s) (Set.Ico 1 (1 + η)) →
      DifferentiableOn ℝ (derivWithin (G.realPressure Q s) (Set.Ico 1 (1 + η)))
        (Set.Ico 1 (1 + η)) →
      0 < derivWithin (derivWithin (G.realPressure Q s) (Set.Ico 1 (1 + η))) (Set.Ico 1 (1 + η)) 1 →
      ContinuousWithinAt
        (derivWithin (derivWithin (G.realPressure Q s) (Set.Ico 1 (1 + η))) (Set.Ico 1 (1 + η)))
        (Set.Ico 1 (1 + η)) 1 →
      0 < G.tangentIntercept Q s 1) ∧
    (0 < G.discoveryExponent Q s → G.discoveryExponent Q s < 1 →
      DifferentiableAt ℝ (G.realPressure Q s) (G.discoveryExponent Q s) →
      G.tangentIntercept Q s (G.discoveryExponent Q s) =
          G.discoveryExponent Q s * G.slopeAtExponent Q s ∧
        0 < G.discoveryExponent Q s * G.slopeAtExponent Q s) ∧
    (0 < G.discoveryExponent Q s → G.discoveryExponent Q s < 1 →
      (0 < -G.discoveryExponent Q s *
          ConvexPressure.rightDeriv (G.realPressure Q s) (G.discoveryExponent Q s) ∧
        ((-G.discoveryExponent Q s *
          ConvexPressure.rightDeriv (G.realPressure Q s) (G.discoveryExponent Q s) : ℝ) : EReal) ≤
          G.censusGrowth Q s) ∧
      0 < -G.discoveryExponent Q s *
          ConvexPressure.leftDeriv (G.realPressure Q s) (G.discoveryExponent Q s) ∧
        ((-G.discoveryExponent Q s *
          ConvexPressure.leftDeriv (G.realPressure Q s) (G.discoveryExponent Q s) : ℝ) : EReal) ≤
          G.censusGrowth Q s) ∧
    (0 < G.censusGrowth Q s →
      (∀ β : ℝ, G.pressure Q s β ≠ ⊥ ∧ G.pressure Q s β ≠ ⊤) ∧
      ConvexOn ℝ (Set.Ici 0) (G.realPressure Q s) ∧
      AntitoneOn (G.realPressure Q s) (Set.Ici 0) ∧
      ContinuousOn (G.realPressure Q s) (Set.Ici 0) ∧
      (∀ β ∈ Set.Icc (0 : ℝ) 1, G.realPressure Q s 1 +
          ConvexPressure.leftDeriv (G.realPressure Q s) 1 * (β - 1) ≤ G.realPressure Q s β) ∧
      0 ≤ G.leftTangentIntercept Q s ∧
      G.sizeDecayRate Q s = ((-G.realPressure Q s 1 : ℝ) : EReal) ∧
      0 < -G.realPressure Q s 1 ∧ -G.realPressure Q s 1 ≤ G.leftSlopeAtOne Q s ∧
      G.leftTangentIntercept Q s / (G.leftTangentIntercept Q s + -G.realPressure Q s 1) ≤
        G.discoveryExponent Q s ∧
      G.leftTangentIntercept Q s / (G.leftTangentIntercept Q s + -G.realPressure Q s 1) =
        1 - -G.realPressure Q s 1 / G.leftSlopeAtOne Q s) ∧
    ∀ (n : ℕ) (f : Fin (n + 1) → ℝ → ℝ),
      (∀ᶠ β in 𝓝[≤] (1 : ℝ),
        G.realPressure Q s β = Finset.univ.sup' Finset.univ_nonempty (fun i => f i β)) →
      (∀ i, DifferentiableAt ℝ (f i) 1) → (∀ i, f i 1 = G.realPressure Q s 1) →
      ConvexPressure.leftDeriv (G.realPressure Q s) 1 =
          Finset.univ.inf' Finset.univ_nonempty (fun i => deriv (f i) 1) ∧
        G.leftTangentIntercept Q s =
          Finset.univ.sup' Finset.univ_nonempty (fun i => f i 1 - deriv (f i) 1) := by
  exact ⟨fun β d hβ hev hd => ⟨tangentIntercept_nonneg_of_eventually_finite hQ hβ hev hd,
      tangentIntercept_le_censusGrowth_of_eventually_finite hQ hβ hev⟩,
      fun β d₂ hβ hev hd₂ =>
      hasDerivAt_tangentIntercept_of_isDrawnRows hQ hβ hev hd₂, fun hcyc =>
      exists_asymptSlope_le_tangentIntercept_of_isDrawnRows hQ hcyc, fun η hη hfin hdiff
      hdiff₂ hpos hcont => tangentIntercept_one_pos_of_curvature_of_isDrawnRows hQ hη hfin
      hdiff hdiff₂ hpos hcont, fun h0 h1 hdiff => tangentIntercept_discoveryExponent_of_isDrawnRows
      hQ h0 h1 hdiff,
      fun h0 h1 => discoveryExponent_mul_slope_pos_of_isDrawnRows hQ h0
      h1, fun hb => pressure_shape_of_censusGrowth_pos_of_isDrawnRows hQ hb, fun n f hev hd
      hval => leftTangentIntercept_of_tie n f hev hd hval⟩

/-- **W-II.20(a), large `β`** (the skeleton of the second witness of E-II-20(a)): one rule `A` with
two stays and one exit, `A → ⟨A⟩ | ⟨A⟩ | ε` (productions `0`, `1` stays, `2` exit); the
grammar of W-II.18′ again. -/
abbrev slopeGapGrammar : Skeleton Unit := discoveryRatioJumpGrammar

/-- **E-II-20, witness for the asymptotic-slope bound** (II.20(a): the bound `h ≥ 𝒫(1) − b_∞` fails
for large `β`). One linear rule with stay outputs `(0.6, 0.3)` and exit `0.1` has
`𝒫(1) − b_∞ ≈ 0.405` but `h(3) ≈ 0.349`.

Reading: the outputs are the exact rationals `3/5`, `3/10`, `1/10`; at every positive charge a
priced grammar with those rows exists (I.21(a)), and the conclusions hold at every priced grammar
with those rows, from `A`; `b_∞` is asserted to exist as the limit of `𝒫(β)/β`; `≈ x` (three
decimals) is `|· − x| < 10⁻³`, and the failure is `h(3) < 𝒫(1) − b_∞`. -/
theorem witness_slopeGapGrammar_tangentIntercept_lt :
    (∀ γ : slopeGapGrammar.ProdFun, slopeGapGrammar.IsPositiveCharge γ →
      ∃ P : slopeGapGrammar.PricedGrammar, P.charge = γ ∧
        ∀ p : Fin 3, P.output () p =
          if p.val = 0 then 3 / 5 else if p.val = 1 then 3 / 10 else 1 / 10) ∧
    ∀ P : slopeGapGrammar.PricedGrammar,
      (∀ p : Fin 3, P.output () p =
        if p.val = 0 then 3 / 5 else if p.val = 1 then 3 / 10 else 1 / 10) →
      ∃ bInf : ℝ, Tendsto (fun β : ℝ => P.realPressure () β / β) atTop (𝓝 bInf) ∧
        |P.realPressure () 1 - bInf - 0.405| < 1 / 1000 ∧
        |P.tangentIntercept () 3 - 0.349| < 1 / 1000 ∧
        P.tangentIntercept () 3 < P.realPressure () 1 - bInf := by
  exact SlopeGapWitness.slope_gap_witness

/-- **E-II-20(c)** (II.20(c)). Along any family of
priced grammars (no common skeleton) with `r_k → 0` and `h_{−,k} ≥ h_− > 0` eventually,
`β*_k → 1`.

Reading: the family is a sequence of skeletons on rule types `V k` with the rows of a drawn law on
each (`IsDrawnRows`) and starts `s k`; `r_k → 0` in `EReal`; "`h_{−,k} ≥ h_− > 0` eventually" is a
fixed `h > 0` that is at most `h_{−,k}` for all large `k`.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem tendsto_discoveryExponent_atTop_one {V : ℕ → Type u} [∀ k, Fintype (V k)] [∀ k, DecidableEq
    (V k)]
    (G : ∀ k, Skeleton (V k))
    (Q : ∀ k, (G k).ProdFun) (hQ : ∀ k, IsDrawnRows (G k) (Q k)) (s : ∀ k, V k) (h : ℝ)
    (hh : 0 < h) (hr : Tendsto (fun k => (G k).sizeDecayRate (Q k) (s k)) atTop (𝓝 0))
    (hgap : ∀ᶠ k in atTop, h ≤ (G k).leftTangentIntercept (Q k) (s k)) :
    Tendsto (fun k => (G k).discoveryExponent (Q k) (s k)) atTop (𝓝 1) := by
  exact Skeleton.tendsto_discoveryExponent_atTop_one G Q hQ s hh hr hgap

/-- **The rigid cyclic component** (the skeleton of the witness that E-II-20(c) needs its uniform
bound): one rule `A`, `A → ⟨A⟩ | ε` (productions `true`, `false`); the grammar of W-II.4 again. -/
abbrev rigidSelfLoop : Skeleton Unit := stayGrammar

/-- **E-II-20(c), complement witness** (II.20(c): the uniform bound cannot be dropped entirely). A
rigid reach has `r_k → 0`, `h_− = 0`, `β* = 0` (II.16(b)): on the rigid cyclic component
`A → ⟨A⟩ | ε`, priced grammars whose stay output tends to `1` exist, and along every such sequence
`r_k → 0` while `h_{−,k} = 0` and `β*_k = 0` for every `k`.

Reading: the clause names no concrete family; the rigid cyclic component `A → ⟨A⟩ | ε` is the
smallest rigid reach, and the sequence is any sequence of priced grammars on it (charges and shares
varying) whose stay output tends to `1`. -/
theorem witness_rigidSelfLoop_discoveryExponent_eq_zero :
    (∃ P : ℕ → rigidSelfLoop.PricedGrammar,
      Tendsto (fun k => (P k).output () true) atTop (𝓝 1)) ∧
    ∀ P : ℕ → rigidSelfLoop.PricedGrammar,
      Tendsto (fun k => (P k).output () true) atTop (𝓝 1) →
      Tendsto (fun k => (P k).sizeDecayRate ()) atTop (𝓝 0) ∧
      (∀ k, (P k).leftTangentIntercept () = 0) ∧ ∀ k, (P k).discoveryExponent () = 0 := by
  exact RigidSelfLoopWitness.rigid_selfLoop_intercept_witness

/-- **The law of W-II.20(c)** (witness data local to this file; II.20(c)′): on the one-rule skeleton
`slopeGapGrammar` (`A → ⟨A⟩ | ⟨A⟩ | ε`), the rows `(1 − ε − δ, δ, ε)` with `δ = e^{−1/ε²}`
(production `0` the first stay, `1` the second, `2` the exit). -/
noncomputable def slopeGapGrammarLaw (ε : ℝ) : slopeGapGrammar.ProdFun :=
  fun (_ : Unit) (p : Fin 3) =>
    if p.val = 0 then 1 - ε - Real.exp (-1 / ε ^ 2)
    else if p.val = 1 then Real.exp (-1 / ε ^ 2) else ε

/-- **E-II-20(c)′, pointwise witness W-II.20(c)** (II.20(c)′, the complement of II.20(c): the
uniform bound cannot be weakened to positivity at every `k`). One linear rule with two stays and one
exit, at the pricing (I.21(a)) whose rows are `(a, δ, ε)`, `a = 1 − ε − δ`, `δ = e^{−1/ε²}`: `𝒫(β) =
ln(a^β + δ^β)`, so `r = −𝒫(1) = −ln(1 − ε)`, `h_− > 0` (the entropy of the two stays), `b = ln 2`,
and `√a + √δ < 1`, hence `β* ≤ 1/2`; as `ε ↓ 0`, `r → 0`, `h_− → 0` and `β* → 0`. Pointwise
non-degeneracy does not force linear discovery; the uniform bound of (c) does. A witness grammar,
not a claim about a class.

Reading: the family `ε_k ↓ 0` is read as the parameter `ε ∈ (0, 1/2)` with limits along
`ε → 0⁺` (every sequence `ε_k ↓ 0` then has them); "for small `ε`" is given the threshold `1/2`,
on which `a > 0` and `√a + √δ < 1` both hold (`√δ < ε/2` there); at every positive charge a priced
grammar with those rows exists, and the conclusions are read on the rows themselves
(`G.pressure`, `sizeDecayRate`, `leftTangentIntercept`, `censusGrowth`, `discoveryExponent`
depend on the rows only), from `A`, for every real `β`; "the entropy of the two stays" is the
Shannon entropy (`Real.negMulLog`) of `(a, δ)/(a + δ)`; `r` and `b` are `EReal` values. -/
theorem witness_slopeGapGrammar_tendsto_discoveryExponent_zero :
    (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ γ : slopeGapGrammar.ProdFun,
      slopeGapGrammar.IsPositiveCharge γ →
        ∃ P : slopeGapGrammar.PricedGrammar, P.charge = γ ∧ P.output = slopeGapGrammarLaw ε) ∧
    (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (∀ β : ℝ, slopeGapGrammar.pressure (slopeGapGrammarLaw ε) () β =
        ((Real.log ((1 - ε - Real.exp (-1 / ε ^ 2)) ^ β + Real.exp (-1 / ε ^ 2) ^ β) : ℝ) :
          EReal)) ∧
      slopeGapGrammar.sizeDecayRate (slopeGapGrammarLaw ε) () =
        ((-Real.log (1 - ε) : ℝ) : EReal) ∧
      slopeGapGrammar.leftTangentIntercept (slopeGapGrammarLaw ε) () =
        Real.negMulLog ((1 - ε - Real.exp (-1 / ε ^ 2)) / (1 - ε)) +
          Real.negMulLog (Real.exp (-1 / ε ^ 2) / (1 - ε)) ∧
      0 < slopeGapGrammar.leftTangentIntercept (slopeGapGrammarLaw ε) () ∧
      slopeGapGrammar.censusGrowth (slopeGapGrammarLaw ε) () = ((Real.log 2 : ℝ) : EReal) ∧
      Real.sqrt (1 - ε - Real.exp (-1 / ε ^ 2)) + Real.sqrt (Real.exp (-1 / ε ^ 2)) < 1 ∧
      slopeGapGrammar.discoveryExponent (slopeGapGrammarLaw ε) () ≤ 1 / 2) ∧
    Tendsto (fun ε => slopeGapGrammar.sizeDecayRate (slopeGapGrammarLaw ε) ())
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε => slopeGapGrammar.leftTangentIntercept (slopeGapGrammarLaw ε) ())
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε => slopeGapGrammar.discoveryExponent (slopeGapGrammarLaw ε) ())
      (𝓝[>] 0) (𝓝 0) := by
  exact PointwiseInterceptWitness.pointwise_witness

/-- **W-II.20** (the skeleton of the witness of E-II-20(a)): rules `S = 0`, `A = 1`, `B = 2`;
`S → ⟨A⟩ | ⟨B⟩` (productions `0, 1`), `A → ⟨A⟩ | ε` (`0, 1`),
`B → b_1⟨B⟩ | b_2⟨B⟩ | e_1 | e_2 | e_3` (`0, 1` stays, `2, 3, 4` exits). -/
def tiedBranchGrammar : Skeleton (Fin 3) where
  Production R := Fin (![2, 2, 5] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S :=
    if (R = 0 ∧ p.val = 0 ∧ S = 1) ∨ (R = 0 ∧ p.val = 1 ∧ S = 2) ∨ (R = 1 ∧ p.val = 0 ∧ S = 1) ∨
      (R = 2 ∧ p.val ≤ 1 ∧ S = 2) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **E-II-20, witness W-II.20** (II.20(a) complement: the curvature hypothesis cannot be dropped).
On `S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩ | ε`, `B → b_1⟨B⟩ | b_2⟨B⟩ | e_1 | e_2 | e_3`, at the share
vector (I.21(a)) whose rows are `(θ_A, 1 − θ_A)` and `(θ_B/2, θ_B/2, (1 − θ_B)/3 ×3)`,
`θ_A > θ_B`: `𝒫(β) = max(β ln θ_A, ln 2 + β ln(θ_B/2))`, so `b = ln 2 > 0`, `𝒫` is affine near `1`
and `h(1) = 0`.

Reading: `0 < θ_B < θ_A < 1`; at every positive charge such a priced grammar exists (the row of `S`
is left free, as the clause leaves it), and the conclusions hold at every priced grammar with
those rows, from `S`, for every real `β`. -/
theorem witness_tiedBranchGrammar_tangentIntercept_eq_zero (θA θB : ℝ) (h0 : 0 < θB) (h1 : θB < θA)
    (h2 : θA < 1) :
    (∀ γ : tiedBranchGrammar.ProdFun, tiedBranchGrammar.IsPositiveCharge γ →
      ∃ P : tiedBranchGrammar.PricedGrammar, P.charge = γ ∧
        (∀ p, P.output 1 p = if p.val = 0 then θA else 1 - θA) ∧
        ∀ p, P.output 2 p = if p.val ≤ 1 then θB / 2 else (1 - θB) / 3) ∧
    ∀ P : tiedBranchGrammar.PricedGrammar,
      (∀ p, P.output 1 p = if p.val = 0 then θA else 1 - θA) →
      (∀ p, P.output 2 p = if p.val ≤ 1 then θB / 2 else (1 - θB) / 3) →
      (∀ β : ℝ, P.pressure 0 β =
        ((max (β * Real.log θA) (Real.log 2 + β * Real.log (θB / 2)) : ℝ) : EReal)) ∧
      P.censusGrowth 0 = ((Real.log 2 : ℝ) : EReal) ∧
      (∀ᶠ β in 𝓝 (1 : ℝ), P.realPressure 0 β = β * Real.log θA) ∧
      P.tangentIntercept 0 1 = 0 := by
  exact TiedBranchWitness.tied_branch_intercept_witness θA θB h0 h1 h2

/-- **W-II.21b, linear** (the second skeleton of the witness of E-II-21(f)): one rule `A`,
`A → ε | ⟨A⟩` (production `true` the exit, `false` the stay). -/
def loopExit : Skeleton Unit where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if p then 0 else 1
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **E-II-22(a)** (II.22(a), the pressure by components). At every priced grammar (and every
cut law) and start `s`: at every order `β`, the component pressure `𝒫_C(β)` is the same at every
rule of a cyclic component `C` — every rule of `C` realises it — and `𝒫(β) = max_C 𝒫_C(β)` over the
cyclic components reachable from `s`, the maximum being attained (a dominant component exists
whenever a cyclic component is reachable, II.D12), and `𝒫(β) = −∞` when none is reachable.

Reading: `𝒫_C = componentPressure`, the choice-free supremum over the rules of `C` of the library
per-rule `pressure` (no representative rule is chosen and none is available: the rules of a
component carry no order); "the same at every rule of `C`" is therefore rendered as: the pressure at
every rule of `C` equals that supremum. Rule-independence is intrinsic to `C`, so no reachability is
assumed for the first clause. `max_C` over the reachable cyclic components is the `EReal` `⨆` over
`{C | ∃ R ∈ C, R ∈ Condensation.downClosure G s}` (the library reading of "reachable from `s`", the
start itself counting), which is `⊥ = −∞` on the empty index, so the value when none is reachable is
the same equation read on an empty reach; it is also stated on its own through the library
`Condensation.IsAcyclicBelow`. Attainment is `∃ C, IsLowestDominantComponent Q s C β`: a lowest
dominant component exists (a dominant component below which no other is dominant), so clause (b),
which is about every lowest dominant component, always has one to speak of. A dominant component is
by definition reachable from `s`. -/
theorem pressure_eq_iSup_reachable_componentPressure {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (hprod : G.Productive) (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (s : V) :
    (∀ (C : G.CycComponent) (β : ℝ), ∀ R ∈ C.1, G.pressure Q R β = G.componentPressure Q C β) ∧
    (∀ β : ℝ, G.pressure Q s β =
      ⨆ C ∈ {C : G.CycComponent | ∃ R ∈ C.1, R ∈ Condensation.downClosure G s},
        G.componentPressure Q C β) ∧
    (¬ Condensation.IsAcyclicBelow G s →
      ∀ β : ℝ, ∃ C : G.CycComponent, G.IsLowestDominantComponent Q s C β) ∧
    (Condensation.IsAcyclicBelow G s → ∀ β : ℝ, G.pressure Q s β = ⊥) := by
  exact ⟨fun C β _ hR => pressure_eq_componentPressure_of_isDrawnRows hprod hQ C β hR,
      fun β
      => pressure_eq_iSup_componentPressure_of_isDrawnRows hprod hQ s β, fun h β =>
      exists_isLowestDominantComponent_of_isDrawnRows hprod hQ h β, fun h β =>
      pressure_eq_bot_of_isAcyclicBelow_of_isDrawnRows hprod hQ h β⟩

/-- **E-II-22(b)** (II.22(b), growth along the occupied residues). At every priced grammar
(and every cut law) and start `s`, at every order `β ≥ 0` at which `𝒫(β)` is finite: at every lowest
dominant component `C` at `β`, the span of `C` is positive, and at every rule `R` of `C` the span
read at `R` is that span, some size from `s` occupies `R`, and above some threshold the sizes whose
residue mod the span is occupied — a set with bounded gaps — carry the convergence
`n⁻¹ ln S_n(β) → 𝒫(β)`.

Reading: "finite" is `𝒫(β) ≠ ⊥` and `≠ ⊤`. "A lowest dominant component" is read universally: the
conclusion holds at every `C` with `IsLowestDominantComponent Q s C β` (two incomparable ones may
exist; that there is at least one is `exists_isLowestDominantComponent`). The rule whose occupied
residues are used is also read universally, over every `R ∈ C`: `occupiedResidues` and
`occupiedClasses` name a rule, because a derivation from `s` may enter `C` at one rule and never
meet another, and no rule of a component is distinguished. `ϖ_C` is the rule-free
`componentReturnSpan C` and the conjunct `returnSpan C R = componentReturnSpan C` is II.D12's "the
same at every rule of `C`", which makes the library `occupiedClasses C s R n₀` (residues mod
`returnSpan C R`) the clause's residues mod `ϖ_C` and excludes the modulus `0`. That `C` has a
return of positive size is `0 < componentReturnSpan C` (`Nonempty (CompletedReturn C R)` would say
nothing: the bare hole is a return of size `0` at every rule of `C`). Convergence
to `𝒫(β)` in `EReal` along `atTop ⊓ 𝓟 A` (`StrataConvergeAlong`) makes `S_n(β) > 0` at every large
`n` of `A`. -/
theorem exists_strataConvergeAlong_occupiedClasses {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (hprod : G.Productive) (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (s : V) :
    ∀ β : ℝ, 0 ≤ β → G.pressure Q s β ≠ ⊥ → G.pressure Q s β ≠ ⊤ →
      ∀ C : G.CycComponent, G.IsLowestDominantComponent Q s C β →
        0 < G.componentReturnSpan C.1 ∧
        ∀ R ∈ C.1, G.returnSpan C.1 R = G.componentReturnSpan C.1 ∧
          (G.occupiedSizes s R).Nonempty ∧
          ∃ n₀ : ℕ, HasBoundedGaps (G.occupiedClasses C.1 s R n₀) ∧
            G.StrataConvergeAlong Q s (G.occupiedClasses C.1 s R n₀) β := by
  exact fun β hβ hbot htop C hC => ⟨componentReturnSpan_pos_of_isLowestDominantComponent hprod hC,
      fun R hR => ⟨returnSpan_eq_componentReturnSpan_of_productive hprod C hR,
      occupiedSizes_nonempty_of_isLowestDominantComponent hprod hC hR,
      exists_hasBoundedGaps_strataConvergeAlong_of_isDrawnRows hprod hQ s β hβ hbot htop C
      hC
      R hR⟩⟩

/-- **E-II-22(b), the consequence** (II.22(b): census regularity holds, with no regularity
hypothesis). At every priced grammar (and every cut law) and start `s` whose census grows
and from which a cyclic component is reachable, census regularity in the sense of II.D10 holds.

Reading: (CR) is the library `CensusRegularBelow` — the census grows, a cyclic component is
reachable, and for every order in some interval `(β* − ρ, β*)`, `ρ > 0`, a set of sizes with bounded
gaps along which the strata converge to the pressure. No smoothness of `𝒫` at `β*` is asked, because
`𝒫` may have a corner there (`witness_cornerPressureGrammar_not_differentiableAt`). The hypotheses
are the clause's two and nothing else: `0 < b` is `0 < censusGrowth Q s` in `EReal` and "a cyclic
component is reachable from `s`" is `¬ Condensation.IsAcyclicBelow G s`. By this clause the results
that rest on (CR) carry no such hypothesis (E-II-18(c), E-II-24, E-V-19(b)). -/
theorem censusRegularBelow_of_censusGrowth_pos {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (hprod : G.Productive) (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (s : V) :
    0 < G.censusGrowth Q s → ¬ Condensation.IsAcyclicBelow G s → G.CensusRegularBelow Q s := by
  exact fun hgrow hcyc => Skeleton.censusRegularBelow_of_linearDominant G hprod Q hQ s
    (Skeleton.linearDominantReturnSumFloor G hprod Q hQ s) hgrow hcyc

/-- **E-II-22(c)** (II.22(c), corners of the pressure). At every priced grammar (and every cut law)
and start `s`, the pressure is convex and continuous where it is finite: on every convex set of
orders on which `𝒫` is finite, the real pressure is convex and continuous. That it need not be
differentiable at the discovery exponent `β*` is
`witness_cornerPressureGrammar_not_differentiableAt`; where this chapter reads the derivative of `𝒫`
at `β*` (E-II-20(a)), its existence is a hypothesis.

Reading: "where finite" is carried literally — an arbitrary convex set `I` of orders together with
the hypothesis that `𝒫` is neither `⊥` nor `⊤` on `I`; the conclusion is `ConvexOn ℝ I` and
`ContinuousOn … I` of the real reading `realPressure` (whose junk value `0` at `⊥`/`⊤` is excluded
on `I` by that hypothesis). Continuity is claimed on the whole of `I`, endpoints included, not only
on its interior: at the rows of a drawn law the strata obey `S_n(β') ≥ S_n(β) P_min^{(β'−β)n}` for
`β' ≥ β`, so `𝒫` is Lipschitz where finite. No hypothesis on the census growth is carried: none is
needed, and a reachable rigid cycle has `b = 0` with `𝒫` finite.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem convexOn_continuousOn_realPressure_of_finite {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (s : V) :
    ∀ I : Set ℝ, Convex ℝ I → (∀ β ∈ I, G.pressure Q s β ≠ ⊥ ∧ G.pressure Q s β ≠ ⊤) →
      ConvexOn ℝ I (G.realPressure Q s) ∧ ContinuousOn (G.realPressure Q s) I := by
  exact G.convexOn_continuousOn_realPressure_of_finite Q hQ s

/-- **W-II.22** (the skeleton of the witness of E-II-22(c)): rules `S = 0`, `A = 1`, `B = 2`,
`T = 3`; `S → ⟨A⟩ | ⟨B⟩` (productions `0, 1`), `A → a_1⟨A⟩ | a_2⟨A⟩ | e` (`0, 1` stays, `2` exit),
`B → b_1⟨B⟩⟨T⟩ | b_2⟨B⟩⟨T⟩ | f` (`0, 1` stays, `2` exit), `T → t` (`0`). -/
def cornerPressureGrammar : Skeleton (Fin 4) where
  Production R := Fin (![2, 3, 3, 1] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S :=
    if (R = 0 ∧ p.val = 0 ∧ S = 1) ∨ (R = 0 ∧ p.val = 1 ∧ S = 2) ∨
      (R = 1 ∧ p.val ≤ 1 ∧ S = 1) ∨ (R = 2 ∧ p.val ≤ 1 ∧ (S = 2 ∨ S = 3)) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **E-II-22(c), witness W-II.22** (II.22(c): the pressure need not be differentiable at the
discovery exponent). On `S → ⟨A⟩ | ⟨B⟩`, `A → a_1⟨A⟩ | a_2⟨A⟩ | e`,
`B → b_1⟨B⟩⟨T⟩ | b_2⟨B⟩⟨T⟩ | f`, `T → t`, at the share vector putting every stay of `A` and of `B`
at output `τ/2` (rows `(τ/2, τ/2, 1 − τ)`, `τ ∈ (0,1)`): the grammar is admissible and its law
subcritical, `{A}` and `{B}` are cyclic components, `𝒫_A(β) = ln 2 + β ln(τ/2)` and
`𝒫_B = 𝒫_A/2` (each stay of `B` carries one extra node), so `𝒫 = max(𝒫_A, 𝒫_A/2)` has the common
root `β* = ln 2 / ln(2/τ)` and a corner there: the left slope is `ln(τ/2)`, the right slope
`ln(τ/2)/2` — ratio `2` — and `𝒫` is not differentiable at `β*`.

Reading: `τ ∈ (0,1)` is carried as hypotheses; the rows of `A` and of `B` are named by their
outputs, the rows of `S` and of `T` left free as the clause leaves them (`T` has one production, so
its row is forced), and the existence clause is: at every positive charge a priced grammar with
those rows exists (I.21(a)). A cyclic component is the library `CycComponent`, a Finset of rules
with a
membership proof, so a claim about `{A}` is stated as `∃ C, C.1 = {1}` together with the conclusions
`∀ C, C.1 = {1} → …`: no membership proof is written inside a statement. `𝒫_A`, `𝒫_B` are
`componentPressure`, `𝒫` is the pressure from `S = 0`, `β*` is `discoveryExponent`, the common root
is `realPressure` vanishing there, and the one-sided slopes are `ConvexPressure.leftDeriv`,
`ConvexPressure.rightDeriv`. "In ratio two" is the pair of values, from which
`leftDeriv = 2 · rightDeriv` is arithmetic. -/
theorem witness_cornerPressureGrammar_not_differentiableAt (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (∀ γ : cornerPressureGrammar.ProdFun, cornerPressureGrammar.IsPositiveCharge γ →
      ∃ P : cornerPressureGrammar.PricedGrammar, P.charge = γ ∧
        (∀ p, P.output 1 p = if p.val ≤ 1 then τ / 2 else 1 - τ) ∧
        ∀ p, P.output 2 p = if p.val ≤ 1 then τ / 2 else 1 - τ) ∧
    (∃ C : cornerPressureGrammar.CycComponent, C.1 = {1}) ∧ (∃ C :
        cornerPressureGrammar.CycComponent, C.1 = {2}) ∧
    ∀ P : cornerPressureGrammar.PricedGrammar,
      (∀ p, P.output 1 p = if p.val ≤ 1 then τ / 2 else 1 - τ) →
      (∀ p, P.output 2 p = if p.val ≤ 1 then τ / 2 else 1 - τ) →
      cornerPressureGrammar.IsAdmissibleGrammar 0 P.charge ∧
      cornerPressureGrammar.IsSubcriticalLaw P.output ∧
      (∀ C : cornerPressureGrammar.CycComponent, C.1 = {1} → ∀ β : ℝ,
        cornerPressureGrammar.componentPressure P.output C β =
          ((Real.log 2 + β * Real.log (τ / 2) : ℝ) : EReal)) ∧
      (∀ C : cornerPressureGrammar.CycComponent, C.1 = {2} → ∀ β : ℝ,
        cornerPressureGrammar.componentPressure P.output C β =
          (((Real.log 2 + β * Real.log (τ / 2)) / 2 : ℝ) : EReal)) ∧
      (∀ β : ℝ, P.pressure 0 β =
        ((max (Real.log 2 + β * Real.log (τ / 2))
          ((Real.log 2 + β * Real.log (τ / 2)) / 2) : ℝ) : EReal)) ∧
      P.discoveryExponent 0 = Real.log 2 / Real.log (2 / τ) ∧
      P.realPressure 0 (Real.log 2 / Real.log (2 / τ)) = 0 ∧
      ConvexPressure.leftDeriv (P.realPressure 0) (Real.log 2 / Real.log (2 / τ)) =
        Real.log (τ / 2) ∧
      ConvexPressure.rightDeriv (P.realPressure 0) (Real.log 2 / Real.log (2 / τ)) =
        Real.log (τ / 2) / 2 ∧
      ¬ DifferentiableAt ℝ (P.realPressure 0) (Real.log 2 / Real.log (2 / τ)) := by
  exact CornerPressureWitness.corner_pressure_witness τ hτ0 hτ1

/-- **E-II-23** (II.23(a)–(d), the pricing-coordinate divergence criterion). At every priced grammar
(and every cut law) and start `s`, let `C` be a cyclic component reachable from `s` and `β ∈ (0,1)`.
(a) If `ρ(M_β|C) ≥ 1` then `Y_{β′}(s) = ∞` for every `β′ ≤ β`, so `β* ≥ β`. (b) The hypothesis can
hold only below order one: `M_β ≤ M` entrywise for `β ≥ 1`. (c) `β ↦ ρ(M_β|C)` is continuous and
strictly decreasing on `[0,1]`, from `ρ(M_0|C) ≥ 1` to `ρ(M|C) < 1`; so exactly one `β_C ∈ [0, 1]`
has `ρ(M_{β_C}|C) = 1`, and `β* ≥ max_C β_C` over reachable cyclic components. (d) *Sharpness by
shape:* on the path class `β* = max_C β_C`. The branching witness W-II.23 is
`witness_treeSkeleton_componentOrder_lt_discoveryExponent`. Strictness at every branching component
is `lt_discoveryExponent_of_isBranchingComponent`.

Reading: `M_β = poweredMatrix Q β`, `ρ(·|C) = componentRadius · C` (real spectral radius of the
principal block); "reachable" as in `zero_lt_censusGrowth_iff_not_isRigid`; `β_C` is stated as the
unique root in `[0, 1]` (`β_C = 0` exactly when `ρ(M_0|C) = 1`); `β* ≥ max_C β_C` is `β_C ≤ β*` for
every reachable cyclic `C`; (a) states the orders below `β` and `β` itself apart; (d) is: on the
path class with a reachable cyclic component, `β*` equals the root `β_C` of some reachable cyclic
`C`.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem poweredSum_eq_top_of_one_le_componentRadius_criterion {V : Type*} [Fintype V] [DecidableEq
    V] (G : Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (s : V) :
    (∀ C ∈ Condensation.cycComponents G, (∃ R ∈ C, R ∈ Condensation.downClosure G s) →
      ∀ β ∈ Set.Ioo (0 : ℝ) 1,
        1 ≤ componentRadius (G.poweredMatrix Q β) C →
          (∀ β' : ℝ, β' < β → G.poweredSum Q β' s = ⊤) ∧ G.poweredSum Q β s = ⊤ ∧
          β ≤ G.discoveryExponent Q s) ∧
    (∀ β : ℝ, 1 ≤ β → ∀ R S : V, G.poweredMatrix Q β R S ≤ G.meanMatrix Q R S) ∧
    (∀ C ∈ Condensation.cycComponents G, (∃ R ∈ C, R ∈ Condensation.downClosure G s) →
      ContinuousOn (fun β => componentRadius (G.poweredMatrix Q β) C) (Set.Icc 0 1) ∧
      StrictAntiOn (fun β => componentRadius (G.poweredMatrix Q β) C) (Set.Icc 0 1) ∧
      1 ≤ componentRadius (G.poweredMatrix Q 0) C ∧
      componentRadius (G.meanMatrix Q) C < 1 ∧
      (∃! βC : ℝ, βC ∈ Set.Icc (0 : ℝ) 1 ∧ componentRadius (G.poweredMatrix Q βC) C = 1) ∧
      ∀ βC ∈ Set.Icc (0 : ℝ) 1, componentRadius (G.poweredMatrix Q βC) C = 1 →
        βC ≤ G.discoveryExponent Q s) ∧
    (Condensation.IsPathClassFrom G s → ¬ Condensation.IsAcyclicBelow G s →
      ∃ C ∈ Condensation.cycComponents G, (∃ R ∈ C, R ∈ Condensation.downClosure G s) ∧
        ∃ βC ∈ Set.Icc (0 : ℝ) 1, componentRadius (G.poweredMatrix Q βC) C = 1 ∧
          G.discoveryExponent Q s = βC) := by
  exact ⟨fun C hC hCs β hβ hrho => ⟨fun β' hβ' =>
      PoweredDivergence.poweredSum_eq_top_of_lt_of_mem_Ioo hQ hC hCs hβ hrho hβ',
      PoweredDivergence.poweredSum_eq_top_of_one_le_componentRadius hQ hC hCs hβ.1.le hβ.2 hrho,
      PoweredDivergence.le_discoveryExponent_of_mem_Ioo hQ hC hCs hβ hrho⟩,
      fun β
      hβ R S => PoweredComponent.poweredMatrix_le_meanMatrix_of_isDrawnRows hQ hβ R S,
      fun C
      hC hCs => ⟨PoweredComponent.continuousOn_componentRadius_of_isDrawnRows hQ s C,
      PoweredComponent.strictAntiOn_componentRadius_of_isDrawnRows hQ hC,
      PoweredComponent.one_le_componentRadius_zero_of_isDrawnRows hQ hC,
      PoweredComponent.componentRadius_meanMatrix_lt_one_of_isDrawnRows hQ C,
      PoweredComponent.existsUnique_componentRadius_eq_one_of_isDrawnRows hQ hC, fun βC hβC
      hone => le_discoveryExponent_of_componentRadius_eq_one hQ hC hCs hβC hone⟩, fun hpath
      hcyc => PoweredDivergence.exists_componentOrder_eq_discoveryExponent hQ hpath hcyc⟩

/-- **W-II.23** (the skeleton of the witness of E-II-23(d)): one rule `A`,
`A → ⟨A⟩⟨A⟩ | ε` (productions `true`, `false`). -/
def treeGrammar : Skeleton Unit where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if p then 2 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **E-II-23, witness W-II.23** (II.23(d): off the path class the criterion can be strict).
On `A → ⟨A⟩⟨A⟩ | ε`, unit charge, equal shares:
`Γ̄ = (1 + √5)/2`, stay output `p = (3 − √5)/4`, `β_A = ln 2/ln(1/p) ≈ 0.419`, while
`β* = ln 4/ln(1/(p(1−p))) ≈ 0.742`.

Reading: the priced grammar exists and the values hold at every priced grammar with the unit charge
and equal shares; `β_A` is the root of `ρ(M_β|{A}) = 1`, stated by its value; strictness is
`β_A < β*`. -/
theorem witness_treeSkeleton_componentOrder_lt_discoveryExponent :
    (∃ P : treeGrammar.PricedGrammar,
      P.charge = treeGrammar.unitCharge ∧ P.shares = treeGrammar.equalShares) ∧
    ∀ P : treeGrammar.PricedGrammar,
      P.charge = treeGrammar.unitCharge → P.shares = treeGrammar.equalShares →
      P.solvedCharge () = (1 + Real.sqrt 5) / 2 ∧
      P.output () true = (3 - Real.sqrt 5) / 4 ∧
      componentRadius (P.poweredMatrix (Real.log 2 / Real.log (1 / ((3 - Real.sqrt 5) / 4))))
        {()} = 1 ∧
      P.discoveryExponent () = Real.log 4 /
        Real.log (1 / ((3 - Real.sqrt 5) / 4 * (1 - (3 - Real.sqrt 5) / 4))) ∧
      Real.log 2 / Real.log (1 / ((3 - Real.sqrt 5) / 4)) < P.discoveryExponent () := by
  exact ⟨BranchingDivergence.exists_pricedGrammar, fun P hc hs
      => ⟨BranchingDivergence.solvedCharge_eq P hc
      hs, BranchingDivergence.output_true_eq P hc hs,
          BranchingDivergence.componentRadius_componentOrder P hc
      hs, BranchingDivergence.discoveryExponent_eq P hc hs,
      BranchingDivergence.componentOrder_lt_discoveryExponent P hc hs⟩⟩
/-- **E-II-23(d), the branching components** (II.23(d); sharpness by shape).
At every priced grammar (and every cut law) and start `s`, off the path class the criterion is
strict at every branching component: `β* > β_C` for every cyclic component `C` reachable from `s` in
which some production references `C` at least twice. Hence `β* = max_C β_C` forces the maximum at a
component where no production references its own component twice. W-II.23
(`witness_treeSkeleton_componentOrder_lt_discoveryExponent`) is an instance.

Reading: objects as `poweredSum_eq_top_of_one_le_componentRadius_criterion` (`M_β = poweredMatrix Q
β`, `ρ(·|C) = componentRadius · C`, "reachable" as `Condensation.downClosure G s`, `β_C` the root in
`[0, 1]` of `ρ(M_β|C) = 1`, unique by `poweredSum_eq_top_of_one_le_componentRadius_criterion` (c));
"some production of `C` references `C` at least twice" is `Condensation.IsBranchingComponent G R` at
a rule `R` of `C` (some rule of `R`'s component carries a production with stay multiplicity at least
two; every rule of `C` has component `C`, so "some `R ∈ C`" and "every `R ∈ C`" agree); `β* =
G.discoveryExponent Q s`. "Off the path class" is not a hypothesis: a reachable branching component
already puts `s` off it. The consequence "`β* = max_C β_C` forces the maximum at a non-branching
component" is the contrapositive, not a further claim. Widened: productivity of
`G` (`hprod`) is not read. -/
theorem lt_discoveryExponent_of_isBranchingComponent {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (s : V) :
    ∀ C ∈ Condensation.cycComponents G, (∃ R ∈ C, R ∈ Condensation.downClosure G s) →
      (∃ R ∈ C, Condensation.IsBranchingComponent G R) →
      ∀ βC ∈ Set.Icc (0 : ℝ) 1, componentRadius (G.poweredMatrix Q βC) C = 1 →
        βC < G.discoveryExponent Q s := by
  exact fun C hC hCs hbr βC hβC hrho =>
    PoweredDivergence.lt_discoveryExponent_of_isBranchingComponent (s := s) (C := C) (βC := βC)
        hQ
      hC hCs hbr hβC hrho

/-! ### E. Stratum recursion; certificate and run -/

/-- **E-II-24** (II.24, the stratum recursion in pricing form).
At every priced grammar (and every cut law) and start `s`, for every real `β` and `n ≥ 1`:
`S^R_n(β) = Σ_p (m_p Γ̄(R)/(n_R Γ̄(p)))^β Σ_{n_1+…+n_k = n−1} Π_i S^{S_i}_{n_i}(β)` over the
references `S_1,…,S_k` of `p` (with multiplicity), `S^R_1(β) = Σ_{p terminal} P(p|R)^β`,
`S_n(β) = S^s_n(β)`. The certificate built on these sums over the grid II.D11 gives the counting
bound `ν(x) ≥ x^{cert(x)}` at every horizon `x > 1` at which a tuple of the grid qualifies, and
`cert(x) → β*` as `x → ∞` with no hypothesis, read at the floored certificate of II.D11.

Reading: `S^R_n = G.strataSum Q R n`; the row factor is `Q R p ^ β` in `ℝ≥0∞`, which at a priced
grammar is the pricing form `(m_p Γ̄(R)/(n_R Γ̄(p)))^β` definitionally (II.1(d)), and the
rows are positive, so the recursion holds at a negative order too; the compositions
`n_1+…+n_k = n−1` are the maps from the reference index `Σ_T Fin (c_p(T))` to `ℕ` summing to `n − 1`
(a countable sum); `S_n(β) = S^s_n(β)` is the same object read at the start, so nothing is stated;
`cert(x) = WideningGrid.flooredCertExponent` at the grid and these stratum sums — II.D11's reading,
the largest positive qualifying value and `0` otherwise, so the counting bound is stated under "a
tuple of the grid qualifies at `x`", as V.19(a) states it; the limit is stated on every grid, with
no census-regularity hypothesis: its lower half is V.19(b)'s `liminf_{x→∞} cert(x) ≥ β*`, and its
upper half holds because the certificate never exceeds the counting exponent `ln ν(x)/ln x`, whose
limit is `β*` (II.19). -/
theorem strataSum_recursion_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hprod : G.Productive) (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (s : V)
    (β : ℝ) :
    (∀ (R : V) (n : ℕ), 1 ≤ n →
      G.strataSum Q R n β =
        ∑ p : G.Production R, ENNReal.ofReal (Q R p) ^ β *
          ∑' f : {f : (Σ T : V, Fin (G.mult R p T)) → ℕ // ∑ i, f i = n - 1},
            ∏ i, G.strataSum Q i.1 (f.val i) β) ∧
    (∀ R : V, G.strataSum Q R 1 β =
      ∑ p : G.Production R, if ∀ T : V, G.mult R p T = 0 then ENNReal.ofReal (Q R p) ^ β else 0) ∧
    (∀ (grid : WideningGrid) (x : ℝ), 1 < x →
      (∃ p ∈ grid.gridTuples x, WideningGrid.Qualifies (G.strataSum Q s) x p) →
      x ^ grid.flooredCertExponent (G.strataSum Q s) x ≤ (G.countingFunction Q s x : ℝ)) ∧
    ∀ grid : WideningGrid, Tendsto (fun x : ℝ => grid.flooredCertExponent (G.strataSum Q s) x)
      atTop (𝓝 (G.discoveryExponent Q s)) := by
  exact ⟨fun R n hn => SelfLoopCensus.strataSum_root_split Q
        (Skeleton.isProperLaw_of_isDrawnRows hQ).1 β hn,
    fun R => SelfLoopCensus.strataSum_size_one Q
        (Skeleton.isProperLaw_of_isDrawnRows hQ).1 β R,
    fun grid x hx h =>
      CertificateFloor.rpow_flooredCertExponent_le_countingFunction hQ s grid
        hx h,
    fun grid => Skeleton.tendsto_flooredCertExponent_of_isDrawnRows hprod hQ s grid⟩

open RampBaseUniformWitness OneRuleTwoTerminalsWitness OneSizeStageWitness in
/-- **E-II-24, witness: a certificate at a finite horizon can lie above `β*`** (II.24). On
`S → a | b` at `(1/2, 1/2)`, admissible and priced at every positive charge, the law proper,
strictly positive and subcritical: `β* = 0`, and on every widening grid `cert(x) > β*` at every
large `x`.

Reading: the skeleton is `twoWordSkeleton` (one rule, two productions, no reference), the law
`evenLaw`; `cert(x) = WideningGrid.flooredCertExponent` at the grid and the stratum sums, as in
`strataSum_recursion_of_isDrawnRows`. -/
theorem witness_twoWord_discoveryExponent_lt_cert :
    (∀ γ : twoWordSkeleton.ProdFun, twoWordSkeleton.IsPositiveCharge γ →
      twoWordSkeleton.IsAdmissibleGrammar () γ ∧
        ∃ P : twoWordSkeleton.PricedGrammar, P.charge = γ ∧ P.output = evenLaw) ∧
    twoWordSkeleton.IsProperLaw evenLaw ∧ twoWordSkeleton.IsPositiveLaw evenLaw ∧
    twoWordSkeleton.IsSubcriticalLaw evenLaw ∧
    ∀ g : WideningGrid, twoWordSkeleton.discoveryExponent evenLaw () = 0 ∧
      ∀ᶠ x in atTop, twoWordSkeleton.discoveryExponent evenLaw () <
        g.flooredCertExponent (twoWordSkeleton.strataSum evenLaw ()) x := by
  exact ⟨fun _ hγ =>
      ⟨⟨fun _ => CountFlow.UsedReaches.refl, twoWordSkeleton_productive, hγ.isActiveCharge ()⟩,
        Skeleton.exists_pricedGrammar_charge_output twoWordSkeleton_productive hγ
          evenLaw_isProperLaw (fun _ _ => one_half_pos)
          (OneRuleTwoTerminalsWitness.isSubcriticalLaw_of_nonneg evenLaw_isProperLaw.1)⟩,
    evenLaw_isProperLaw, fun _ _ => one_half_pos,
    OneRuleTwoTerminalsWitness.isSubcriticalLaw_of_nonneg evenLaw_isProperLaw.1,
    FiniteHorizonCertificateWitness.discoveryExponent_lt_flooredCertExponent⟩

/-! ### F. The pressure as a spectral radius -/

/-- **E-II-26** (II.26, the path-class identity; the branching gap).
At every priced grammar (and every cut law) and start `s`, with `M_β` on the
rules reachable from `s`: (a) *Path class.* If the reach is in the path class (II.D7), then
`𝒫(β) = ln ρ(M_β)` for every `β ≥ 0` with `ρ(M_β) > 0`; in particular `r = −ln ρ(M)` when a cyclic
component is reachable. (b) *Branching gap.* If `M` on the reach of `s` is irreducible and some
production of a reachable rule carries at least two references (with multiplicity), then
`𝒫(1) > ln ρ(M)` strictly (`r < −ln ρ(M)`); among irreducible reaches, equality at `β = 1` holds
exactly on the path class.

Reading: "on the rules reachable from `s`" is `componentRadius · (Condensation.downClosure G s)`, `M
= G.meanMatrix Q` and `M_β = G.poweredMatrix Q β` (`M_1 = M`); "irreducible" is strong connectedness
of `M` on the reach; `r = G.sizeDecayRate Q s` in `EReal`; the hypothesis `ρ(M_β) > 0` in (a) is
what lets the logarithm be read. -/
theorem pathClassIdentity {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hprod : G.Productive) (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (s : V) :
    ((Condensation.IsPathClassFrom G s → ∀ β : ℝ, 0 ≤ β →
        0 < componentRadius (G.poweredMatrix Q β) (Condensation.downClosure G s) →
        G.pressure Q s β =
          ((Real.log (componentRadius (G.poweredMatrix Q β) (Condensation.downClosure G s)) : ℝ) :
            EReal)) ∧
      (Condensation.IsPathClassFrom G s → ¬ Condensation.IsAcyclicBelow G s →
        G.sizeDecayRate Q s =
          ((-Real.log (componentRadius (G.meanMatrix Q) (Condensation.downClosure G s)) : ℝ) :
            EReal))) ∧
    ((G.meanMatrix Q).StronglyConnectedOn (Condensation.downClosure G s : Set V) →
      ((∃ R ∈ Condensation.downClosure G s, ∃ p : G.Production R, 2 ≤ ∑ T, G.mult R p T) →
          ((Real.log (componentRadius (G.meanMatrix Q) (Condensation.downClosure G s)) : ℝ) :
            EReal) < G.pressure Q s 1) ∧
        (G.pressure Q s 1 =
            ((Real.log (componentRadius (G.meanMatrix Q) (Condensation.downClosure G s)) : ℝ) :
              EReal) ↔
          Condensation.IsPathClassFrom G s)) := by
  exact BranchingGap.pathClassIdentity hprod hQ s

/-! ### Closed forms of the pressure; what the rows cannot decide (II.21)

Conventions of this section. `Q : G.ProdFun` is a table of strictly positive rows, proper or not;
the pricing output of a priced grammar is one. `β` is any real order. `𝒫 = G.pressure Q s`, and
`h(β) = 𝒫(β) − β𝒫′(β)` is `G.tangentIntercept Q s β` (II.D8). `M_β = G.poweredMatrix Q β`, and
`ρ(M_β|C)` for a finite set `C` of rules is `(G.poweredMatrix Q β).componentRadius C`.
`F_β = G.selfReferencePolynomial Q β R` is the polynomial `Σ_p Q(p|R)^β y^{c_p(R)}` of a rule `R`;
the references of its productions to other rules are not recorded in it. The entropy
`−Σ x ln x` of a finite vector is `InformationTheory.EntropyRate.entropy`. `c_p(S) = G.mult R p S`.
A vector on `C` is a function on all the rules, read on `C` only. No law is formed or installed:
the numbers called rows are read. -/

/-- **E-II-21(a), one linear rule** (II.21(a)). Let `R` be a rule of a productive skeleton that
references no rule but itself, each of its productions referencing `R` at most once and one of them
once. At every real `β`: `𝒫(β) = ln Σ_p Q(p|R)^β`, the sum over the productions that reference `R`;
`h(β)` is the entropy of the vector of these `Q(p|R)^β` divided by their sum; `h(β) ≥ 0`; and
`h(β) = 0` exactly when one production of `R` references `R`.

Reading: see the section head. The productions that reference `R` are the subtype
`{p // G.mult R p R = 1}`, "references no rule but itself" is `hcl`, "exactly when one" is `∃!`. -/
theorem pressure_eq_log_sum_rpow_of_selfReference {V : Type*} [Fintype V] {G : Skeleton V}
    (hprod : G.Productive) {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {R : V}
    (hcl : ∀ (p : G.Production R) S, S ≠ R → G.mult R p S = 0)
    (hlin : ∀ p : G.Production R, G.mult R p R ≤ 1) (hstay : ∃ p, G.mult R p R = 1) (β : ℝ) :
    G.pressure Q R β =
      ((Real.log (∑ p : {p : G.Production R // G.mult R p R = 1}, Q R p ^ β) : ℝ) : EReal) ∧
    G.tangentIntercept Q R β = InformationTheory.EntropyRate.entropy
      (fun p : {p : G.Production R // G.mult R p R = 1} =>
        Q R p ^ β / ∑ q : {q : G.Production R // G.mult R q R = 1}, Q R q ^ β) ∧
    0 ≤ G.tangentIntercept Q R β ∧
    (G.tangentIntercept Q R β = 0 ↔ ∃! p, G.mult R p R = 1) := by
  exact Skeleton.pressure_eq_log_sum_rpow_of_selfReference hprod hQ hcl hlin hstay β

/-- **E-II-21(b), one branching rule** (II.21(b)). Let `R` be a rule that references no rule but
itself, with a production without a reference and one with at least two. Write
`F_β(y) = Σ_p Q(p|R)^β y^{c_p}`, `c_p` the number of references of `p` to `R`. There is a function
`y` of the order with, at every real `β`: `y_β` is the one positive root of `F_β(z) = z F_β′(z)`;
`𝒫(β) = ln F_β′(y_β)`; the real pressure is real-analytic at `β`; `h(β)` is the entropy of the row
with the entries `Q(p|R)^β y_β^{c_p}/F_β(y_β)`; and `h(β) > 0`.

Reading: see the section head. `F_β` is `G.selfReferencePolynomial Q β R`; the root is the point
where the tangent to the graph of `F_β` passes through the origin. That a production with two
references is needed is `eval_selfReferencePolynomial_ne_mul_eval_derivative`; that `R` must
reference no other rule is `witness_doublePadded_pressure_zero_lt`. -/
theorem exists_tangentPoint_pressure_eq_log {V : Type*} [Fintype V] {G : Skeleton V}
    {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {R : V}
    (hcl : ∀ (p : G.Production R) T, T ≠ R → G.mult R p T = 0) (h0 : ∃ p, G.mult R p R = 0)
    (h2 : ∃ p, 2 ≤ G.mult R p R) :
    ∃ y : ℝ → ℝ, ∀ β : ℝ,
      (0 < y β ∧ ∀ z : ℝ, 0 < z →
        ((G.selfReferencePolynomial Q β R).eval z =
          z * (Polynomial.derivative (G.selfReferencePolynomial Q β R)).eval z ↔ z = y β)) ∧
      G.pressure Q R β = ((Real.log
        ((Polynomial.derivative (G.selfReferencePolynomial Q β R)).eval (y β)) : ℝ) : EReal) ∧
      AnalyticAt ℝ (G.realPressure Q R) β ∧
      G.tangentIntercept Q R β =
        InformationTheory.EntropyRate.entropy (fun p => Q R p ^ β * y β ^ G.mult R p R /
          (G.selfReferencePolynomial Q β R).eval (y β)) ∧
      0 < G.tangentIntercept Q R β := by
  exact Skeleton.exists_tangentPoint_pressure_eq_log hQ hcl h0 h2

/-- **E-II-21(b), without a branching production there is no root** (II.21(b)). If every production
of `R` references `R` at most once and one of them not at all, then `F_β(z) = z F_β′(z)` has no real
root `z`, at any real `β`.

Reading: see the section head; references of the productions of `R` to other rules are allowed and
are not recorded in `F_β`. -/
theorem eval_selfReferencePolynomial_ne_mul_eval_derivative {V : Type*} [Fintype V]
    {G : Skeleton V} {Q : G.ProdFun} {R : V} (hQ : ∀ p, 0 < Q R p) (h0 : ∃ p, G.mult R p R = 0)
    (h1 : ∀ p, G.mult R p R ≤ 1) (β z : ℝ) :
    (G.selfReferencePolynomial Q β R).eval z ≠
      z * (Polynomial.derivative (G.selfReferencePolynomial Q β R)).eval z := by
  exact Skeleton.eval_selfReferencePolynomial_ne_mul_eval_derivative hQ h0 h1 β

/-- **E-II-21(c), several linear rules** (II.21(c)). Let `C` be a set of rules of a productive
skeleton whose productions reference rules of `C` only, each at most one, every rule of `C` reaching
every rule of `C` in one or more steps, and let `s ∈ C`, `β` real and `ρ = ρ(M_β|C)`. Then `ρ > 0`,
and there are vectors `u, v`, positive on `C`, with `Σ_R u(R) M_β(R, S) = ρ u(S)`,
`Σ_S M_β(R, S) v(S) = ρ v(R)` and `Σ u v = 1`, all sums over `C`, such that, with
`v(p) = Σ_S c_p(S) v(S)`:
`𝒫(β) = ln ρ`; the real pressure has the derivative `(1/ρ) Σ_R u(R) Σ_p Q(p|R)^β ln Q(p|R) v(p)` at
`β`; at every `R ∈ C` the numbers `Q(p|R)^β v(p)/(ρ v(R))` add up to one; `h(β)` is
`Σ_R u(R) v(R)` times the entropy of that row; `h(β) ≥ 0`; and `h(β) = 0` exactly when every rule of
`C` has exactly one production with a reference.

Reading: see the section head. "In one or more steps" is `Condensation.ReachByStep`. That the rules
of `C` must all reach one another is `witness_tiedBranchGrammar_tangentIntercept_eq_zero`. -/
theorem exists_perronVectors_pressure_eq_log {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {C : Finset V}
    (hcl : ∀ R ∈ C, ∀ (p : G.Production R) S, G.mult R p S ≠ 0 → S ∈ C) (hprod : G.Productive)
    {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (hlin : ∀ R ∈ C, ∀ p : G.Production R, ∑ S, G.mult R p S ≤ 1)
    (hirr : ∀ R ∈ C, ∀ S ∈ C, Condensation.ReachByStep G R S) {s : V} (hs : s ∈ C) (β : ℝ) :
    ∃ u v : V → ℝ, 0 < (G.poweredMatrix Q β).componentRadius C ∧
      (∀ R ∈ C, 0 < u R) ∧ (∀ R ∈ C, 0 < v R) ∧
      (∀ S ∈ C, ∑ R ∈ C, u R * G.poweredMatrix Q β R S =
        (G.poweredMatrix Q β).componentRadius C * u S) ∧
      (∀ R ∈ C, ∑ S ∈ C, G.poweredMatrix Q β R S * v S =
        (G.poweredMatrix Q β).componentRadius C * v R) ∧
      ∑ R ∈ C, u R * v R = 1 ∧
      G.pressure Q s β = ((Real.log ((G.poweredMatrix Q β).componentRadius C) : ℝ) : EReal) ∧
      HasDerivAt (G.realPressure Q s)
        ((∑ R ∈ C, u R * ∑ p, Q R p ^ β * Real.log (Q R p) * ∑ S, (G.mult R p S : ℝ) * v S) /
          (G.poweredMatrix Q β).componentRadius C) β ∧
      (∀ R ∈ C, ∑ p, Q R p ^ β * (∑ S, (G.mult R p S : ℝ) * v S) /
        ((G.poweredMatrix Q β).componentRadius C * v R) = 1) ∧
      G.tangentIntercept Q s β = ∑ R ∈ C, u R * v R * InformationTheory.EntropyRate.entropy
        (fun p => Q R p ^ β * (∑ S, (G.mult R p S : ℝ) * v S) /
          ((G.poweredMatrix Q β).componentRadius C * v R)) ∧
      0 ≤ G.tangentIntercept Q s β ∧
      (G.tangentIntercept Q s β = 0 ↔
        ∀ R ∈ C, ∃! p : G.Production R, ∃ S, G.mult R p S ≠ 0) := by
  exact Skeleton.exists_perronVectors_pressure_eq_log hcl hprod hQ hlin hirr hs β

/-- **E-II-21(d), the pressure at a linear reach** (II.21(d)). Let the skeleton be productive, let
every production of the rules reachable from `s` carry at most one reference, and let a cyclic
component be reachable from `s`. At every real `β` the radius `ρ(M_β)` on the rules reachable from
`s` is positive and `𝒫(β) = ln ρ(M_β)`.

Reading: see the section head. The rules reachable from `s`, `s` among them, are
`Condensation.downClosure G s`; "a cyclic component is reachable" is the negation of
`Condensation.IsAcyclicBelow G s`. This contains the first equation of II.26(a),
`pathClassIdentity`, which is stated at the rows of a priced law, `β ≥ 0` and `ρ(M_β) > 0`. -/
theorem pressure_eq_log_componentRadius_of_isPathClassFrom {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} (hprod : G.Productive) {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {s : V}
    (hpath : Condensation.IsPathClassFrom G s) (hcyc : ¬ Condensation.IsAcyclicBelow G s) (β : ℝ) :
    0 < (G.poweredMatrix Q β).componentRadius (Condensation.downClosure G s) ∧
      G.pressure Q s β = ((Real.log ((G.poweredMatrix Q β).componentRadius
        (Condensation.downClosure G s)) : ℝ) : EReal) := by
  exact Skeleton.pressure_eq_log_componentRadius_of_isPathClassFrom hprod hQ hpath hcyc β

/-- **E-II-21(d), the pressure between two powered stay masses** (II.21(d)). Write
`stay_β(R) = Σ Q(p|R)^β` over the stays `p` of `R`, the productions that reference a rule of the
component of `R`. Let the skeleton be productive and let every production of the rules reachable
from `s` carry at most one reference. At every real `β`, with `ln 0 = −∞`:
`min_R ln stay_β(R) ≤ 𝒫(β) ≤ max_R ln stay_β(R)` over the rules `R` reachable from `s`; and, when a
cyclic component is reachable from `s`, a reachable rule `R` and a rule `S` of its component have
`stay_β(R) > 0`, `stay_β(S) > 0` and `ln stay_β(R) ≤ 𝒫(β) ≤ ln stay_β(S)`.

Reading: see the section head. `stay_β` is `Skeleton.poweredStayMass Q β`; the logarithm with
`ln 0 = −∞` is `ENNReal.log`, and the least and greatest values are taken in the extended reals.
That the reach must be linear is `witness_treeSkeleton_log_poweredStayMass_lt_pressure`. -/
theorem log_poweredStayMass_bounds_pressure {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} (hprod : G.Productive) {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {s : V}
    (hpath : Condensation.IsPathClassFrom G s) (β : ℝ) :
    (⨅ R ∈ Condensation.downClosure G s,
        ENNReal.log (ENNReal.ofReal (Skeleton.poweredStayMass Q β R))) ≤ G.pressure Q s β ∧
    G.pressure Q s β ≤ (⨆ R ∈ Condensation.downClosure G s,
        ENNReal.log (ENNReal.ofReal (Skeleton.poweredStayMass Q β R))) ∧
    (¬ Condensation.IsAcyclicBelow G s →
      ∃ R ∈ Condensation.downClosure G s, ∃ S ∈ Condensation.component G R,
        0 < Skeleton.poweredStayMass Q β R ∧ 0 < Skeleton.poweredStayMass Q β S ∧
        ((Real.log (Skeleton.poweredStayMass Q β R) : ℝ) : EReal) ≤ G.pressure Q s β ∧
        G.pressure Q s β ≤ ((Real.log (Skeleton.poweredStayMass Q β S) : ℝ) : EReal)) := by
  exact ⟨Skeleton.iInf_log_poweredStayMass_le_pressure hprod hQ hpath β,
    Skeleton.pressure_le_iSup_log_poweredStayMass hprod hQ hpath β,
    fun hcyc => Skeleton.exists_poweredStayMass_bounds hprod hQ hpath hcyc β⟩

/-- **E-II-21(d), the powered stay mass of a pricing output** (II.21(d)). At every priced grammar,
rule `R` and real `β`: `stay_β(R) = (Γ̄(R)/n_R)^β · Σ (m_p/Γ̄(p))^β`, the sum over the stays of `R`.

Reading: see the section head; `P : G.PricedGrammar` has a positive charge on every production and
any share vector. -/
theorem poweredStayMass_output_eq {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    (P : G.PricedGrammar) (β : ℝ) (R : V) :
    Skeleton.poweredStayMass P.output β R = (P.solvedCharge R / (G.n R : ℝ)) ^ β *
      ∑ p ∈ Condensation.stayFace G R, (P.shares R p / P.prodSolvedCharge R p) ^ β := by
  exact P.poweredStayMass_output_eq β R

/-- **E-II-21(d), witness: the reach must be linear** (II.21(d)). On `A → ⟨A⟩⟨A⟩ | ε` at any table
with `Q(⟨A⟩⟨A⟩) = 1/5` and `Q(ε) = 4/5`, `stay_β(A) = (1/5)^β` at every real `β`, and
`ln stay_β(A) < 𝒫(β)` at every `β > −1`.

Reading: see the section head; `A` is `()`, the production `⟨A⟩⟨A⟩` is `true` and `ε` is `false`.
A pricing with this output is the first of `witness_treeSkeleton_selfLoop_pressure_ne`. -/
theorem witness_treeSkeleton_log_poweredStayMass_lt_pressure
    {Q : BranchingDivergence.treeSkeleton.ProdFun} (ht : Q () true = 1 / 5)
    (hf : Q () false = 4 / 5) :
    (∀ β : ℝ, Skeleton.poweredStayMass Q β () = (1 / 5) ^ β) ∧
    ∀ β : ℝ, -1 < β → ((Real.log (Skeleton.poweredStayMass Q β ()) : ℝ) : EReal) <
      BranchingDivergence.treeSkeleton.pressure Q () β := by
  exact PressureRowDataWitness.log_poweredStayMass_lt_pressure ht hf

/-- **E-II-21(e), witness: a linear rule that references another rule** (II.21(e)). On `A → ⟨A⟩⟨V⟩ |
ε`, `V → x | y`, one production of `A` references `A`, once. At the unit charge and equal shares:
`Γ̄(A) = (√17 − 1)/2`, `Γ̄(V) = 1`, the output of `⟨A⟩⟨V⟩` is `p = (5 − √17)/4`; and at every real
`β`, `𝒫(β) = ½(ln 2 + β ln(p/2))` from `A` and `h(β) = ½ ln 2`. The formula of (a) read on the rows
of `A` would give `β ln p`, with entropy `0`.

Reading: see the section head; `A = 0`, `V = 1`, and `⟨A⟩⟨V⟩` is production `0` of `A`. -/
theorem witness_padded_pressure :
    (∃! p, PaddedRuleWitness.padded.mult 0 p 0 = 1) ∧
    (∀ p, PaddedRuleWitness.padded.mult 0 p 0 ≤ 1) ∧
    ∃ P : PaddedRuleWitness.padded.PricedGrammar,
      P.charge = PaddedRuleWitness.padded.unitCharge ∧
      P.shares = PaddedRuleWitness.padded.equalShares ∧
      P.solvedCharge 0 = (Real.sqrt 17 - 1) / 2 ∧ P.solvedCharge 1 = 1 ∧
      P.output 0 (0 : Fin 2) = (5 - Real.sqrt 17) / 4 ∧
      (∀ β : ℝ, P.pressure 0 β =
        (((Real.log 2 + β * Real.log ((5 - Real.sqrt 17) / 4 / 2)) / 2 : ℝ) : EReal)) ∧
      ∀ β : ℝ, P.tangentIntercept 0 β = Real.log 2 / 2 := by
  exact ⟨PaddedRuleWitness.padded_shape.2.2, PaddedRuleWitness.padded_shape.2.1,
    PaddedRuleWitness.padded_pressure⟩

/-- **E-II-21(e), witness: a branching rule that references another rule** (II.21(e)). On `A →
⟨A⟩⟨A⟩⟨V⟩ | ε`, `V → x`, at every strictly positive table: `F_0(1) = 2` and `F_0′(1) = 2` for the
polynomial `F_0` of (b) at `A` and the order zero, so that the formula of (b) read on the rows of
`A` would give `ln 2`; and `𝒫(0) < ln 2` from `A`.

Reading: see the section head; `A = 0`, `V = 1`, and `⟨A⟩⟨A⟩⟨V⟩` is production `0` of `A`. -/
theorem witness_doublePadded_pressure_zero_lt {Q : PaddedRuleWitness.doublePadded.ProdFun}
    (hQ : ∀ R p, 0 < Q R p) :
    (PaddedRuleWitness.doublePadded.selfReferencePolynomial Q 0 0).eval 1 = 2 ∧
    (Polynomial.derivative
      (PaddedRuleWitness.doublePadded.selfReferencePolynomial Q 0 0)).eval 1 = 2 ∧
    PaddedRuleWitness.doublePadded.pressure Q 0 0 < ((Real.log 2 : ℝ) : EReal) := by
  exact PaddedRuleWitness.doublePadded_pressure_zero_lt hQ

/-- **E-II-21(f), witness: the pressure is not a function of the solved charges and the rows**
(II.21(f)). `A → ⟨A⟩⟨A⟩ | ε` at the charges `1`, `5/4` and `A → ⟨A⟩ | ε` at the charges `3`, `5/4`,
both at equal shares, have the same solved charge `Γ̄(A) = 2`, the same solved charges `5`, `5/4`
through the productions and the same output `1/5`, `4/5`. At every real `β` their pressures are
`ln 2 + β ln(2/5)` and `β ln(1/5)`.

Reading: see the section head; in both skeletons `A` is `()`, the production with a reference is
`true` and `ε` is `false`. The first skeleton is `BranchingDivergence.treeSkeleton`, the second
`RigidSelfLoopWitness.skeleton`. -/
theorem witness_treeSkeleton_selfLoop_pressure_ne :
    ∃ (P : BranchingDivergence.treeSkeleton.PricedGrammar)
      (P' : RigidSelfLoopWitness.skeleton.PricedGrammar),
      (P.charge () true = 1 ∧ P.charge () false = 5 / 4) ∧
      (P'.charge () true = 3 ∧ P'.charge () false = 5 / 4) ∧
      P.shares = BranchingDivergence.treeSkeleton.equalShares ∧
      P'.shares = RigidSelfLoopWitness.skeleton.equalShares ∧
      (P.solvedCharge () = 2 ∧ P'.solvedCharge () = 2) ∧
      (P.prodSolvedCharge () true = 5 ∧ P'.prodSolvedCharge () true = 5) ∧
      (P.prodSolvedCharge () false = 5 / 4 ∧ P'.prodSolvedCharge () false = 5 / 4) ∧
      (P.output () true = 1 / 5 ∧ P'.output () true = 1 / 5) ∧
      (P.output () false = 4 / 5 ∧ P'.output () false = 4 / 5) ∧
      ∀ β : ℝ, P.pressure () β = ((Real.log 2 + β * Real.log (2 / 5) : ℝ) : EReal) ∧
        P'.pressure () β = ((β * Real.log (1 / 5) : ℝ) : EReal) := by
  exact PressureRowDataWitness.exists_pricedGrammar_pressure_ne

/-! ### G. The drawn laws -/

/-- **E-II-27** (II.27). At
every cut pricing, rule `R` and start `s`:
(a) *Piece.* `Γ̄^cut(R)` is the solved charge of the cut pricing, which is the expected
`γ_cut`-charge over the piece of a derivation from `R` under the cut law; the piece is distributed
as the derivation law of `G_cut` at `(γ_cut, m)`, so `Γ̄^cut` solves `x = d + M^cut x` and `Σ_R
v^cut_s(R) d(R) = Γ̄^cut(s)` with `v^cut` the visitation of `G_cut`.
(b) *Re-chart.* For every positive charge `γ′` on `G`, `m′` exists and is unique,
`Γ̄′ = 𝔼[X^{γ′}_·]` on `G` `= (I − M)^{-1} d^{γ′}` with `d^{γ′}(R) := Σ_p P^cut(p|R) γ′(p)`,
`Γ̄′(·) = y^{γ′}`, and II.1(b)–(f), II.6(c)–(e) and II.7's accumulated-charge forms hold for the
cut law at `(γ′, m′, Γ̄′, Γ̄′(·))`.
(c) *Comparison at `γ′ = γ_cut`.* `Γ̄′ ≥ Γ̄^cut`, with equality at `R` exactly when no production of
a rule of `C(R)` reachable from `R` inside `C(R)` references a rule outside `C(R)`; `m′ = m` at `R`
exactly when `Γ̄′(·)/Γ̄′(R) = Γ̄^cut(·)/Γ̄^cut(R)` on the productions of `R`.
The witness W-II.27 is `witness_stayGraph_statMean_ne_solvedCharge`.

Reading: the cut law is `derivationMeasure cp.drawnRows` on `G`; the piece is `Skeleton.piece`,
"distributed as" is equality of the push-forward with the cut pricing's derivation measure; `v^cut`
is `meanTreeLawVisitation` of the cut skeleton; `m′` is "the share vector whose chart at `γ′` is the
drawn rows" (existence and uniqueness), identified with `CutPricing.rechart`; "II.1(b)–(f),
II.6(c)–(e), II.7's forms hold at `(γ′, m′, Γ̄′, Γ̄′(·))`" is the existence of a priced grammar of
`G` with charge `γ′`, shares `m′`, solved charges `Γ̄′` and output the drawn rows — then
`solvedCharge_eq_statMean_charge`, `pricedAvg_prodSolvedCharge_mul_eq_shareAvg`,
`cumulantVector_partitionSource_system` at that priced grammar are those clauses for the cut law;
every rule of `C(R)` is reachable from `R` inside `C(R)` (a component is strongly connected), so the
equality condition quantifies over all rules of `C(R)`; `γ_cut` read on `G` is `cp.charge` (same
productions). -/
theorem integral_pathStat_piece_eq_solvedCharge {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (hprod : G.Productive) (cp : G.CutPricing) :
    (∀ R : V,
      Integrable (fun τ : G.Derivation R => (G.piece τ).pathStat cp.charge)
        (G.derivationMeasure cp.drawnRows cp.output_isProperLaw R) ∧
      ∫ τ, (G.piece τ).pathStat cp.charge
          ∂G.derivationMeasure cp.drawnRows cp.output_isProperLaw R = cp.solvedCharge R ∧
      Measure.map (G.piece (R := R)) (G.derivationMeasure cp.drawnRows cp.output_isProperLaw R) =
        cp.derivationMeasure R) ∧
    cp.solvedCharge = cp.chargePerNode + cp.meanMat *ᵥ cp.solvedCharge ∧
    (∀ s : V, ∑ R, (Condensation.cutGraph G).meanTreeLawVisitation cp.charge cp.shares s R *
      cp.chargePerNode R = cp.solvedCharge s) ∧
    (∀ γ' : G.ProdFun, G.IsPositiveCharge γ' →
      (∃! m' : G.ProdFun, G.IsShareVector m' ∧ G.chart γ' m' = cp.drawnRows) ∧
      G.IsShareVector (cp.rechart γ') ∧ G.chart γ' (cp.rechart γ') = cp.drawnRows ∧
      (∃ P' : G.PricedGrammar, P'.charge = γ' ∧ P'.shares = cp.rechart γ' ∧
        P'.solvedCharge = cp.rechartChargedLfp γ' ∧ P'.output = cp.drawnRows) ∧
      (∀ R : V, Integrable (fun τ : G.Derivation R => τ.pathStat γ')
          (G.derivationMeasure cp.drawnRows cp.output_isProperLaw R) ∧
        G.statMean cp.drawnRows cp.output_isProperLaw γ' R = cp.rechartChargedLfp γ' R) ∧
      IsUnit (1 - cp.drawnMean) ∧
      cp.rechartChargedLfp γ' = (1 - cp.drawnMean)⁻¹ *ᵥ G.chargePerNode γ' cp.drawnRows ∧
      cp.rechartProdCharge γ' = G.condStat cp.drawnRows cp.output_isProperLaw γ') ∧
    ∀ R : V,
      cp.solvedCharge R ≤ CutPricing.rechartChargedLfp (G := G) cp.charge cp R ∧
      (CutPricing.rechartChargedLfp (G := G) cp.charge cp R = cp.solvedCharge R ↔
        ∀ T ∈ Condensation.component G R, ∀ (p : G.Production T) (S : V),
          S ∉ Condensation.component G R → G.mult T p S = 0) ∧
      ((∀ p : G.Production R, CutPricing.rechart (G := G) cp.charge cp R p = cp.shares R p) ↔
        ∀ p : G.Production R, CutPricing.rechartProdCharge (G := G) cp.charge cp R p /
            CutPricing.rechartChargedLfp (G := G) cp.charge cp R =
          cp.prodSolvedCharge R p / cp.solvedCharge R) := by
  exact ⟨fun R => ⟨CutDrawnPiece.integrable_pathStat_piece cp R,
      CutDrawnPiece.integral_pathStat_piece_eq cp R,
      CutDrawnPiece.map_piece_derivationMeasure_of_cutPricing cp R⟩,
      cp.solvedCharge_eq_chargePerNode_add_meanMat_mulVec, fun s =>
      PricedGrammar.sum_meanTreeLawVisitation_mul_chargePerNode cp s,
      fun γ' hγ =>
      ⟨CutDrawnRechart.existsUnique_shareVector_chart_eq_drawnRows hprod cp hγ,
      CutDrawnRechart.isShareVector_rechart cp hγ,
      CutDrawnRechart.chart_rechart cp hγ,
      CutDrawnRechart.exists_pricedGrammar_rechart cp hγ, fun R =>
      ⟨CutPricing.integrable_pathStat_drawnRows cp γ' R,
      CutDrawnRechart.statMean_eq_rechartChargedLfp cp hγ R⟩,
      CutPricing.isUnit_one_sub_drawnMean cp,
      CutDrawnRechart.rechartChargedLfp_eq_inv_one_sub_mulVec cp hγ,
      CutDrawnRechart.rechartProdCharge_eq_condStat cp hγ⟩, fun R =>
      ⟨CutDrawnComparison.solvedCharge_le_rechartChargedLfp cp R,
      CutDrawnComparison.rechartChargedLfp_eq_solvedCharge_iff cp R,
      CutDrawnComparison.rechart_eq_shares_iff cp R⟩⟩

/-- **W-II.27** (the skeleton of the witness of E-II-27): rules `A = true`, `T = false`;
`A → ⟨A⟩⟨T⟩ | a` (productions `true`, `false`), `T → t_1 | t_2` (both terminal). -/
def stayGraph : Skeleton Bool where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p _ := if R = true ∧ p = true then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The cut charge `γ_cut` of W-II.27**: `1/2` on the stay `A → ⟨A⟩⟨T⟩`, `1` elsewhere (given here
as data). -/
noncomputable def stayGraphCharge : stayGraph.ProdFun :=
  fun (R : Bool) (p : Bool) => if R = true ∧ p = true then 1 / 2 else 1

/-- **E-II-27, witness W-II.27** (the clauses of standing clause (ii) fail at the cut triple).
On `A → ⟨A⟩⟨T⟩ | a`, `T → t_1 | t_2`, the cut charge `γ_cut = 1/2` on the stay and `1` elsewhere,
equal shares. At the cut triple: `Γ̄^cut(T) = 1`, `Γ̄^cut(A) = (1 + √17)/4 ≈ 1.2808`, stay
probability `≈ 0.3596`, `Γ̄^cut(stay) ≈ 1.7808`. Under the drawn law on `G`:
`𝔼[X^{γ_cut}_A] ≈ 1.8423 ≠ Γ̄^cut(A)`, `y^{γ_cut}(stay) ≈ 3.3423 ≠ Γ̄^cut(stay)`;
`Γ̄′(T) = Γ̄^cut(T) = 1`; the re-chart at `γ′ = γ_cut` is `m′_A ≈ (1.3048, 0.6952) ≠ 𝟙`, with solved
charge `Γ̄_{γ_cut,m′}(A) ≈ 1.8423`.

Reading: the cut pricing exists and the values hold at every cut pricing with charge `γ_cut` and
equal shares; `≈ x` (four decimals) is `|· − x| < 10⁻⁴`. -/
theorem witness_stayGraph_statMean_ne_solvedCharge :
    (∃ cp : stayGraph.CutPricing, cp.charge = stayGraphCharge ∧
      cp.shares = (Condensation.cutGraph stayGraph).equalShares) ∧
    ∀ cp : stayGraph.CutPricing, cp.charge = stayGraphCharge →
      cp.shares = (Condensation.cutGraph stayGraph).equalShares →
      cp.solvedCharge false = 1 ∧ cp.solvedCharge true = (1 + Real.sqrt 17) / 4 ∧
      |cp.output true true - 0.3596| < 1 / 10000 ∧
      |cp.prodSolvedCharge true true - 1.7808| < 1 / 10000 ∧
      |stayGraph.statMean cp.drawnRows cp.output_isProperLaw stayGraphCharge true -
        1.8423| < 1 / 10000 ∧
      stayGraph.statMean cp.drawnRows cp.output_isProperLaw stayGraphCharge true ≠
        cp.solvedCharge true ∧
      |stayGraph.condStat cp.drawnRows cp.output_isProperLaw stayGraphCharge true true -
        3.3423| < 1 / 10000 ∧
      stayGraph.condStat cp.drawnRows cp.output_isProperLaw stayGraphCharge true true ≠
        cp.prodSolvedCharge true true ∧
      cp.rechartChargedLfp stayGraphCharge false = 1 ∧
      |cp.rechart stayGraphCharge true true - 1.3048| < 1 / 10000 ∧
      |cp.rechart stayGraphCharge true false - 0.6952| < 1 / 10000 ∧
      cp.rechart stayGraphCharge true true ≠ 1 ∧
      |cp.rechartChargedLfp stayGraphCharge true - 1.8423| < 1 / 10000 := by
  exact ⟨CutDrawnStayWitness.exists_cutPricing, fun cp hc hm =>
      ⟨CutDrawnStayWitness.drawn_solvedCharge_false cp hc hm,
      CutDrawnStayWitness.drawn_solvedCharge_true cp hc hm,
      CutDrawnStayWitness.drawn_abs_output_sub_lt cp hc hm,
      CutDrawnStayWitness.drawn_abs_prodSolvedCharge_sub_lt cp hc hm,
      CutDrawnStayWitness.drawn_abs_statMean_sub_lt cp hc hm,
      CutDrawnStayWitness.drawn_statMean_ne_solvedCharge cp hc hm,
      CutDrawnStayWitness.drawn_abs_condStat_sub_lt cp hc hm,
      CutDrawnStayWitness.drawn_condStat_ne_prodSolvedCharge cp hc hm,
      CutDrawnStayWitness.drawn_rechartChargedLfp_false cp hc hm,
      CutDrawnStayWitness.drawn_abs_rechart_true_true_sub_lt cp hc hm,
      CutDrawnStayWitness.drawn_abs_rechart_true_false_sub_lt cp hc hm,
      CutDrawnStayWitness.drawn_rechart_true_true_ne_one cp hc hm,
      CutDrawnStayWitness.drawn_abs_rechartChargedLfp_true_sub_lt cp hc hm⟩⟩

/-! ### H. Comparing two pricings; reading one law in another accounting -/

/-- **The pricing triple of a drawn law on `G`** (an abbreviation of library objects,
local to this file): `Q` together with the triple `(m, Γ̄, Γ̄(·))` it is priced from — the output,
shares, solved charges and solved charges through the productions of a priced grammar of `G` (I.D8),
or the drawn rows of a cut pricing of `G` with its cut triple (II.D13; standing clause (i): row
identities are read at the cut triple). -/
def IsDrawnTriple {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (Q m : G.ProdFun) (Γ : V → ℝ) (w : G.ProdFun) : Prop :=
  (∃ P : G.PricedGrammar,
      P.output = Q ∧ P.shares = m ∧ P.solvedCharge = Γ ∧ P.prodSolvedCharge = w) ∨
    ∃ cp : G.CutPricing,
        cp.drawnRows = Q ∧ cp.shares = m ∧ cp.solvedCharge = Γ ∧ cp.prodSolvedCharge = w

/-- **The rows on `G` of a pricing of an admissible mask, read from a start `s`** (an abbreviation
of library objects, local to this file; II.D14, the mask case; I.23(b)): a kept set `A`
(`G.KeptSet`: a production kept at every rule) whose restriction passes the gate at `s` (every rule
the start still reaches in `G_A` derives), priced at a positive charge `γ` (restricted to the
survivors) and mask shares `m'` (full-production-count convention, I.D13), and a proper subcritical
row assignment `P` on `G` equal on the rules the start reaches in `G_A` to the pricing output of the
mask extended by zero (`G.maskLaw γ A m'`); the rows at the rules the mask cuts off from `s`
(discarded by I.D13) are any proper subcritical rows. It is the library's
`Skeleton.IsMaskPricingFrom G s P`. -/
abbrev IsMaskPricingRows {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (P : G.ProdFun) : Prop := G.IsMaskPricingFrom s P

/-- **E-II-28(a)** (II.28(a); the ledger of the divergence between two pricings). At every two
pricing outputs `P`, `Q` on one skeleton (cut pricings drawn on the full grammar
included) and every start `s`:
`KL_s(P ‖ Q) = Σ_R v^P_s(R) KL_R(P ‖ Q)`, finite and nonnegative, and zero iff `P(·|R) = Q(·|R)`
at every rule `P` visits from `s` (`v^P_s(R) > 0`), which are every rule reachable from `s` since
`P` is strictly positive. The pricing form of `KL_R` is
`rowKL_eq_log_solvedCharge_ratio_add_pricedAvg`; the mask case of II.D14 is
`treeDivergence_eq_sum_treeLawVisitation_rowKL_of_maskLaw`.

Reading: `P`, `Q` range over the rows of the drawn laws (`IsDrawnRows`: a pricing output or the
drawn rows of a cut pricing, any charges of any families, any share vectors); `KL_R` is
`VisitKL.rowKL G P Q R` and `KL_s` is `VisitKL.treeDivergence G s P Q` (the averaged law first in
both); `v^P_s` is `treeLawVisitation P s` (the Neumann solve of `M_Pᵀ` at `𝟙_s`), paired with its
`HasSum` (non-junk); "finite" is summability of the derivation sum (the `tsum` is junk `0` off
summability); "reachable from `s`" is `Condensation.downClosure G s` (the start counting).

Widened: productivity of `G` (`hprod`) is not read. -/
theorem treeDivergence_eq_sum_treeLawVisitation_rowKL {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (P Q : G.ProdFun) (hP : IsDrawnRows G P)
    (hQ : IsDrawnRows G Q) (s : V) :
    HasSum (fun k : ℕ => ((G.meanMatrix P)ᵀ ^ k) *ᵥ (Pi.single s 1 : V → ℝ))
      (G.treeLawVisitation P s) ∧
    Summable (fun τ : G.Derivation s =>
      τ.prob P * (Real.log (τ.prob P) - Real.log (τ.prob Q))) ∧
    VisitKL.treeDivergence G s P Q = ∑ R, G.treeLawVisitation P s R * VisitKL.rowKL G P Q R ∧
    0 ≤ VisitKL.treeDivergence G s P Q ∧
    (VisitKL.treeDivergence G s P Q = 0 ↔
      ∀ R : V, 0 < G.treeLawVisitation P s R → ∀ p : G.Production R, P R p = Q R p) ∧
    ∀ R : V, 0 < G.treeLawVisitation P s R ↔ R ∈ Condensation.downClosure G s := by
  exact ⟨hasSum_treeLawVisitation_of_isDrawnRows hP s,
      summable_prob_mul_log_ratio_of_isDrawnRows
      hP hQ s, treeDivergence_eq_sum_treeLawVisitation_of_isDrawnRows hP hQ s,
      treeDivergence_nonneg_of_isDrawnRows hP hQ s,
      treeDivergence_eq_zero_iff_of_isDrawnRows
      hP hQ s, treeLawVisitation_pos_iff_of_isDrawnRows hP s⟩

/-- **E-II-28(a), pricing form** (II.28(a) and II.D14). At every two pricing
outputs `P`, `Q` on one skeleton with triples `(m, Γ̄, Γ̄(·))` and `(m′, Γ̄′, Γ̄′(·))`
(cut pricings at their cut triples included), at every rule `R`:
`KL_R(P ‖ Q) = ln(Γ̄(R)/Γ̄′(R)) + ⟨ln m − ln m′⟩_R + ⟨ln Γ̄′(·) − ln Γ̄(·)⟩_R`, the averages under
`P(·|R)`; at equal shares on both sides `KL_R = ln(Γ̄(R)/Γ̄′(R)) + ⟨ln(Γ̄′(·)/Γ̄(·))⟩_R`. With them,
the pricing forms of II.D14: the code-length statistic is
`code_p = −ln P(p|R) = ln(n_R Γ̄(p)/(m_p Γ̄(R)))` and the log-ratio statistic is
`lr_p = ln(P(p|R)/Q(p|R)) = ln(m_p Γ̄(R) Γ̄′(p)/(m′_p Γ̄′(R) Γ̄(p)))`.

Reading: a triple is `IsDrawnTriple` (a priced grammar's output with its shares, solved charges
and solved charges through the productions, or a cut pricing's drawn rows with its cut triple —
standing clause (i)); `⟨·⟩_R = G.pricedAvg P R`; `KL_R = VisitKL.rowKL`; `code = codeStat`,
`lr = logRatioStat`; "equal shares" is `m = m′ = G.equalShares`.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem rowKL_eq_log_solvedCharge_ratio_add_pricedAvg {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (P m : G.ProdFun) (Γ : V → ℝ) (Γp : G.ProdFun)
    (Q m' : G.ProdFun) (Γ' : V → ℝ) (Γp' : G.ProdFun) (hP : IsDrawnTriple G P m Γ Γp)
    (hQ : IsDrawnTriple G Q m' Γ' Γp') :
    (∀ R : V, VisitKL.rowKL G P Q R =
      Real.log (Γ R / Γ' R) +
        G.pricedAvg P R (fun p => Real.log (m R p) - Real.log (m' R p)) +
        G.pricedAvg P R (fun p => Real.log (Γp' R p) - Real.log (Γp R p))) ∧
    (m = G.equalShares → m' = G.equalShares → ∀ R : V, VisitKL.rowKL G P Q R =
      Real.log (Γ R / Γ' R) + G.pricedAvg P R (fun p => Real.log (Γp' R p / Γp R p))) ∧
    (∀ (R : V) (p : G.Production R),
      G.codeStat P R p = Real.log ((G.n R : ℝ) * Γp R p / (m R p * Γ R))) ∧
    ∀ (R : V) (p : G.Production R),
      G.logRatioStat P Q R p = Real.log (m R p * Γ R * Γp' R p / (m' R p * Γ' R * Γp R p)) := by
  exact ⟨rowKL_eq_log_add_pricedAvg_of_drawnTriple hP hQ, fun hm hm' =>
      rowKL_eq_log_add_pricedAvg_of_equalShares hP hQ hm hm',
      codeStat_eq_log_of_drawnTriple
      hP, logRatioStat_eq_log_of_drawnTriple hP hQ⟩

/-- **E-II-28(a), the mask case** (II.28(a) with II.D14's mask case). Let `P` be proper subcritical
rows equal, on the rules the start `s` reaches in `G_A`, to the mask law of a kept set `A` at a
charge `γ` and mask shares `m` — the pricing output of an admissible mask read from `s` is the main
instance (I.23(b): priced on its preconditioned restriction; rows with zeros on the masked
productions, a proper subcritical law on the same skeleton) — and `Q` a pricing output (strictly
positive). Then the visitation `v^P_s` vanishes on the rules the mask cuts off from `s`; `KL_s(P ‖
Q) = Σ_R v^P_s(R) KL_R(P ‖ Q)`, finite and nonnegative, zero iff `P(·|R) = Q(·|R)` at every rule `P`
visits from `s`; and at every rule `R` the start reaches in `G_A`, with `code` and `lr` read on the
productions `P` uses and every average under `P` over them (`0 · ln 0 = 0`), `code_p = ln(n_R
Γ̄(p)/(m_p Γ̄(R)))`, `lr_p = ln(m_p Γ̄(R) Γ̄′(p)/(m′_p Γ̄′(R) Γ̄(p)))` and `KL_R(P ‖ Q) =
ln(Γ̄(R)/Γ̄′(R)) + ⟨ln m − ln m′⟩_R + ⟨ln Γ̄′(·) − ln Γ̄(·)⟩_R`.

Reading: the mask law is `G.maskLaw γ A m` (the assignment of `G_A` at the charge `γ` restricted to
the survivors and the shares `m`, extended by zero); its triple is `Γ̄ = G.maskChargedLfp γ A m`
(the from-zero solve of `G_A`, coordinatewise), `Γ̄(·) = G.prodChargeFun γ Γ̄`, the shares `m` on
the kept productions, read on `G.Production R` through the extension by zero `G.maskExtend A` (its
value off `A R` is multiplied by `P(p|R) = 0`). The statement holds at every kept set `A`, every
real `γ` and every `m`; at an admissible mask (I.23(b): `A` a kept set and every rule the start
still reaches in `G_A` derives, the gate), a positive charge (every positive charge of `G_A` is such
a restriction) and mask shares in the full-production-count convention (`G.IsMaskShare`, shares on
`A(R)` summing to `n_R`, I.D13) the mask law is the pricing output of the mask and the triple its
pricing triple. Off the rules the start reaches in `G_A`, `P` is any proper subcritical rows
(II.D14: "a proper subcritical law on the same skeleton"; nothing from `s` reads them). "Rules the
mask cuts off" are the rules outside `(G.maskSub A).reachSet s`. Other readings as
`treeDivergence_eq_sum_treeLawVisitation_rowKL` and `rowKL_eq_log_solvedCharge_ratio_add_pricedAvg`.

Widened: productivity of `G` (`hprod`), the gate `hgate`,
positivity of the charge `hγ` and the mask-share hypothesis `hm` are not read.

The kept family is read in two arms. The ledger clauses (the Neumann series of the visitation, the
summable divergence series, the ledger, its sign and its equality case) do not read `A` and are
stated once, at every proper subcritical `P`. (1) The masked grammar's own: at a kept set `A` (a
family keeping a production at every rule, so that `G_A` is a grammar), the clauses read on `G_A` as
above. (2) Along every family `A`, without forming a restricted grammar: with shares `m` on the
productions of `G`, `P` equal on the rules the start reaches through productions of `A`
(`CountFlow.UsedReaches`) to the production-count-kept law `G.productionCountKeptLaw γ m A`
(`m_p·Γ̄^A(R)/(n_R·Γ̄^A(p))` on `A(R)`, zero off it, at the production-count-kept from-zero solve
`Γ̄^A = G.productionCountKeptChargedLfp γ m A`), the visitation vanishes off that reach and the
per-rule clauses hold at every rule of it. At a kept set the reach is `G_A`'s
(`mem_reachSet_maskSub_iff_usedReaches`) and the production-count-kept law at the shares `m`
extended by zero is the mask law (`productionCountKeptLaw_eq_maskExtend`), so arm (2) carries the
claim at every family, including a family that keeps no production at a rule the start does not
reach through `A`; where `A` keeps no production at a reached rule, `P` proper is not equal to the
law there and the arm is vacuous. -/
theorem treeDivergence_eq_sum_treeLawVisitation_rowKL_of_maskLaw {V : Type*} [Fintype V]
    [DecidableEq V] (G : Skeleton V)
    (s : V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P)
    (Q m' : G.ProdFun) (Γ' : V → ℝ) (Γp' : G.ProdFun) (hQ : IsDrawnTriple G Q m' Γ' Γp') :
    HasSum (fun k : ℕ => ((G.meanMatrix P)ᵀ ^ k) *ᵥ (Pi.single s 1 : V → ℝ))
      (G.treeLawVisitation P s) ∧
    Summable (fun τ : G.Derivation s =>
      τ.prob P * (Real.log (τ.prob P) - Real.log (τ.prob Q))) ∧
    VisitKL.treeDivergence G s P Q = ∑ R, G.treeLawVisitation P s R * VisitKL.rowKL G P Q R ∧
    0 ≤ VisitKL.treeDivergence G s P Q ∧
    (VisitKL.treeDivergence G s P Q = 0 ↔
      ∀ R : V, 0 < G.treeLawVisitation P s R → ∀ p : G.Production R, P R p = Q R p) ∧
    (∀ (A : G.KeptSet) (γ : G.ProdFun) (m : ∀ R, (G.maskSub A).Production R → ℝ),
      (∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m R p) →
      (∀ R ∉ (G.maskSub A).reachSet s, G.treeLawVisitation P s R = 0) ∧
      ∀ R ∈ (G.maskSub A).reachSet s,
        (∀ (p : G.Production R) (hp : p ∈ A R),
          G.codeStat P R p =
            Real.log ((G.n R : ℝ) * G.prodChargeFun γ (G.maskChargedLfp γ A m) R p /
              (m R ⟨p, hp⟩ * G.maskChargedLfp γ A m R)) ∧
          G.logRatioStat P Q R p =
            Real.log (m R ⟨p, hp⟩ * G.maskChargedLfp γ A m R * Γp' R p /
              (m' R p * Γ' R * G.prodChargeFun γ (G.maskChargedLfp γ A m) R p))) ∧
        VisitKL.rowKL G P Q R =
          Real.log (G.maskChargedLfp γ A m R / Γ' R) +
            G.pricedAvg P R (fun p =>
              G.maskExtend A (fun T q => Real.log (m T q)) R p - Real.log (m' R p)) +
            G.pricedAvg P R (fun p =>
              Real.log (Γp' R p)
                  - Real.log (G.prodChargeFun γ (G.maskChargedLfp γ A m) R p))) ∧
    ∀ (A : ∀ R, Finset (G.Production R)) (γ m : G.ProdFun),
      (∀ R, CountFlow.UsedReaches G (fun T q => q ∈ A T) s R →
        ∀ p : G.Production R, P R p = G.productionCountKeptLaw γ m A R p) →
      (∀ R, ¬ CountFlow.UsedReaches G (fun T q => q ∈ A T) s R →
        G.treeLawVisitation P s R = 0) ∧
      ∀ R, CountFlow.UsedReaches G (fun T q => q ∈ A T) s R →
        (∀ p : G.Production R, p ∈ A R →
          G.codeStat P R p =
            Real.log ((G.n R : ℝ) *
                G.prodChargeFun γ (G.productionCountKeptChargedLfp γ m A) R p /
              (m R p * G.productionCountKeptChargedLfp γ m A R)) ∧
          G.logRatioStat P Q R p =
            Real.log (m R p * G.productionCountKeptChargedLfp γ m A R * Γp' R p /
              (m' R p * Γ' R *
                G.prodChargeFun γ (G.productionCountKeptChargedLfp γ m A) R p))) ∧
        VisitKL.rowKL G P Q R =
          Real.log (G.productionCountKeptChargedLfp γ m A R / Γ' R) +
            G.pricedAvg P R (fun p => Real.log (m R p) - Real.log (m' R p)) +
            G.pricedAvg P R (fun p =>
              Real.log (Γp' R p)
                  - Real.log
                    (G.prodChargeFun γ (G.productionCountKeptChargedLfp γ m A) R p)) := by
  exact ⟨hasSum_treeLawVisitation hPp hPsub s,
    summable_prob_mul_log_ratio_of_drawnTriple hPp hPsub hQ s,
    treeDivergence_eq_sum_treeLawVisitation_of_drawnTriple hPp hPsub hQ s,
    treeDivergence_nonneg_of_drawnTriple hPp hPsub hQ s,
    treeDivergence_eq_zero_iff_of_drawnTriple hPp hPsub hQ s,
    fun A γ m hPA => ⟨fun R hR => treeLawVisitation_eq_zero_of_not_mem_maskReach_of_maskLaw hPp
      (fun T hT p => hPA T (mem_reachSet_maskSub_iff_usedReaches.2 hT) p)
      (fun h => hR (mem_reachSet_maskSub_iff_usedReaches.2 h)), fun R hR => ⟨fun p hp =>
      ⟨codeStat_eq_log_of_maskPricing hPA hR p hp,
      logRatioStat_eq_log_of_maskPricing hPA hQ
      hR p hp⟩, rowKL_eq_of_maskPricing hPA hPp hQ hR⟩⟩,
    fun _ _ _ hPA => ⟨fun _ hR => treeLawVisitation_eq_zero_of_productionCountKeptLaw hPp hPA hR,
      fun _ hR => ⟨fun _ hp => ⟨codeStat_eq_log_of_productionCountKeptLaw hPA hR hp,
        logRatioStat_eq_log_of_productionCountKeptLaw hPA hQ hR hp⟩,
        rowKL_eq_of_productionCountKeptLaw hPA hPp hQ hR⟩⟩⟩

/-- **E-II-28(b)** (II.28(b); the surprisal shift). At every two pricing
outputs `P`, `Q` on one skeleton (cut pricings drawn on the full grammar included) and
every start `s`: the surprisal of `τ` under `P` is the statistic `X^{code}`, and the surprisal shift
`s_Q − s_P` is the statistic `X^{lr}`; `𝔼_P[s_Q − s_P] = KL_s(P ‖ Q)`; every moment of the shift is
finite; its variance is II.5's one linear solve at the statistic `lr`,
`σ² = (I − M)^{-1} d_V` with `d_V(R) = Var_R(y^{lr})`, read from `s` as `Σ_R v^P_s(R) d_V(R)`; and
its cumulants solve II.7's system `(I − M) cum_k = b_k`, `k ≥ 2`. The mask case is
`pathStat_codeStat_eq_codeLength_of_prob_pos`.

Reading: `s_P(τ) = τ.codeLength P` (`−ln P(τ)`), `X^f = pathStat f`, `code = codeStat P`,
`lr = logRatioStat P Q`; the law from `R` is `derivationMeasure P` (the typing argument
`hPp : G.IsProperLaw P` is implied by `IsDrawnRows`); `M = G.meanMatrix P`, `d_V = varSource`
at the rows `P` and the mean vector `statMean` (II.D5: `Var_R(y^{lr})`); `cum_k`, `b_k` are
`cumulantVector`, `partitionSource`. "The generic clauses apply to the shift" — II.5, II.6(a), (b),
(d), (f), II.7's system with the universal `b_2`–`b_4` — is the universality in the statistic of
`statistic_moment_system`, `pricedAvg_prodSolvedCharge_mul_eq_shareAvg`,
`pricedCov_self_le_with_eq_iff_of_bounded`, `cumulantVector_partitionSource_system` and their drawn
arms, instantiated at `f = lr`: the mean, the variance solve and the cumulant system, which (b)
names, are restated here; that the accumulated-charge specialisations (II.6(c), (e), II.7's
share-gap forms) do not apply is a remark (they are stated for `f = γ` only), not a claim.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem pathStat_codeStat_eq_codeLength_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (P Q : G.ProdFun) (hP : IsDrawnRows G P)
    (hQ : IsDrawnRows G Q) (hPp : G.IsProperLaw P) (s : V) :
    (∀ τ : G.Derivation s, τ.pathStat (G.codeStat P) = τ.codeLength P) ∧
    (∀ τ : G.Derivation s,
      τ.pathStat (G.logRatioStat P Q) = τ.codeLength Q - τ.codeLength P) ∧
    (∀ (R : V) (j : ℕ), Integrable (fun τ : G.Derivation R => τ.pathStat (G.logRatioStat P Q) ^ j)
      (G.derivationMeasure P hPp R)) ∧
    Integrable (fun τ : G.Derivation s => τ.codeLength Q - τ.codeLength P)
      (G.derivationMeasure P hPp s) ∧
    ∫ τ, (τ.codeLength Q - τ.codeLength P) ∂G.derivationMeasure P hPp s =
      VisitKL.treeDivergence G s P Q ∧
    IsUnit (1 - G.meanMatrix P) ∧
    (fun R => variance (fun τ : G.Derivation R => τ.pathStat (G.logRatioStat P Q))
        (G.derivationMeasure P hPp R)) =
      (1 - G.meanMatrix P)⁻¹ *ᵥ
        G.varSource P (G.logRatioStat P Q) (G.statMean P hPp (G.logRatioStat P Q)) ∧
    variance (fun τ : G.Derivation s => τ.pathStat (G.logRatioStat P Q))
        (G.derivationMeasure P hPp s) =
      ∑ R, G.treeLawVisitation P s R *
        G.varSource P (G.logRatioStat P Q) (G.statMean P hPp (G.logRatioStat P Q)) R ∧
    ∀ k : ℕ, 2 ≤ k →
      (1 - G.meanMatrix P) *ᵥ G.cumulantVector P hPp (G.logRatioStat P Q) k =
        G.partitionSource P hPp (G.logRatioStat P Q) k := by
  exact ⟨fun τ => Skeleton.pathStat_codeStat_of_isDrawnRows hP τ, fun τ =>
      Skeleton.pathStat_logRatioStat_of_isDrawnRows hP hQ τ, fun R j =>
      Skeleton.integrable_pow_pathStat P hPp (Skeleton.isSubcriticalLaw_of_isDrawnRows
      hP) (G.logRatioStat P Q) R j, Skeleton.integrable_codeLength_sub_codeLength hPp
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hP)
      (Skeleton.isPositiveLaw_of_isDrawnRows hQ) s,
      Skeleton.integral_codeLength_sub_eq_treeDivergence hPp
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hP) Q s
      (Skeleton.integrable_codeLength_sub_codeLength hPp
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hP)
      (Skeleton.isPositiveLaw_of_isDrawnRows hQ) s), G.isUnit_one_sub_meanMatrix
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hP),
      Skeleton.variance_pathStat_eq_inv_one_sub_mulVec hPp
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hP) (G.logRatioStat P Q),
      Skeleton.variance_pathStat_eq_sum_treeLawVisitation hPp
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hP) (G.logRatioStat P Q) s,
      fun k hk =>
      Skeleton.one_sub_meanMatrix_mulVec_cumulantVector hPp
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hP) (G.logRatioStat P Q) hk⟩

/-- **E-II-28(b), the mask case** (II.28(b) with II.D14's mask case). With `P`
any proper subcritical rows (the pricing output of an admissible mask read from `s`, as in
`treeDivergence_eq_sum_treeLawVisitation_rowKL_of_maskLaw`, among them) and `Q` a pricing output or
drawn rows: on every derivation `P` reaches (`P(τ) > 0`) the surprisal is `X^{code}` and the shift
is `X^{lr}`; `𝔼_P[s_Q − s_P] = KL_s(P ‖ Q)`; every moment of `X^{lr}` is finite; its variance is the
one linear solve `(I − M)^{-1} d_V`, read from `s` as `Σ_R v^P_s(R) d_V(R)`; its cumulants solve
`(I − M) cum_k = b_k`.

Reading: as `pathStat_codeStat_eq_codeLength_of_isDrawnRows`; no mask hypothesis is read (`code`,
`lr` read on the productions `P` uses: they are `0` on the others, where `P(p|R) = 0`; the shift
identity is stated on the derivations of positive `P`-probability, which carry the whole law). The
generic clauses at the mask are the Chapter II statements at the priced grammar of the
preconditioned `G_A` (I.23(b)), not restated.

Widened: productivity of `G` (`hprod`), the kept-set hypothesis `hA`, the gate
`hgate`,
positivity of the charge `hγ`, the mask-share hypothesis `hm` and the agreement `hPA` of `P`
with the mask's law are not read; with them the mask `A`, the charge `γ` and the shares `m` go
(the statement holds at every proper subcritical `P`). -/
theorem pathStat_codeStat_eq_codeLength_of_prob_pos {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (s : V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) :
    (∀ τ : G.Derivation s, 0 < τ.prob P →
      τ.pathStat (G.codeStat P) = τ.codeLength P ∧
      τ.pathStat (G.logRatioStat P Q) = τ.codeLength Q - τ.codeLength P) ∧
    (∀ (R : V) (j : ℕ), Integrable (fun τ : G.Derivation R => τ.pathStat (G.logRatioStat P Q) ^ j)
      (G.derivationMeasure P hPp R)) ∧
    Integrable (fun τ : G.Derivation s => τ.codeLength Q - τ.codeLength P)
      (G.derivationMeasure P hPp s) ∧
    ∫ τ, (τ.codeLength Q - τ.codeLength P) ∂G.derivationMeasure P hPp s =
      VisitKL.treeDivergence G s P Q ∧
    IsUnit (1 - G.meanMatrix P) ∧
    (fun R => variance (fun τ : G.Derivation R => τ.pathStat (G.logRatioStat P Q))
        (G.derivationMeasure P hPp R)) =
      (1 - G.meanMatrix P)⁻¹ *ᵥ
        G.varSource P (G.logRatioStat P Q) (G.statMean P hPp (G.logRatioStat P Q)) ∧
    variance (fun τ : G.Derivation s => τ.pathStat (G.logRatioStat P Q))
        (G.derivationMeasure P hPp s) =
      ∑ R, G.treeLawVisitation P s R *
        G.varSource P (G.logRatioStat P Q) (G.statMean P hPp (G.logRatioStat P Q)) R ∧
    ∀ k : ℕ, 2 ≤ k →
      (1 - G.meanMatrix P) *ᵥ G.cumulantVector P hPp (G.logRatioStat P Q) k =
        G.partitionSource P hPp (G.logRatioStat P Q) k := by
  exact ⟨fun τ hτ => ⟨Skeleton.pathStat_codeStat P τ
      (Skeleton.Derivation.ne_zero_of_prob_pos hτ), Skeleton.pathStat_logRatioStat P Q τ
      (Skeleton.Derivation.ne_zero_of_prob_pos hτ) fun q _ =>
      ((Skeleton.isPositiveLaw_of_isDrawnRows hQ) q.1 q.2).ne'⟩, fun R j =>
      Skeleton.integrable_pow_pathStat P hPp hPsub (G.logRatioStat P Q) R j,
      Skeleton.integrable_codeLength_sub_codeLength hPp hPsub
      (Skeleton.isPositiveLaw_of_isDrawnRows hQ) s,
      Skeleton.integral_codeLength_sub_eq_treeDivergence hPp hPsub Q s
      (Skeleton.integrable_codeLength_sub_codeLength hPp hPsub
      (Skeleton.isPositiveLaw_of_isDrawnRows hQ) s),
      G.isUnit_one_sub_meanMatrix hPsub,
      Skeleton.variance_pathStat_eq_inv_one_sub_mulVec hPp hPsub (G.logRatioStat P Q),
      Skeleton.variance_pathStat_eq_sum_treeLawVisitation hPp hPsub (G.logRatioStat P Q) s, fun k hk
      => Skeleton.one_sub_meanMatrix_mulVec_cumulantVector hPp hPsub (G.logRatioStat P
      Q) hk⟩

/-- **E-II-28(c)** (II.28(c) and II.D14; the two-law powered system). At every
two pricing outputs `P`, `Q` on one skeleton (cut pricings drawn on the full grammar
included) and every start `s`: for every real order `α`,
`Z^{(α)}(R) = Σ_p P(p|R)^α Q(p|R)^{1−α} Π_S Z^{(α)}(S)^{c_p(S)}` in `[0, ∞]`, `Z^{(α)}` is its least
solution, and the iteration from zero increases to it; `Z^{(1)} = 1`; for `α ∈ [0, 1]`,
`Z^{(α)}(R) ∈ (0, 1]`; `α ↦ ln Z^{(α)}(s)` is convex where finite, and its left derivative at
`α = 1` is `KL_s(P ‖ Q)`; `D_α(P ‖ Q)` is nondecreasing in `α` and `D_α → KL_s(P ‖ Q)` as `α ↑ 1`;
`α_c ∈ [1, ∞]`, `Z^{(α)}(s) < ∞` for `1 ≤ α < α_c` and `= ∞` for `α > α_c`. The invariance of `KL`
and `D_α` under a bijection of derivations is `treeDivergence_renyiDivergence_eq_of_equiv`; the mask
case is `twoLawPoweredSum_least_fixedPoint_of_maskLaw`. The radius form of `α_c` is II.33: the
criterion `twoLawRadius_criterion`, the bound `α_c ≤ min_C α_C` (`twoLawRadius_componentOrder`),
equality on the path class (`twoLawRadius_pathClass`) and strict inequality at a component one of
whose productions references it twice (`twoLawDivergenceOrder_lt_componentOrder`); an exact radius
value of `α_c` off the path class is not claimed.

Reading: `Z^{(α)} = twoLawPoweredSum P Q α`, its operator `twoLawPoweredStep`, its iterates from
zero `twoLawPoweredIter` (so "least solution" is: a fixed point below every fixed point); "convex
where finite" is `ConvexOn` of `α ↦ ln Z^{(α)}(s)` (real logarithm of the finite value) on the set
of orders where `Z^{(α)}(s) < ∞`, which includes that this set is convex; the left derivative at `1`
is `HasDerivWithinAt … (Set.Iic 1) 1` (on `[0, 1]` the value is finite, so the real reading is
junk-free there); `D_α = renyiDivergence P Q α s` in `EReal`, defined (II.D14) where
`Z^{(α)}(s) < ∞`, so "nondecreasing" is `MonotoneOn` over `{α ≠ 1 : Z^{(α)}(s) < ∞}`, and the limit
is along `𝓝[<] 1` to the real `KL_s` read in `EReal`; `α_c = twoLawDivergenceOrder P Q s` (`⊤` is
`∞`).

Widened: productivity of `G` (`hprod`) is not read. -/
theorem twoLawPoweredSum_least_fixedPoint_twoLawPoweredStep {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V)
    (P Q : G.ProdFun) (hP : IsDrawnRows G P)
    (hQ : IsDrawnRows G Q) (s : V) :
    (∀ α : ℝ,
      G.twoLawPoweredStep P Q α (G.twoLawPoweredSum P Q α) = G.twoLawPoweredSum P Q α ∧
      (∀ Y : V → ℝ≥0∞, G.twoLawPoweredStep P Q α Y = Y → G.twoLawPoweredSum P Q α ≤ Y) ∧
      Monotone (G.twoLawPoweredIter P Q α) ∧
      ∀ R : V, ⨆ t : ℕ, G.twoLawPoweredIter P Q α t R = G.twoLawPoweredSum P Q α R) ∧
    (∀ R : V, G.twoLawPoweredSum P Q 1 R = 1) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ R : V,
      0 < G.twoLawPoweredSum P Q α R ∧ G.twoLawPoweredSum P Q α R ≤ 1) ∧
    ConvexOn ℝ {α : ℝ | G.twoLawPoweredSum P Q α s ≠ ⊤}
      (fun α : ℝ => Real.log (G.twoLawPoweredSum P Q α s).toReal) ∧
    HasDerivWithinAt (fun α : ℝ => Real.log (G.twoLawPoweredSum P Q α s).toReal)
      (VisitKL.treeDivergence G s P Q) (Set.Iic 1) 1 ∧
    MonotoneOn (fun α : ℝ => G.renyiDivergence P Q α s)
      {α : ℝ | α ≠ 1 ∧ G.twoLawPoweredSum P Q α s ≠ ⊤} ∧
    Tendsto (fun α : ℝ => G.renyiDivergence P Q α s) (𝓝[<] 1)
      (𝓝 ((VisitKL.treeDivergence G s P Q : ℝ) : EReal)) ∧
    1 ≤ G.twoLawDivergenceOrder P Q s ∧
    (∀ α : ℝ, 1 ≤ α → (α : EReal) < G.twoLawDivergenceOrder P Q s →
      G.twoLawPoweredSum P Q α s ≠ ⊤) ∧
    ∀ α : ℝ, G.twoLawDivergenceOrder P Q s < (α : EReal) → G.twoLawPoweredSum P Q α s = ⊤ := by
  exact ⟨fun α => ⟨twoLawPoweredStep_twoLawPoweredSum_of_isDrawnRows hP hQ α, fun Y hY =>
      twoLawPoweredSum_le_of_step_eq_of_isDrawnRows hP hQ α hY,
      monotone_twoLawPoweredIter P Q
      α, iSup_twoLawPoweredIter_of_isDrawnRows hP hQ α⟩, fun R =>
      twoLawPoweredSum_one_of_isDrawnRows hP Q R, fun α hα R =>
      ⟨twoLawPoweredSum_pos_of_isDrawnRows hP hQ α R,
      twoLawPoweredSum_le_one_of_isDrawnRows
      hP hQ hα R⟩, convexOn_log_twoLawPoweredSum_of_isDrawnRows hP hQ s,
      hasDerivWithinAt_log_twoLawPoweredSum_of_isDrawnRows hP hQ s,
      monotoneOn_renyiDivergence_of_isDrawnRows hP hQ s,
      tendsto_renyiDivergence_of_isDrawnRows hP hQ s,
      one_le_twoLawDivergenceOrder_of_isDrawnRows hP Q s,
      twoLawPoweredSum_ne_top_of_lt_twoLawDivergenceOrder_of_isDrawnRows hP hQ s,
      twoLawPoweredSum_eq_top_of_twoLawDivergenceOrder_lt_of_isDrawnRows hP Q s⟩

/-- **E-II-28(c), the mask case** (II.28(c) with II.D14's mask case). With `P` proper subcritical
rows equal, on the rules `s` reaches in `G_A`, to the mask law of a kept set `A` at a positive
charge `γ` and mask shares `m` (as in `treeDivergence_eq_sum_treeLawVisitation_rowKL_of_maskLaw`;
`A` need not pass the gate) and `Q` a pricing output or drawn rows, a derivation `P` does not reach
contributing `0` to `Z^{(α)}` at every order: the system, least solution and iteration of (c) at
every real order `α`; `Z^{(1)} = 1`; `Z^{(α)}(R) ∈ (0, 1]` for `α ∈ [0, 1]`; `Z^{(0)}(s)` is the
`Q`-mass of the derivations `P` reaches — at most `1`, with equality exactly when the mask removes
no derivation of `s`; `α ↦ ln Z^{(α)}(s)` is convex where finite, with left derivative `KL_s(P ‖ Q)`
at `1`; `D_α` is nondecreasing where finite and tends to `KL_s` as `α ↑ 1`; `α_c ∈ [1, ∞]` with
finiteness below and divergence above.

Reading: as `twoLawPoweredSum_least_fixedPoint_twoLawPoweredStep` and
`treeDivergence_eq_sum_treeLawVisitation_rowKL_of_maskLaw`; the `Q`-mass of the derivations `P`
reaches is `Σ_{τ : P(τ) > 0} Q(τ)` (`twoLawPoweredSum` at `α = 0` carries this indicator); "the mask
removes no derivation of `s`" is: every derivation from `s` applies only kept productions
(`τ.uses`).

Widened: every clause of (c) holds at every real order, the negative ones among them; productivity
of `G` (`hprod`) and the gate `hgate` are not read; `A` is a kept set (`G.KeptSet`). -/
theorem twoLawPoweredSum_least_fixedPoint_of_maskLaw {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (s : V) (A : G.KeptSet)
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (m : ∀ R, (G.maskSub A).Production R → ℝ)
    (hm : G.IsMaskShare A m) (P : G.ProdFun) (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P)
    (hPA : ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m R p)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) :
    (∀ α : ℝ,
      G.twoLawPoweredStep P Q α (G.twoLawPoweredSum P Q α) = G.twoLawPoweredSum P Q α ∧
      (∀ Y : V → ℝ≥0∞, G.twoLawPoweredStep P Q α Y = Y → G.twoLawPoweredSum P Q α ≤ Y) ∧
      Monotone (G.twoLawPoweredIter P Q α) ∧
      ∀ R : V, ⨆ t : ℕ, G.twoLawPoweredIter P Q α t R = G.twoLawPoweredSum P Q α R) ∧
    (∀ R : V, G.twoLawPoweredSum P Q 1 R = 1) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ R : V,
      0 < G.twoLawPoweredSum P Q α R ∧ G.twoLawPoweredSum P Q α R ≤ 1) ∧
    G.twoLawPoweredSum P Q 0 s =
      (∑' τ : G.Derivation s, if 0 < τ.prob P then ENNReal.ofReal (τ.prob Q) else 0) ∧
    G.twoLawPoweredSum P Q 0 s ≤ 1 ∧
    (G.twoLawPoweredSum P Q 0 s = 1 ↔
      ∀ τ : G.Derivation s, ∀ q ∈ τ.uses, q.2 ∈ A q.1) ∧
    ConvexOn ℝ {α : ℝ | G.twoLawPoweredSum P Q α s ≠ ⊤}
      (fun α : ℝ => Real.log (G.twoLawPoweredSum P Q α s).toReal) ∧
    HasDerivWithinAt (fun α : ℝ => Real.log (G.twoLawPoweredSum P Q α s).toReal)
      (VisitKL.treeDivergence G s P Q) (Set.Iic 1) 1 ∧
    MonotoneOn (fun α : ℝ => G.renyiDivergence P Q α s)
      {α : ℝ | α ≠ 1 ∧ G.twoLawPoweredSum P Q α s ≠ ⊤} ∧
    Tendsto (fun α : ℝ => G.renyiDivergence P Q α s) (𝓝[<] 1)
      (𝓝 ((VisitKL.treeDivergence G s P Q : ℝ) : EReal)) ∧
    1 ≤ G.twoLawDivergenceOrder P Q s ∧
    (∀ α : ℝ, 1 ≤ α → (α : EReal) < G.twoLawDivergenceOrder P Q s →
      G.twoLawPoweredSum P Q α s ≠ ⊤) ∧
    ∀ α : ℝ, G.twoLawDivergenceOrder P Q s < (α : EReal) → G.twoLawPoweredSum P Q α s = ⊤ := by
  exact ⟨fun α => ⟨twoLawPoweredStep_twoLawPoweredSum_of_isProperLaw hPp hQ α,
      fun Y hY =>
      twoLawPoweredSum_le_of_step_eq_of_isProperLaw hPp hQ α hY,
      monotone_twoLawPoweredIter P
      Q α, iSup_twoLawPoweredIter_of_isProperLaw hPp hQ α⟩, fun R =>
      twoLawPoweredSum_one hPp
      hPsub Q R, fun α hα R => ⟨twoLawPoweredSum_pos_of_isDrawnRows_right hPp hPsub hQ α R,
      twoLawPoweredSum_le_one_of_isDrawnRows_right hPp hPsub hQ hα R⟩,
      twoLawPoweredSum_zero P
      Q s, twoLawPoweredSum_zero_le_one_of_isDrawnRows_right hPp hPsub hQ s,
      twoLawPoweredSum_zero_eq_one_iff_of_maskPricing s hγ hm hPp hPA hQ,
      convexOn_log_twoLawPoweredSum_of_isDrawnRows_right hPp hPsub hQ s,
      hasDerivWithinAt_log_twoLawPoweredSum_of_isDrawnRows_right hPp hPsub hQ s,
      monotoneOn_renyiDivergence_of_isDrawnRows_right hPp hPsub hQ s,
      tendsto_renyiDivergence_of_isDrawnRows_right hPp hPsub hQ s,
      one_le_twoLawDivergenceOrder hPp hPsub Q s,
      twoLawPoweredSum_ne_top_of_lt_twoLawDivergenceOrder_of_isDrawnRows_right hPp hPsub
      hQ s,
      twoLawPoweredSum_eq_top_of_twoLawDivergenceOrder_lt hPp hPsub Q s⟩

/-- **E-II-28(c), invariance under a tree map** (II.28(c), last sentence). `KL`
and every `D_α` are invariant under a bijection of derivations applied to both laws: if a
bijection from the derivations of `s` on `G` onto the derivations of `s′` on a second skeleton
`G′` carries the probabilities of `P` and `Q` to those of `P′` and `Q′`, the divergences read on
`G′` are the ones read on `G` — a reading through a tree map is the same reading.

Reading: `P`, `Q` are any row assignments on `G` (the II.28 setting — `P` a pricing output, drawn
rows of a cut pricing, or the pricing of an admissible mask read from `s`, `Q` a pricing output or
drawn rows — among them); the
tree map is an `Equiv` of the derivation types, and `P′`, `Q′` are any row assignments on `G′`
whose derivation probabilities match along it (the clause places no condition on the second
skeleton: the reading is of the laws, not of their rows); "every `D_α`" is every real order.

Widened: productivity of `G` (`hprod`) and the law
hypotheses `hP`, `hQ` are not read. -/
theorem treeDivergence_renyiDivergence_eq_of_equiv {V : Type*} [Fintype V] (G : Skeleton V)
    (s : V) (P Q : G.ProdFun)
    {V' : Type*} [Fintype V'] (G' : Skeleton V') (s' : V')
    (P' Q' : G'.ProdFun) (e : G.Derivation s ≃ G'.Derivation s')
    (heP : ∀ τ : G.Derivation s, (e τ).prob P' = τ.prob P)
    (heQ : ∀ τ : G.Derivation s, (e τ).prob Q' = τ.prob Q) :
    VisitKL.treeDivergence G' s' P' Q' = VisitKL.treeDivergence G s P Q ∧
    ∀ α : ℝ, G'.renyiDivergence P' Q' α s' = G.renyiDivergence P Q α s := by
  exact ⟨Skeleton.treeDivergence_eq_of_equiv e heP heQ,
    Skeleton.renyiDivergence_eq_of_equiv e heP heQ⟩

/-- **E-II-29(a)** (II.29(a) and II.D16; the Rényi ladder as power means). At
every priced grammar (and at the cut triple of every cut pricing), at every rule `R`: the power
mean of order `−1` is the solved charge, `pm^m_{−1}(R) = Γ̄(R)` (the fixed-point equation); for
`α > 0`, `α ≠ 1`, `H_α(R) = ln n_R + (α/(1−α)) ln(pm^m_{−1}(R)/pm^m_{−α}(R))`; the Shannon rung is
`H_1(R) = ln n_R + ⟨ln Γ̄(·) − ln m⟩_R − ln Γ̄(R)` and the min-entropy rung is
`H_∞(R) = ln n_R − ln(Γ̄(R)/min_p(Γ̄(p)/m_p))`; `H_0(R) = ln n_R`; `α ↦ H_α(R)` is nonincreasing on
`[0, ∞]`; for `α > 0` (the endpoint `∞` included), `H_α(R) ≤ ln n_R = H_0(R)` with equality iff
`Γ̄(p)/m_p` is constant on `R` — the power-mean inequalities. The compounding of the ladder over a
derivation at the Shannon order and at no other order is II.9(c), II.10:
`entropyLedger_eq_derivationEntropy`, `derivationDiversity_eq_prod_rowRenyi_one_of_isDrawnRows`,
`witness_strictLadder_maxDiversity_ne_renyiDiversity` (not restated).

Reading: a triple is `IsDrawnTriple` (standing clause (i): row identities at the cut triple);
`pm^m_{−α} = G.sharePowerMean m Γp α` (so `pm^m_{−1}` is order argument `1`), `H_α =
G.rowRenyiEntropy Q α` (`H_1` the Shannon entropy `DerivationLaw.ruleEntropy` of the row, `H_0 = ln
n_R`), `H_∞ = G.rowMinEntropy Q`; `min_p` is the infimum over the (nonempty) productions of `R`;
"nonincreasing on `[0, ∞]`" is `AntitoneOn` over `[0, ∞)` together with `H_∞ ≤ H_α` for every
`α ≥ 0`; "constant on `R`" is equality of `Γ̄(p)/m_p` at every two productions.

Widened: productivity of `G` (`hprod`) is not read.

Kept, though the proof does not read it: `α ≥ 0`, in the bound by the min-entropy. The Rényi
entropies of a row are read at orders `≥ 0`. -/
theorem rowRenyiEntropy_ladder_sharePowerMean {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (Q m : G.ProdFun) (Γ : V → ℝ) (Γp : G.ProdFun)
    (hQ : IsDrawnTriple G Q m Γ Γp) (R : V) :
    G.sharePowerMean m Γp 1 R = Γ R ∧
    (∀ α : ℝ, 0 < α → α ≠ 1 →
      G.rowRenyiEntropy Q α R = Real.log (G.n R : ℝ) +
        α / (1 - α) * Real.log (G.sharePowerMean m Γp 1 R / G.sharePowerMean m Γp α R)) ∧
    G.rowRenyiEntropy Q 1 R = Real.log (G.n R : ℝ) +
      G.pricedAvg Q R (fun p => Real.log (Γp R p) - Real.log (m R p)) - Real.log (Γ R) ∧
    G.rowMinEntropy Q R = Real.log (G.n R : ℝ) - Real.log (Γ R / ⨅ p : G.Production R, Γp R p / m R
        p) ∧
    G.rowRenyiEntropy Q 0 R = Real.log (G.n R : ℝ) ∧
    AntitoneOn (fun α : ℝ => G.rowRenyiEntropy Q α R) (Set.Ici 0) ∧
    (∀ α : ℝ, 0 ≤ α → G.rowMinEntropy Q R ≤ G.rowRenyiEntropy Q α R) ∧
    (∀ α : ℝ, 0 < α →
      G.rowRenyiEntropy Q α R ≤ Real.log (G.n R : ℝ) ∧
      (G.rowRenyiEntropy Q α R = Real.log (G.n R : ℝ) ↔
        ∀ p q : G.Production R, Γp R p / m R p = Γp R q / m R q)) ∧
    G.rowMinEntropy Q R ≤ Real.log (G.n R : ℝ) ∧
    (G.rowMinEntropy Q R = Real.log (G.n R : ℝ) ↔
      ∀ p q : G.Production R, Γp R p / m R p = Γp R q / m R q) := by
  exact (RenyiRowLadder.isPricedRow_of_drawn G hQ R).ladder

/-- **E-II-29(b)** (II.29(b); the pressure, named). At every priced grammar
(and every cut law) and start `s`: `𝒫(0) = b` is the growth rate of the census; `β*` is the root
of `𝒫` when a cyclic component is reachable and the census grows, and is `0` otherwise; at order
two `Y_2(s) = Σ_n S_n(2)` is the collision probability; `𝒫` is convex, and wherever `𝒫′(β)` exists
the non-degeneracy `h(β) = 𝒫(β) − β𝒫′(β)` is minus the Legendre transform of `𝒫` at the conjugate
slope, `h(β) = −𝒫*(𝒫′(β))` with `𝒫*(a) := sup_β (aβ − 𝒫(β))`; `λ(1) = −𝒫′_−(1)` is the entropy rate
per node in the sense of (c) (`equipartition_theory`). These are the notions of the thermodynamic
formalism, read at the derivation law.

Reading: `b = censusGrowth`, `𝒫 = pressure` (`EReal`) with real reading `realPressure`,
`β* = discoveryExponent`, `Y_2 = collisionProbability`, `S_n = strataSum`, `h = tangentIntercept`,
`λ(1) = leftSlopeAtOne`, `𝒫′_− = ConvexPressure.leftDeriv`; "the root" is the unique root on
`β ≥ 0` (as `pressure_le_coe_leastCharge_of_isDrawnRows`(d)); "otherwise" is: the census does not
grow (`b ≤ 0`) or no cyclic component is reachable; "`𝒫` is convex" is read on the real pressure
when a cyclic component is reachable (otherwise `𝒫 ≡ −∞`,
`pressure_le_coe_leastCharge_of_isDrawnRows`(a)); "wherever `𝒫′(β)` exists" carries the pressure
real near `β` (as `discoveryExponent_bounds_of_tangentIntercept`), and `𝒫*` is the `EReal` supremum
over all real orders; the last clause is the definition of `λ(1)`, and where no cyclic component is
reachable both its sides read `0` (the real pressure is the constant `0`, its reading of `−∞`).

Widened: productivity of `G` (`hprod`) is not read. -/
theorem censusGrowth_eq_pressure_zero {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (s : V) :
    G.censusGrowth Q s = G.pressure Q s 0 ∧
    (0 < G.censusGrowth Q s → ¬ Condensation.IsAcyclicBelow G s →
      G.realPressure Q s (G.discoveryExponent Q s) = 0 ∧
      ∀ β : ℝ, 0 ≤ β → G.realPressure Q s β = 0 → β = G.discoveryExponent Q s) ∧
    (G.censusGrowth Q s ≤ 0 ∨ Condensation.IsAcyclicBelow G s → G.discoveryExponent Q s = 0) ∧
    G.collisionProbability Q s = ∑' n : ℕ, G.strataSum Q s n 2 ∧
    (¬ Condensation.IsAcyclicBelow G s → ConvexOn ℝ Set.univ (G.realPressure Q s)) ∧
    (∀ β d : ℝ,
      (∀ᶠ β' in 𝓝 β, G.pressure Q s β' ≠ ⊥ ∧ G.pressure Q s β' ≠ ⊤) →
      HasDerivAt (G.realPressure Q s) d β →
      ((G.tangentIntercept Q s β : ℝ) : EReal) =
        -⨆ β' : ℝ, (((d * β' : ℝ) : EReal) - G.pressure Q s β')) ∧
    G.leftSlopeAtOne Q s = -ConvexPressure.leftDeriv (G.realPressure Q s) 1 := by
  exact ⟨censusGrowth_eq G Q s, fun hg hc =>
      discoveryExponent_root_of_isDrawnRows hQ hg hc,
      fun h => CensusPressure.discoveryExponent_eq_zero_of_nonpos_or_isAcyclicBelow hQ h,
      CensusPressure.collisionProbability_eq_tsum_strataSum G Q s, fun hc =>
      convexOn_realPressure_of_isDrawnRows hQ hc, fun β d hfin hd =>
      CensusPressure.tangentIntercept_eq_neg_iSup hQ β d hfin hd, leftSlopeAtOne_eq G Q s⟩

/-- **E-II-29(c)** (II.29(c); equipartition). At every priced grammar (and
every cut law) and start `s`, let a cyclic component be reachable from `s` and let `𝒫` be
differentiable at `1`. Along the sizes of an occupied residue class of a lowest dominant component
at order one (`𝒫` finite near `1`), under the law conditioned on `|τ| = n`, `s_P(τ)/n → λ(1)` in
probability. Differentiability at `1` cannot be dropped:
`witness_equipartitionCornerGrammar_not_tendsto_codeLength` (W-II.29). At a corner the interval form
is `equipartition_interval_leftDeriv_rightDeriv`; the law of `s_P(τ)/n` inside that interval is not
a function of the pressure (`witness_equipartitionCorner_one_pressure_two_laws`).

Reading: "a cyclic component is reachable" is `¬ Condensation.IsAcyclicBelow G s` (then `𝒫` is real
everywhere, `pressure_le_coe_leastCharge_of_isDrawnRows`(a), so `realPressure` is junk-free);
`s_P(τ) = τ.codeLength Q`, `|τ| = DerivationLaw.nodeCount τ`, `λ(1) = leftSlopeAtOne` (at a point of
differentiability it is `−𝒫′(1)`); the conditioned law is `ProbabilityTheory.cond` on `{|τ| = n}`,
and "in probability" is: for every `ε > 0` the conditioned mass of `{|s_P(τ)/n − λ(1)| > ε}` tends
to `0`. "A lowest dominant component" and its rule are read universally, as in
`exists_strataConvergeAlong_occupiedClasses` (every `C` with `IsLowestDominantComponent Q s C 1`,
every rule `R ∈ C`), and "an occupied residue class" as the union of the occupied classes above a
threshold (`occupiedClasses C s R n₀`), the strongest reading; the conjunct that every such size
carries positive mass (`S_n(1) > 0`, II.D12) makes the conditioning non-junk (a null conditioning
event gives the zero measure). -/
theorem equipartition_theory {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hprod : G.Productive) (Q : G.ProdFun) (hQ : IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) (s : V) :
    ¬ Condensation.IsAcyclicBelow G s → DifferentiableAt ℝ (G.realPressure Q s) 1 →
    ∀ C : G.CycComponent, G.IsLowestDominantComponent Q s C 1 → ∀ R ∈ C.1, ∃ n₀ : ℕ,
      (∀ n ∈ G.occupiedClasses C.1 s R n₀,
        0 < G.derivationMeasure Q hQp s {τ | DerivationLaw.nodeCount τ = n}) ∧
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ => ProbabilityTheory.cond (G.derivationMeasure Q hQp s)
            {τ | DerivationLaw.nodeCount τ = n}
            {τ | ε < |τ.codeLength Q / (n : ℝ) - G.leftSlopeAtOne Q s|})
          (atTop ⊓ 𝓟 (G.occupiedClasses C.1 s R n₀)) (𝓝 0) := by
  exact SizeEquipartition.equipartition_theory G hprod Q hQ hQp s

/-- **W-II.29** (the skeleton of the witness of E-II-29(c)): rules `S = 0`, `A = 1`, `B = 2`;
`S → ⟨A⟩ | ⟨B⟩` (productions `0, 1`), `A → a_1⟨A⟩ | a_2⟨A⟩ | e` (`0, 1` stays, `2` exit),
`B → b_1⟨B⟩ | b_2⟨B⟩ | f` (`0, 1` stays, `2` exit). -/
def equipartitionCornerGrammar : Skeleton (Fin 3) where
  Production R := Fin (![2, 3, 3] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S :=
    if (R = 0 ∧ p.val = 0 ∧ S = 1) ∨ (R = 0 ∧ p.val = 1 ∧ S = 2) ∨
      (R = 1 ∧ p.val ≤ 1 ∧ S = 1) ∨ (R = 2 ∧ p.val ≤ 1 ∧ S = 2) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **E-II-29(c), witness W-II.29** (II.29(c): differentiability at `1` cannot be dropped). On `S →
⟨A⟩ | ⟨B⟩`, `A → a_1⟨A⟩ | a_2⟨A⟩ | e`, `B → b_1⟨B⟩ | b_2⟨B⟩ | f`, with the
rows of `A` and `B` at `(0.4, 0.2, 0.4)` and `(0.3, 0.3, 0.4)` — pricing outputs of unique share
vectors at any charge (I.21(a)): `𝒫_A(β) = ln(0.4^β + 0.2^β)` and `𝒫_B(β) = ln(2·0.3^β)` tie at
`β = 1` with different slopes, so `𝒫 = max(𝒫_A, 𝒫_B)` has a corner there (left slope
`ln 0.3 ≈ −1.20397`, right slope `(0.4 ln 0.4 + 0.2 ln 0.2)/0.6 ≈ −1.14734`); both components are
lowest dominant at order one and feed `S_n(1)` at the same exponential rate, the size-conditioned
law is a non-degenerate mixture, and `s_P(τ)/n` converges in distribution to a two-point law — at
`λ_A = −(⅔ ln 0.4 + ⅓ ln 0.2)` with the mass of `S → ⟨A⟩` and at `λ_B = −ln 0.3` with the mass of
`S → ⟨B⟩` — hence in probability to nothing, along the occupied residue classes.

Reading: the rows of `A` and `B` are named by their outputs; the row of `S` is left free, as the
clause leaves it (a pricing output, so both of its entries are positive: the mixture is
non-degenerate); the existence clause is: at every positive charge a priced grammar with those rows
exists (I.21(a)). `{A}`, `{B}` are stated as `∃ C, C.1 = {1}` with conclusions `∀ C, C.1 = {1} → …`
(no membership proof inside a statement), as `witness_cornerPressureGrammar_not_differentiableAt`
does. "Converges in distribution to the two-point law" is stated as: for every `ε` with `0 < ε <
|λ_A − λ_B|` the conditioned mass within `ε` of `λ_A` tends to `P(S → ⟨A⟩)` and within `ε` of `λ_B`
to `P(S → ⟨B⟩)` (the two masses summing to one; a window wider than the gap would catch both atoms);
"in probability to nothing" is: no constant `c` has the conditioned mass of `{|s_P/n − c| > ε}`
tending to `0` for every `ε > 0` along the occupied classes of either component. The two slopes are
stated by their exact expressions; the decimals are their numerical values. -/
theorem witness_equipartitionCornerGrammar_not_tendsto_codeLength :
    (∀ γ : equipartitionCornerGrammar.ProdFun, equipartitionCornerGrammar.IsPositiveCharge γ →
      ∃ P : equipartitionCornerGrammar.PricedGrammar, P.charge = γ ∧
        (∀ p, P.output 1 p = if p.val = 1 then 1 / 5 else 2 / 5) ∧
        ∀ p, P.output 2 p = if p.val ≤ 1 then 3 / 10 else 2 / 5) ∧
    (∃ C : equipartitionCornerGrammar.CycComponent, C.1 = {1}) ∧ (∃ C :
        equipartitionCornerGrammar.CycComponent, C.1 = {2}) ∧
    ∀ P : equipartitionCornerGrammar.PricedGrammar,
      (∀ p, P.output 1 p = if p.val = 1 then 1 / 5 else 2 / 5) →
      (∀ p, P.output 2 p = if p.val ≤ 1 then 3 / 10 else 2 / 5) →
      equipartitionCornerGrammar.IsAdmissibleGrammar 0 P.charge ∧
      equipartitionCornerGrammar.IsSubcriticalLaw P.output ∧
      (∀ C : equipartitionCornerGrammar.CycComponent, C.1 = {1} → ∀ β : ℝ,
        equipartitionCornerGrammar.componentPressure P.output C β =
          ((Real.log ((2 / 5 : ℝ) ^ β + (1 / 5 : ℝ) ^ β) : ℝ) : EReal)) ∧
      (∀ C : equipartitionCornerGrammar.CycComponent, C.1 = {2} → ∀ β : ℝ,
        equipartitionCornerGrammar.componentPressure P.output C β =
          ((Real.log (2 * (3 / 10 : ℝ) ^ β) : ℝ) : EReal)) ∧
      (∀ β : ℝ, P.pressure 0 β =
        ((max (Real.log ((2 / 5 : ℝ) ^ β + (1 / 5 : ℝ) ^ β))
          (Real.log (2 * (3 / 10 : ℝ) ^ β)) : ℝ) : EReal)) ∧
      (∀ C : equipartitionCornerGrammar.CycComponent, C.1 = {1} →
        equipartitionCornerGrammar.IsLowestDominantComponent P.output 0 C 1) ∧
      (∀ C : equipartitionCornerGrammar.CycComponent, C.1 = {2} →
        equipartitionCornerGrammar.IsLowestDominantComponent P.output 0 C 1) ∧
      ConvexPressure.leftDeriv (P.realPressure 0) 1 = Real.log (3 / 10) ∧
      ConvexPressure.rightDeriv (P.realPressure 0) 1 =
        (2 / 5 * Real.log (2 / 5) + 1 / 5 * Real.log (1 / 5)) / (3 / 5) ∧
      ¬ DifferentiableAt ℝ (P.realPressure 0) 1 ∧
      (∀ ε : ℝ, 0 < ε →
        ε < |(2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5)) - Real.log (3 / 10)| →
        Tendsto (fun n : ℕ => ProbabilityTheory.cond (P.derivationMeasure 0)
            {τ | DerivationLaw.nodeCount τ = n}
            {τ | |τ.codeLength P.output / (n : ℝ) -
              -(2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5))| < ε})
          atTop (𝓝 (ENNReal.ofReal (P.output 0 (0 : Fin 2))))) ∧
      (∀ ε : ℝ, 0 < ε →
        ε < |(2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5)) - Real.log (3 / 10)| →
        Tendsto (fun n : ℕ => ProbabilityTheory.cond (P.derivationMeasure 0)
            {τ | DerivationLaw.nodeCount τ = n}
            {τ | |τ.codeLength P.output / (n : ℝ) - -Real.log (3 / 10)| < ε})
          atTop (𝓝 (ENNReal.ofReal (P.output 0 (1 : Fin 2))))) ∧
      ∀ C : equipartitionCornerGrammar.CycComponent, (C.1 = {1} ∨ C.1 = {2}) → ∀ R ∈ C.1, ∀ n₀ : ℕ,
        ¬ ∃ c : ℝ, ∀ ε : ℝ, 0 < ε →
          Tendsto (fun n : ℕ => ProbabilityTheory.cond (P.derivationMeasure 0)
              {τ | DerivationLaw.nodeCount τ = n}
              {τ | ε < |τ.codeLength P.output / (n : ℝ) - c|})
            (atTop ⊓ 𝓟 (equipartitionCornerGrammar.occupiedClasses C.1 0 R n₀)) (𝓝 0) := by
  exact EquipartitionCornerWitness.equipartition_corner_witness

/-- **E-II-29(d)** (II.29(d); equipartition at a corner, the interval form).
At every priced grammar (and every cut law) and start `s`, under the hypotheses of (c) without
differentiability at `1` — a cyclic component reachable from `s` (then `𝒫` is real everywhere,
hence finite near `1`), the sizes of an occupied residue class of a lowest dominant component at
order one — the one-sided slopes `𝒫′_−(1) ≤ 𝒫′_+(1)` exist by convexity, and for every `ε > 0`,
under the law conditioned on `|τ| = n`, the probability that `s_P(τ)/n` lies in
`[−𝒫′_+(1) − ε, −𝒫′_−(1) + ε]` tends to `1` along those sizes. At a differentiable `𝒫` the
interval is the point `λ(1)` and (d) is (c) (`equipartition_theory`); both ends can carry mass in
the limit (`witness_equipartitionCornerGrammar_not_tendsto_codeLength`, W-II.29); the law inside the
interval is not a function of the pressure: `witness_equipartitionCorner_one_pressure_two_laws`.

Reading: every object is the one of (c) — `¬ Condensation.IsAcyclicBelow G s`,
`s_P(τ) = τ.codeLength Q`, `|τ| = DerivationLaw.nodeCount τ`, the conditioned law
`ProbabilityTheory.cond` on `{|τ| = n}`, the universal reading of the lowest dominant component and
its rule, the occupied residue classes above a threshold (`occupiedClasses C s R n₀`) with the
positive-mass conjunct making the conditioning non-junk. The one-sided slopes are the library
`ConvexPressure.leftDeriv`, `ConvexPressure.rightDeriv` (derivatives within `Iio 1`, `Ioi 1`), as in
`pressure_le_coe_leastCharge_of_isDrawnRows`, `witness_cornerPressureGrammar_not_differentiableAt`;
since `derivWithin` is junk `0` where no one-sided derivative exists, "exist" is stated as the two
`HasDerivWithinAt` conjuncts, and their order as `leftDeriv ≤ rightDeriv`. The interval is the
closed `Set.Icc`. -/
theorem equipartition_interval_leftDeriv_rightDeriv {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (hprod : G.Productive) (Q : G.ProdFun) (hQ : IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) (s : V) :
    ¬ Condensation.IsAcyclicBelow G s →
      HasDerivWithinAt (G.realPressure Q s)
          (ConvexPressure.leftDeriv (G.realPressure Q s) 1) (Set.Iio 1) 1 ∧
      HasDerivWithinAt (G.realPressure Q s)
          (ConvexPressure.rightDeriv (G.realPressure Q s) 1) (Set.Ioi 1) 1 ∧
      ConvexPressure.leftDeriv (G.realPressure Q s) 1 ≤
          ConvexPressure.rightDeriv (G.realPressure Q s) 1 ∧
      ∀ C : G.CycComponent, G.IsLowestDominantComponent Q s C 1 → ∀ R ∈ C.1, ∃ n₀ : ℕ,
        (∀ n ∈ G.occupiedClasses C.1 s R n₀,
          0 < G.derivationMeasure Q hQp s {τ | DerivationLaw.nodeCount τ = n}) ∧
        ∀ ε : ℝ, 0 < ε →
          Tendsto (fun n : ℕ => ProbabilityTheory.cond (G.derivationMeasure Q hQp s)
              {τ | DerivationLaw.nodeCount τ = n}
              {τ | τ.codeLength Q / (n : ℝ) ∈
                Set.Icc (-ConvexPressure.rightDeriv (G.realPressure Q s) 1 - ε)
                  (-ConvexPressure.leftDeriv (G.realPressure Q s) 1 + ε)})
            (atTop ⊓ 𝓟 (G.occupiedClasses C.1 s R n₀)) (𝓝 1) := by
  exact fun hc => ⟨hasDerivWithinAt_leftDeriv_realPressure_one hQ hc,
      hasDerivWithinAt_rightDeriv_realPressure_one hQ hc,
      leftDeriv_le_rightDeriv_realPressure_one hQ hc,
      SizeEquipartition.exists_occupiedClasses_tendsto_cond_codeLength_mem_Icc G hprod Q hQ
      hQp s hc⟩

open EquipartitionCornerWitness in
/-- **E-II-29(d), witness: every split occurs at one pressure** (II.29(d), W-II.29; a witness
grammar). On `S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩ | ⟨A⟩ | ε`, `B → ⟨B⟩ | ⟨B⟩ | ε`, at every positive charge `γ`
and every `0 < t < 1` some priced grammar has charge `γ`, the rows `(2/5, 1/5, 2/5)` at `A` and
`(3/10, 3/10, 2/5)` at `B`, and probability `t` at `S → ⟨A⟩`. Its pressure at `S` is
`max(ln((2/5)^β + (1/5)^β), ln(2·(3/10)^β))` at every order `β`, whatever `t` is. Under the
law conditioned on size `n`, the mass of the code length per node within `ε` of the one end `λ_A`
tends to `t`, and the mass within `ε` of the other end `λ_B` tends to `1 − t`, for every
`0 < ε < |λ_A − λ_B|`.

Reading: `λ_A = −(⅔ ln(2/5) + ⅓ ln(1/5))` and `λ_B = −ln(3/10)`; the skeleton is
`EquipartitionCornerWitness.skeleton`, with `S, A, B` the rules `0, 1, 2`; the conditioned law is
`ProbabilityTheory.cond` on `{|τ| = n}`. -/
theorem witness_equipartitionCorner_every_split {γ : skeleton.ProdFun}
    (hγ : skeleton.IsPositiveCharge γ)
    {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ∃ P : skeleton.PricedGrammar, P.charge = γ ∧
      (∀ p, P.output 1 p = if p.val = 1 then 1 / 5 else 2 / 5) ∧
      (∀ p, P.output 2 p = if p.val ≤ 1 then 3 / 10 else 2 / 5) ∧ P.output 0 toOne = t ∧
      (∀ β : ℝ, skeleton.pressure P.output 0 β =
        ((max (Real.log ((2 / 5 : ℝ) ^ β + (1 / 5 : ℝ) ^ β))
          (Real.log (2 * (3 / 10 : ℝ) ^ β)) : ℝ) : EReal)) ∧
      ∀ ε : ℝ, 0 < ε →
        ε < |(2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5)) - Real.log (3 / 10)| →
        Tendsto (fun n : ℕ => ProbabilityTheory.cond (P.derivationMeasure 0)
            {τ | DerivationLaw.nodeCount τ = n}
            {τ | |τ.codeLength P.output / (n : ℝ) -
              -(2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5))| < ε})
          atTop (𝓝 (ENNReal.ofReal t)) ∧
        Tendsto (fun n : ℕ => ProbabilityTheory.cond (P.derivationMeasure 0)
            {τ | DerivationLaw.nodeCount τ = n}
            {τ | |τ.codeLength P.output / (n : ℝ) - -Real.log (3 / 10)| < ε})
          atTop (𝓝 (ENNReal.ofReal (1 - t))) := by
  exact exists_pricedGrammar_rows_startRow hγ h0 h1

open EquipartitionCornerWitness in
/-- **E-II-29(d), witness: one pressure, two limit laws** (II.29(d), W-II.29; a witness grammar). On
the same skeleton, at every positive charge, two priced grammars with that charge have the same
pressure at `S` at every order, while the mass within `ε` of `λ_A` tends to `1/2` for the one and to
`1/3` for the other. So the limit law of the code length per node at a corner is not a function of
the pressure.

Reading: as in `witness_equipartitionCorner_every_split`. -/
theorem witness_equipartitionCorner_one_pressure_two_laws {γ : skeleton.ProdFun}
    (hγ : skeleton.IsPositiveCharge γ) :
    ∃ P P' : skeleton.PricedGrammar, P.charge = γ ∧ P'.charge = γ ∧
      (∀ β : ℝ, skeleton.pressure P.output 0 β = skeleton.pressure P'.output 0 β) ∧
      ∀ ε : ℝ, 0 < ε →
        ε < |(2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5)) - Real.log (3 / 10)| →
        Tendsto (fun n : ℕ => ProbabilityTheory.cond (P.derivationMeasure 0)
            {τ | DerivationLaw.nodeCount τ = n}
            {τ | |τ.codeLength P.output / (n : ℝ) -
              -(2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5))| < ε})
          atTop (𝓝 (ENNReal.ofReal (1 / 2))) ∧
        Tendsto (fun n : ℕ => ProbabilityTheory.cond (P'.derivationMeasure 0)
            {τ | DerivationLaw.nodeCount τ = n}
            {τ | |τ.codeLength P'.output / (n : ℝ) -
              -(2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5))| < ε})
          atTop (𝓝 (ENNReal.ofReal (1 / 3))) := by
  exact exists_pressure_eq_and_limitLaw_ne hγ

/-- **E-II-30(a)** (II.30(a) and II.D15; one solve, one share vector). At every
pricing output `Q` at a charge `γ` on an admissible skeleton and every positive charge `γ′` on it:
`Γ̄^{γ′}_Q = (I − M_Q)^{-1} d^{γ′}` with `d^{γ′}(R) = Σ_p Q(p|R) γ′(p)`, and `Γ̄^{γ′}_Q` is the
expected `γ′`-charge under `Q` (I.D11, read at a pricing output; II.1(e)); `m_{γ→γ′}` is the unique
share vector at `γ′` whose pricing output is `Q` (I.21(a)), so `Γ̄_{γ′, m_{γ→γ′}} = Γ̄^{γ′}_Q` and
`Γ̄_{γ′, m_{γ→γ′}}(·) = Γ̄^{γ′}_Q(·)`. At the cut law of a cut pricing the identification is the
re-chart reading by construction: `integral_pathStat_piece_eq_solvedCharge`(b) at `γ′ = B`.

Reading: `Q = P.output` of a priced grammar `P` (its charge is `γ`, any share vector); `γ′` is `B`;
`Γ̄^{γ′}_Q = G.expectedCharge B Q`, `d^{γ′} = G.chargePerNode B Q`,
`M_Q = G.meanMatrix Q`, `Γ̄^{γ′}_Q(·) = G.prodChargeAtExpected B Q`,
`m_{γ→γ′} = G.chartInv B Q`; `(I − M_Q)^{-1}` is the matrix
inverse with its invertibility stated (non-junk); "the expected `γ′`-charge" is the mean
of `pathStat B` under the derivation law of `Q`, with integrability;
`Γ̄_{γ′,m} = G.chargedLfp B m` (the fixed point of I.10) and
`Γ̄_{γ′,m}(·) = G.prodChargeFun B Γ̄_{γ′,m}`; "the unique share vector at
`γ′` whose pricing output is `Q`" is `∃!` over share vectors of `G.chart B m = Q`, identified with
`chartInv B Q`. The parenthetical "`Q` is proper, strictly positive and subcritical by I.13" is
I.13's content, not restated. -/
theorem cross_reading_output {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hprod : G.Productive) (P : G.PricedGrammar) (B : G.ProdFun)
    (hB : G.IsPositiveCharge B) :
    IsUnit (1 - G.meanMatrix P.output) ∧
    G.expectedCharge B P.output = (1 - G.meanMatrix P.output)⁻¹ *ᵥ G.chargePerNode B P.output ∧
    (∀ R : V, Integrable (fun τ : G.Derivation R => τ.pathStat B) (P.derivationMeasure R) ∧
      P.statMean B R = G.expectedCharge B P.output R) ∧
    (∃! m : G.ProdFun, G.IsShareVector m ∧ G.chart B m = P.output) ∧
    G.IsShareVector (G.chartInv B P.output) ∧
    G.chart B (G.chartInv B P.output) = P.output ∧
    G.chargedLfp B (G.chartInv B P.output) = G.expectedCharge B P.output ∧
    G.prodChargeFun B (G.chargedLfp B (G.chartInv B P.output))
        = G.prodChargeAtExpected B P.output := by
  exact CrossAgreement.cross_reading_output hprod P B hB

/-- **E-II-30(b)** (II.30(b); agreement). At every pricing output `Q` on an
admissible skeleton (and every cut law, as a statement about `Q`) and every positive charge `γ′`:
`m_{γ→γ′} = 𝟙` iff `Q` is the equal-share pricing at `γ′`. Hence when `Q` is the equal-share pricing
at `γ`: `m_{γ→γ′} = 𝟙` iff the equal-share pricings at `γ` and at `γ′` coincide iff `m_{γ′→γ} = 𝟙`.

Reading: `Q` ranges over `IsDrawnRows`; `γ`, `γ′` are `A`, `B`; `m_{γ→γ′} = G.chartInv B Q`,
`𝟙 = G.equalShares`; "the equal-share pricing at `γ′`" is `G.chart B G.equalShares` (the output at
the fixed point of I.10); `m_{γ′→γ} = G.chartInv A (G.chart B G.equalShares)` (II.D15, the roles
exchanged); `A` is a positive charge in the second sentence. -/
theorem cross_agreement_criterion {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hprod : G.Productive) (Q : G.ProdFun) (hQ : IsDrawnRows G Q)
    (A B : G.ProdFun) (hA : G.IsPositiveCharge A) (hB : G.IsPositiveCharge B) :
    (G.chartInv B Q = G.equalShares ↔ Q = G.chart B G.equalShares) ∧
    (Q = G.chart A G.equalShares →
      (G.chartInv B Q = G.equalShares ↔ G.chart A G.equalShares = G.chart B G.equalShares) ∧
      (G.chart A G.equalShares = G.chart B G.equalShares ↔
        G.chartInv A (G.chart B G.equalShares) = G.equalShares)) := by
  exact CrossAgreement.cross_agreement_criterion hprod hQ hA hB

/-- **E-II-30(c)** (II.30(c); scale). Rescaling `γ` by `c > 0` changes nothing (I.18): the pricing
output at `cγ` is the one at `γ`, at every share vector and at every other `m`. Rescaling `γ′` by
`c` scales `Γ̄^{γ′}_Q` and `Γ̄^{γ′}_Q(·)` by `c` and leaves `m_{γ→γ′}` fixed: the cross shares, the
agreement criterion and the residual depend only on the directions of the two charges, while the
cross expected charges carry `γ′`'s scale.

Reading: `Q` is any row assignment (the rows of the drawn laws, standing clause (i), among them);
`γ`, `γ′` are `A`, `B` (any production functions); `cγ`, `cγ′` are the pointwise products; "the
pricing output at `γ`" is `G.chart A m`; "the cross shares, the agreement
criterion and the residual depend only on the directions" is stated as the invariance of `chartInv`,
`workShare`, `agreementResidual` and `agreementResidualFrom` under `B ↦ cB` (the criterion
`m_{γ→γ′} = 𝟙` is a statement about `chartInv`). JUNK VALUE: `G.expectedCharge B Q` reads `0` at a
rule where its series diverges, as it may at a `Q` that is not subcritical; there the identities
compare these values and say nothing about the expected charge.

Widened: productivity of `G` (`hprod`), the
drawn-rows
hypothesis `hQ` and positivity of the charges `A`, `B` (`hA`, `hB`) are not read. -/
theorem cross_reading_rescale {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (Q : G.ProdFun)
    (A B : G.ProdFun) (c : ℝ)
    (hc : 0 < c) :
    (∀ m : G.ProdFun,
      G.chart (fun R p => c * A R p) m = G.chart A m) ∧
    G.expectedCharge (fun R p => c * B R p) Q = c • G.expectedCharge B Q ∧
    G.prodChargeAtExpected (fun R p => c * B R p) Q = (fun R p =>
        c * G.prodChargeAtExpected B Q R p) ∧
    G.chartInv (fun R p => c * B R p) Q = G.chartInv B Q ∧
    G.workShare (fun R p => c * B R p) Q = G.workShare B Q ∧
    G.agreementResidual (fun R p => c * B R p) Q = G.agreementResidual B Q ∧
    G.agreementResidualFrom (fun R p => c * B R p) Q = G.agreementResidualFrom B Q := by
  exact CrossAgreement.cross_reading_rescale Q A B hc

/-- **E-II-30(d)** (II.30(d) and II.D15; the residual). At every pricing output
`Q` on a skeleton (and every cut law, as a statement about `Q`), every positive
charge `γ′` and every start `s`: the work distribution `m_{γ→γ′}|_R/n_R` is a probability row;
`res_R = KL(m_{γ→γ′}|_R/n_R ‖ uniform on R) ≥ 0`, zero iff the cross shares are equal at `R`;
`res_s = Σ_R v^Q_s(R) res_R` is finite and zero iff `m_{γ→γ′} = 𝟙` at every rule reachable from `s`.

Reading: `γ′` is `B`; `m_{γ→γ′}|_R/n_R` is `G.workShare B Q` at `R`,
`res_R = G.agreementResidual B Q R`, `res_s = G.agreementResidualFrom B Q s`,
`v^Q_s = treeLawVisitation Q s` (its `HasSum` stated: "finite" is the convergence of the Neumann
series, the sum over rules being finite); `KL(m_{γ→γ′}|_R/n_R ‖ uniform)` is `VisitKL.rowKL` of that
row against the uniform row `1/n_R` (averaged law first); "the cross shares are equal at `R`" is
equality of `chartInv B Q` at every two productions of `R`; "reachable from `s`" is
`Condensation.downClosure G s`.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem agreementResidual_eq_rowKL_workShare {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q)
    (B : G.ProdFun) (hB : G.IsPositiveCharge B) (s : V) :
    (∀ R : V, (∀ p : G.Production R, 0 ≤ G.workShare B Q R p) ∧
      ∑ p : G.Production R, G.workShare B Q R p = 1) ∧
    (∀ R : V,
      G.agreementResidual B Q R =
        VisitKL.rowKL G (G.workShare B Q) (fun T _ => ((G.n T : ℝ))⁻¹) R ∧
      0 ≤ G.agreementResidual B Q R ∧
      (G.agreementResidual B Q R = 0 ↔
        ∀ p q : G.Production R, G.chartInv B Q R p = G.chartInv B Q R q)) ∧
    HasSum (fun k : ℕ => ((G.meanMatrix Q)ᵀ ^ k) *ᵥ (Pi.single s 1 : V → ℝ))
      (G.treeLawVisitation Q s) ∧
    G.agreementResidualFrom B Q s = ∑ R, G.treeLawVisitation Q s R * G.agreementResidual B Q R ∧
    (G.agreementResidualFrom B Q s = 0 ↔
      ∀ R ∈ Condensation.downClosure G s, ∀ p : G.Production R, G.chartInv B Q R p = 1) := by
  exact ⟨fun R => ⟨fun p => CrossAgreement.workShare_nonneg hQ hB R p,
      CrossAgreement.sum_workShare hQ hB R⟩, fun R =>
      ⟨CrossAgreement.agreementResidual_eq_rowKL hQ hB R,
      CrossAgreement.agreementResidual_nonneg hQ hB R,
      CrossAgreement.agreementResidual_eq_zero_iff hQ hB R⟩,
      hasSum_treeLawVisitation_of_isDrawnRows hQ s, agreementResidualFrom_eq G B Q s,
      CrossAgreement.agreementResidualFrom_eq_zero_iff hQ hB s⟩

/-- **E-II-30(e)** (II.30(e); the re-charge reading). With `Q` the equal-share
pricing at a re-charged `γ′` (any charge, written `γ·e^h` with `h = ln(γ′/γ)`), read in the charge
`γ` before the re-charge: `Γ̄^γ_Q` is the expected `γ`-charge under
the re-charged law, and `m_{γ′→γ}(p) = Γ̄^γ_Q(p)·Γ̄_{γ′}(R)/(Γ̄^γ_Q(R)·Γ̄_{γ′}(p))` (the change of
chart, I.21(b)) are the shares at which the old charge prices the re-charged law; `res_s = 0` iff
the re-charged law is the law before the re-charge on the reach of `s` — which a nonzero `h` can
leave in place (I.21(b): the charges pricing one law form a cone). With II.28 (the divergence from
the old law, `treeDivergence_eq_sum_treeLawVisitation_rowKL`) these are the two readings of a
re-charge.

Reading: `γ` a positive charge; the re-charged law is the output of any priced grammar `P` at equal
shares (its charge is `γ′`; no relation to `γ` is read), with
`Γ̄_{γ′} = P.solvedCharge`, `Γ̄_{γ′}(·) = P.prodSolvedCharge`; "the law before the re-charge" is
the equal-share pricing at `γ`, `G.chart γ G.equalShares`; "on the reach of `s`" is at every rule of
`Condensation.downClosure G s`;
"a nonzero `h` can leave the law in place" is the existence of `h ≠ 0` whose re-charged equal-share
pricing is the one at `γ` (on a skeleton with a production, which the start `s`
provides). Standing clause (ii): at a cut law `Γ̄_{γ′}`, `Γ̄_{γ′}(·)` are re-chart readings by
construction (`integral_pathStat_piece_eq_solvedCharge`(b)); the clause is stated at priced
grammars.

Widened: the re-charge `h` and the charge identity `hPA` of `P` are not read (the
statement holds at every priced grammar `P` with equal shares). -/
theorem cross_changed_charge_reading {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hprod : G.Productive) (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (P : G.PricedGrammar)
    (hPm : P.shares = G.equalShares) (s : V) :
    (∀ R : V, Integrable (fun τ : G.Derivation R => τ.pathStat γ) (P.derivationMeasure R) ∧
      P.statMean γ R = G.expectedCharge γ P.output R) ∧
    (∀ (R : V) (p : G.Production R), G.chartInv γ P.output R p =
      G.prodChargeAtExpected γ P.output R p * P.solvedCharge R /
        (G.expectedCharge γ P.output R * P.prodSolvedCharge R p)) ∧
    (G.agreementResidualFrom γ P.output s = 0 ↔
      ∀ R ∈ Condensation.downClosure G s, ∀ p : G.Production R,
        P.output R p = G.chart γ G.equalShares R p) ∧
    ∃ h' : G.ProdFun, h' ≠ 0 ∧
      G.chart (fun R p => γ R p * Real.exp (h' R p)) G.equalShares = G.chart γ G.equalShares := by
  exact CrossAgreement.cross_changed_charge_reading hprod γ hγ P hPm s

/-! ### H (continued). Charge inference; siblings; the divergence order by a radius; the interval
certificate; the census graded by charge; the exchange rate (II.31–II.36) -/

/-- **E-II-31(a)** (II.31(a) and II.D17; charge inference, the family). Let `Q`
be proper, strictly positive and subcritical on a skeleton. A positive charge `γ`
makes `Q` the equal-share pricing (`χ_γ(𝟙) = Q`) iff `γ = γ^cand_{Γ̄}` for some `Γ̄` in the
inference region `𝓔(Q)`, and then `Γ̄_γ = Γ̄ = Γ̄^γ_Q`; `Γ̄ ↦ γ^cand_{Γ̄}` is one-to-one on `𝓔(Q)`,
so `𝒢(Q)` is exactly the cone of charges at which `Q` is canonical, parametrised by the solved
charges one wants the grammar to have.

Reading: `Q` is any row assignment with `G.IsProperLaw Q`, `G.IsPositiveLaw Q`,
`G.IsSubcriticalLaw Q` (an external law or any pricing output, the drawn rows of a cut pricing
included — standing clause (i)); `χ_γ(𝟙) = G.chart γ G.equalShares`;
`γ^cand_{Γ̄} = G.candidateCharge Q E` (`Γ̄` is `E`), `𝓔(Q) = G.inferenceRegion Q`,
`𝒢(Q) = G.inferredCharges Q`; `Γ̄_γ = G.chargedLfp γ G.equalShares` (the fixed point at
`(γ, 𝟙)`, I.10) and `Γ̄^γ_Q = G.expectedCharge γ Q` (the expected `γ`-charge under
`Q`, I.D11); "the
cone of charges at which `Q` is canonical" is the set of positive charges `γ` with `χ_γ(𝟙) = Q`; the
linearity of `Γ̄ ↦ γ^cand_{Γ̄}` is stated on all of `ℝ^V` in `isOpen_convex_inferenceRegion`. The
parenthetical route (the harmonic mean of the solved charges through the productions is `Γ̄(R)`
because `Q` is proper; uniqueness of the fixed point) is not restated.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem chart_equalShares_eq_iff_candidateCharge {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (Q : G.ProdFun) (hQp : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q) :
    (∀ γ : G.ProdFun, G.IsPositiveCharge γ →
      (G.chart γ G.equalShares = Q ↔ ∃ E ∈ G.inferenceRegion Q, G.candidateCharge Q E = γ)) ∧
    (∀ E ∈ G.inferenceRegion Q,
      G.chargedLfp (G.candidateCharge Q E) G.equalShares = E ∧
      G.expectedCharge (G.candidateCharge Q E) Q = E) ∧
    Set.InjOn (G.candidateCharge Q) (G.inferenceRegion Q) ∧
    G.inferredCharges Q = {γ | G.IsPositiveCharge γ ∧ G.chart γ G.equalShares = Q} := by
  exact ⟨fun _ hγ => Skeleton.chart_equalShares_eq_iff hQp hQpos hQsub hγ, fun _ hE =>
      ⟨Skeleton.chargedLfp_candidateCharge hQp hQpos hE,
      Skeleton.expectedCharge_candidateCharge hQpos hQsub _⟩,
      (Skeleton.candidateCharge_injective hQpos hQsub).injOn,
      Skeleton.inferredCharges_eq hQp hQpos hQsub⟩

/-- **E-II-31(b)** (II.31(b) and II.D17; the shape of the inference region).
Let `Q` be strictly positive and subcritical on a skeleton. `𝓔(Q)` is an open
convex cone in `ℝ^V`, an intersection of open half-spaces, one per production
(`𝓔(Q) = {Γ̄ : γ^cand_{Γ̄}(p) > 0 for every p}`); `Γ̄ ↦ γ^cand_{Γ̄}` is linear and injective on all
of `ℝ^V`, with `Σ_p Q(p|R) γ^cand_{Γ̄}(p) = ((I − M_Q)Γ̄)(R)`; so `𝒢(Q)` is a convex cone of
dimension `|V|`, open inside the subspace `{γ^cand_{Γ̄} : Γ̄ ∈ ℝ^V}` and, once some rule has two
productions, without interior among all charges.

Reading: objects as `chart_equalShares_eq_iff_candidateCharge`; `M_Q = G.meanMatrix Q`; `ℝ^V` is `V
→ ℝ` and the charges are `G.ProdFun`, both with their product topologies; "cone" is closure under
multiplication by every `c > 0`; "of dimension `|V|`" is the dimension of the linear span of `𝒢(Q)`,
stated when `𝓔(Q)` is nonempty (the empty cone has no such dimension;
`inferenceRegion_nonempty_iff_realRadius_lt_one` decides nonemptiness); "open inside the subspace"
is the trace on the range of `Γ̄ ↦ γ^cand_{Γ̄}` of an open set of charges; "without interior among
all charges" is `interior 𝒢(Q) = ∅` in `G.ProdFun`. The side remark `ρ(M_Q) < 1` is the hypothesis
`G.IsSubcriticalLaw Q`.

Widened: productivity of `G` (`hprod`) is not read, nor that the rows of `Q` sum to one. -/
theorem isOpen_convex_inferenceRegion {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (Q : G.ProdFun) (hQpos : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q) :
    IsOpen (G.inferenceRegion Q) ∧ Convex ℝ (G.inferenceRegion Q) ∧
    (∀ c : ℝ, 0 < c → ∀ E ∈ G.inferenceRegion Q, c • E ∈ G.inferenceRegion Q) ∧
    G.inferenceRegion Q = {E | ∀ (R : V) (p : G.Production R), 0 < G.candidateCharge Q E R p} ∧
    (∀ (a b : ℝ) (E F : V → ℝ), G.candidateCharge Q (a • E + b • F) =
      a • G.candidateCharge Q E + b • G.candidateCharge Q F) ∧
    Function.Injective (G.candidateCharge Q) ∧
    (∀ (E : V → ℝ) (R : V),
      ∑ p : G.Production R, Q R p * G.candidateCharge Q E R p = ((1 - G.meanMatrix Q) *ᵥ E) R) ∧
    Convex ℝ (G.inferredCharges Q) ∧
    (∀ c : ℝ, 0 < c → ∀ γ ∈ G.inferredCharges Q, c • γ ∈ G.inferredCharges Q) ∧
    ((G.inferenceRegion Q).Nonempty →
      Module.finrank ℝ (Submodule.span ℝ (G.inferredCharges Q)) = Fintype.card V) ∧
    (∃ U : Set G.ProdFun, IsOpen U ∧ G.inferredCharges Q = U ∩ Set.range (G.candidateCharge Q)) ∧
    ((∃ R : V, 2 ≤ G.n R) → interior (G.inferredCharges Q) = ∅) := by
  exact ⟨Skeleton.isOpen_inferenceRegion Q, Skeleton.convex_inferenceRegion Q, fun _ hc _ hE =>
      Skeleton.smul_mem_inferenceRegion hc hE, Skeleton.inferenceRegion_eq
      hQpos hQsub, Skeleton.candidateCharge_add_smul Q,
      Skeleton.candidateCharge_injective hQpos hQsub,
      Skeleton.sum_mul_candidateCharge_eq_mulVec hQpos,
      Skeleton.convex_inferredCharges Q, fun _ hc _ hγ =>
      Skeleton.smul_mem_inferredCharges hc hγ, Skeleton.finrank_span_inferredCharges
      hQpos hQsub, ⟨_, ChargedSolveAnalytic.isOpen_setOf_pos,
      Skeleton.inferredCharges_eq_inter_range hQpos hQsub⟩,
      Skeleton.interior_inferredCharges_eq_empty hQpos hQsub⟩

/-- **E-II-31(c)** (II.31(c) and II.D17; when the inference region is empty).
Let `Q` be proper and strictly positive on a skeleton. `𝓔(Q) ≠ ∅` iff
every choice matrix has spectral radius below one. Then, with
`T(Γ̄)(R) := max_p n_R Q(p|R) Σ_S c_p(S) Γ̄(S)`, the equation `Γ̄ = 𝟙 + T(Γ̄)` has exactly one
positive solution `Γ̄*` — the value of the transient choice problem (the largest value
`Σ_k E_ch^k 𝟙` over the choices, attained by one), reached by finitely many policy
improvements — `Γ̄* ∈ 𝓔(Q)`, and `γ^cand_{Γ̄*}(p) ≥ 1/(n_R Q(p|R))` with equality at a maximising
production of every rule. In particular `𝓔(Q) ≠ ∅` on every acyclic skeleton (every choice
matrix is nilpotent).

Reading: objects as `chart_equalShares_eq_iff_candidateCharge`, without subcriticality of `Q`; a
choice `ch` is `σ : (R : V) → G.Production R` (one production at every
rule), `E_ch = G.selectionMatrix Q σ`, its spectral
radius `realRadius`; `T = G.selectionBellman Q`; `𝟙 = (1 : V → ℝ)`; "exactly one positive solution"
is `∃!` over vectors positive at every rule, and the properties of `Γ̄*` are stated for every
positive solution; the value of a choice is `Σ_k E_ch^k 𝟙` (`Matrix.neumannSolve`, paired with its
`HasSum`, non-junk); "reached by finitely many policy improvements" is: along every sequence of
choices each greedy for the value of the previous one (`E_{ch_{k+1}} v_{ch_k} = T(v_{ch_k})`), the
value is `Γ̄*` from some step on; "a maximising production" of `R` is one attaining `T(Γ̄*)(R)`, and
"equality at a maximising production of every rule" is: every rule has one, and equality holds at
every one; "acyclic skeleton" is `G.IsAcyclic`.

Widened: productivity of `G` (`hprod`) and subcriticality of `Q` (`hQsub`) are
not read.
-/
theorem inferenceRegion_nonempty_iff_realRadius_lt_one {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (Q : G.ProdFun) (hQp : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) :
    ((G.inferenceRegion Q).Nonempty ↔
      ∀ σ : (R : V) → G.Production R, realRadius (G.selectionMatrix Q σ)
          < 1) ∧
    ((∀ σ : (R : V) → G.Production R, realRadius (G.selectionMatrix Q σ)
        < 1) →
      (∃! E : V → ℝ, (∀ R, 0 < E R) ∧ ∀ R, E R = 1 + G.selectionBellman Q E R) ∧
      ∀ E : V → ℝ, (∀ R, 0 < E R) → (∀ R, E R = 1 + G.selectionBellman Q E R) →
        (∀ σ : (R : V) → G.Production R,
          HasSum (fun k : ℕ => (G.selectionMatrix Q σ ^ k) *ᵥ (1 : V → ℝ))
            ((G.selectionMatrix Q σ).neumannSolve 1) ∧
          (G.selectionMatrix Q σ).neumannSolve 1 ≤ E) ∧
        (∃ σ : (R : V) → G.Production R,
          (G.selectionMatrix Q σ).neumannSolve 1 = E) ∧
        (∀ σs : ℕ → (R : V) → G.Production R,
          (∀ k : ℕ, G.selectionMatrix Q (σs (k + 1)) *ᵥ
              (G.selectionMatrix Q (σs k)).neumannSolve 1 =
            G.selectionBellman Q ((G.selectionMatrix Q (σs k)).neumannSolve 1)) →
          ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (G.selectionMatrix Q (σs k)).neumannSolve 1 = E) ∧
        E ∈ G.inferenceRegion Q ∧
        (∀ (R : V) (p : G.Production R), 1 / ((G.n R : ℝ) * Q R p) ≤ G.candidateCharge Q E R p) ∧
        (∀ R : V, ∃ p : G.Production R,
          (G.n R : ℝ) * Q R p * ∑ S, (G.mult R p S : ℝ) * E S = G.selectionBellman Q E R) ∧
        ∀ (R : V) (p : G.Production R),
          (G.n R : ℝ) * Q R p * ∑ S, (G.mult R p S : ℝ) * E S = G.selectionBellman Q E R →
          G.candidateCharge Q E R p = 1 / ((G.n R : ℝ) * Q R p)) ∧
    (G.IsAcyclic →
      (∀ σ : (R : V) → G.Production R, IsNilpotent (G.selectionMatrix Q σ))
          ∧
      (G.inferenceRegion Q).Nonempty) := by
  exact ⟨Skeleton.inferenceRegion_nonempty_iff hQp hQpos, fun hρ =>
      ⟨Skeleton.existsUnique_bellman_pos hQp.1 hρ, fun E hpos hE => ⟨fun σ =>
      ⟨Skeleton.hasSum_selectionMatrix_pow_mulVec_one (hρ σ),
      Skeleton.neumannSolve_selectionMatrix_le_of_bellman hQp.1 (hρ σ) hE⟩,
      Skeleton.exists_neumannSolve_selectionMatrix_eq_of_bellman hρ hE, fun σs hg =>
      Skeleton.policyIteration_eventually_eq hQp.1 hρ hE σs hg,
      Skeleton.mem_inferenceRegion_of_bellman hQpos hpos hE,
      Skeleton.one_div_le_candidateCharge_of_bellman hQpos hE, fun R =>
      Skeleton.exists_eq_selectionBellman Q E, fun R p hp =>
      Skeleton.candidateCharge_eq_of_bellman_of_eq hQpos hE hp⟩⟩, fun hacyc => ⟨fun σ =>
      Skeleton.isNilpotent_selectionMatrix hacyc σ,
      Skeleton.inferenceRegion_nonempty_of_isAcyclic hQp hQpos hacyc⟩⟩

/-- **E-II-31(c), subcriticality from the choice matrices** (II.31(c)). A proper strictly positive
law on a skeleton, all of whose choice matrices have spectral radius below one, is subcritical: on
this side the law need not be assumed subcritical.

Reading: objects as `inferenceRegion_nonempty_iff_realRadius_lt_one`. The converse fails: the
law of `witness_stayGrammar_inferenceRegion_nonempty_iff` at `q ≥ 1/2` is subcritical and no
charge makes it the equal-share pricing, so its inference region is empty and some choice matrix
has radius at least one. -/
theorem isSubcriticalLaw_of_realRadius_selectionMatrix_lt_one {V : Type*} [Fintype V]
    [DecidableEq V] (G : Skeleton V) (Q : G.ProdFun) (hQp : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q)
    (hρ : ∀ σ : (R : V) → G.Production R, realRadius (G.selectionMatrix Q σ) < 1) :
    G.IsSubcriticalLaw Q := by
  exact Skeleton.isSubcriticalLaw_of_realRadius_selectionMatrix_lt_one hQp hQpos hρ

/-- **E-II-31(d)** (II.31(d) and II.D17; the certificate of emptiness). Let `Q`
be proper, strictly positive and subcritical on a skeleton. When `𝓔(Q) = ∅` some
choice `ch` has `ρ(E_ch) ≥ 1`, and any choice with `ρ(E_ch) ≥ 1` is a finite certificate that no
positive charge prices `Q` at equal shares; the departure from balance then lives in the shares:
the cross shares at any positive charge (II.30) are never all equal.

Reading: objects as `inferenceRegion_nonempty_iff_realRadius_lt_one`; "no positive charge prices `Q`
at equal shares" is `χ_γ(𝟙) ≠ Q` at every positive charge `γ`; "the cross shares at a charge `γ′`
(`B`) are all equal" is `m_{·→γ′} = G.chartInv B Q = 𝟙` (II.D15). "No charge accounting explains the
law as balanced" is another wording of the same fact, not a further claim.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem chart_equalShares_ne_of_selectionMatrix_one_le_realRadius {V : Type*} [Fintype V]
    [DecidableEq V] (G : Skeleton V)
    (Q : G.ProdFun) (hQp : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q) :
    (G.inferenceRegion Q = ∅ →
      ∃ σ : (R : V) → G.Production R, 1 ≤ realRadius (G.selectionMatrix Q
          σ)) ∧
    ∀ σ : (R : V) → G.Production R, 1 ≤ realRadius (G.selectionMatrix Q σ) →
      (∀ γ : G.ProdFun, G.IsPositiveCharge γ → G.chart γ G.equalShares ≠ Q) ∧
      ∀ B : G.ProdFun, G.IsPositiveCharge B → G.chartInv B Q ≠ G.equalShares := by
  exact ⟨Skeleton.exists_one_le_realRadius_of_inferenceRegion_eq_empty hQp hQpos, fun _
      h1 => ⟨fun _ hγ => Skeleton.chart_equalShares_ne_of_one_le_realRadius hQp hQpos
      hQsub h1 hγ, fun _ hB => Skeleton.chartInv_ne_equalShares_of_one_le_realRadius hQp
      hQpos hQsub h1 hB⟩⟩

/-- **The law of W-II.31** (witness data local to this file; II.31(e)): `Q = (q, 1 − q)` on `R → ⟨R⟩
| a`, read on the skeleton `stayGrammar` (`true` the stay `⟨R⟩`, `false` the exit `a`; terminals are
not part of a skeleton). -/
noncomputable def stayGrammarLaw (q : ℝ) : stayGrammar.ProdFun :=
  fun (_ : Unit) (p : Bool) => if p then q else 1 - q

/-- **E-II-31(e), witness** (II.31(e)). `R → ⟨R⟩ | a` with `Q = (q, 1 − q)`,
`0 < q < 1`: `Q` is proper, strictly positive and subcritical; the choice of the stay has
`E_{⟨R⟩} = (2q)`, so `𝓔(Q) ≠ ∅` iff `q < 1/2`; at `q < 1/2` the region is `Γ̄ > 0`, one ray, with
`γ^cand_{Γ̄}(⟨R⟩) = Γ̄(1/(2q) − 1) > 0` and `γ^cand_{Γ̄}(a) = Γ̄/(2(1 − q)) > 0`; at `q ≥ 1/2` the
law is proper and subcritical yet canonical at no charge.

Reading: the skeleton is `stayGrammar` (one rule, the stay `true` with one reference to itself,
the exit `false`); the law is `stayGrammarLaw q`; the choice of the stay is any choice
choosing `true`; "canonical at no charge" is `χ_γ(𝟙) ≠ Q` at every positive charge; the two
candidate-charge values are stated at every `Γ̄` (positivity at `Γ̄ > 0` and `q < 1/2` is then
arithmetic). -/
theorem witness_stayGrammar_inferenceRegion_nonempty_iff (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    stayGrammar.IsProperLaw (stayGrammarLaw q) ∧
    stayGrammar.IsPositiveLaw (stayGrammarLaw q) ∧
    stayGrammar.IsSubcriticalLaw (stayGrammarLaw q) ∧
    (∀ σ : (R : Unit) → stayGrammar.Production R,
      (∀ R, σ R = true) → stayGrammar.selectionMatrix (stayGrammarLaw q) σ () () = 2 * q) ∧
    ((stayGrammar.inferenceRegion (stayGrammarLaw q)).Nonempty ↔ q < 1 / 2) ∧
    (q < 1 / 2 →
      stayGrammar.inferenceRegion (stayGrammarLaw q) = {E | 0 < E ()} ∧
      ∀ E : Unit → ℝ,
        stayGrammar.candidateCharge (stayGrammarLaw q) E () true = E () * (1 / (2 * q) - 1) ∧
        stayGrammar.candidateCharge (stayGrammarLaw q) E () false = E () / (2 * (1 - q))) ∧
    (1 / 2 ≤ q → ∀ γ : stayGrammar.ProdFun, stayGrammar.IsPositiveCharge γ →
      stayGrammar.chart γ stayGrammar.equalShares ≠ stayGrammarLaw q) := by
  exact StayExitInference.stayExit_inference_witness q hq0 hq1

/-- **E-II-31(f)** (II.31(f), the choice equation has a positive solution). On a skeleton, let
`Q` be nonnegative at every production and let every choice matrix have spectral radius below
one. Then the equation `Γ̄ = 𝟙 + T(Γ̄)`, with
`T(Γ̄)(R) := max_p n_R Q(p|R) Σ_S c_p(S) Γ̄(S)`, has a solution positive at every rule.

Reading: a choice is `σ : (R : V) → G.Production R`, its matrix `G.selectionMatrix Q σ`, its
spectral radius `realRadius`; `T` is `G.selectionBellman Q`. `Q` is any assignment of reals to
the productions with `0 ≤ Q`: neither properness nor positivity is read. -/
theorem exists_pos_eq_one_add_selectionBellman {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {Q : G.ProdFun} (hQ : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hρ : ∀ σ : (R : V) → G.Production R, realRadius (G.selectionMatrix Q σ) < 1) :
    ∃ E : V → ℝ, (∀ R, 0 < E R) ∧ ∀ R, E R = 1 + G.selectionBellman Q E R := by
  exact Skeleton.exists_bellman_pos hQ hρ

/-- **E-II-31(g)** (II.31(g), a greedy choice does not lower the value). On a skeleton, let `Q`
be nonnegative at every production, and let `σ`, `σ'` be choices whose matrices have spectral
radius below one, with `σ'` greedy for the value `v_σ = Σ_k E_σ^k 𝟙` of `σ`
(`E_{σ'} v_σ = T(v_σ)`). Then `v_σ ≤ v_{σ'}`.

Reading: objects as `exists_pos_eq_one_add_selectionBellman`; the value of a choice is
`(G.selectionMatrix Q σ).neumannSolve 1`; `≤` is at every rule. -/
theorem neumannSolve_le_of_greedy_choice {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {Q : G.ProdFun} (hQ : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    {σ σ' : (R : V) → G.Production R}
    (hσ : realRadius (G.selectionMatrix Q σ) < 1)
    (hσ' : realRadius (G.selectionMatrix Q σ') < 1)
    (hgreedy : G.selectionMatrix Q σ' *ᵥ (G.selectionMatrix Q σ).neumannSolve 1 =
      G.selectionBellman Q ((G.selectionMatrix Q σ).neumannSolve 1)) :
    (G.selectionMatrix Q σ).neumannSolve 1 ≤ (G.selectionMatrix Q σ').neumannSolve 1 := by
  exact Skeleton.neumannSolve_le_neumannSolve_of_greedy hQ hσ hσ' hgreedy

/-- **E-II-31(h)** (II.31(h), a greedy choice exists). On a skeleton, at every assignment `Q`
of reals to the productions and every vector `E`, some choice `σ` is greedy for `E`:
`E_σ E = T(E)`.

Reading: objects as `exists_pos_eq_one_add_selectionBellman`; no hypothesis on `Q` or `E` is
read. -/
theorem exists_greedy_choice_selectionMatrix {V : Type*} [Fintype V] (G : Skeleton V)
    (Q : G.ProdFun) (E : V → ℝ) :
    ∃ σ : (R : V) → G.Production R, G.selectionMatrix Q σ *ᵥ E = G.selectionBellman Q E := by
  exact Skeleton.exists_mulVec_selectionMatrix_eq_selectionBellman G Q E

/-- **E-II-32** (II.32 and II.D18; siblings are independent under every priced grammar). At every
priced grammar and every cut law of a cut pricing (a law on a lifted, annotated or constrained
skeleton is a priced grammar of that skeleton, read on it), every start `s`, every node selection
that reads nothing of the subtrees hanging below the node it selects, every production `p`, every
two references `i ≠ j` of `p` and all `f, g`: given that the selected node applies `p`, the
sub-derivations at `i` and `j` are independent, each distributed as the law from the rule
referenced there; hence `MI(p; i, j; f, g) = 0`. So a law on `Der(s)` with positive sibling mutual
information at some `(p, i, j)` is the law of no priced grammar on this skeleton, at any charge and
any share vector. Nothing is claimed about the plug-in value of the mutual information on a finite
corpus.

Reading: the laws are the laws of any proper rows `Q` (every pricing output, at any charge and any
share vector, and the drawn rows of every cut pricing, among them), read by their masses: `μ` gives
every derivation `τ` from `s` the mass `Q(τ)`, `τ.prob Q`; at the rows of a priced grammar, which
are subcritical, this is II.D2's measure `G.derivationMeasure Q hQp s`; a selection "as in II.D18"
is `G.NodeSelection s` (it may read the node's own production; the pre-order selection
`G.preorderSelection s p` is one); a reference is `i : Σ S, Fin (c_p(S))`, its rule `i.1`; "given
that the selected node applies `p`" is `ProbabilityTheory.cond` on `G.selectedApplies sel p`, the
independence and the laws stated when that event has positive probability (a null event conditions
nothing; the mutual information is then `0` by convention and is stated unconditionally); the
sub-derivation at a reference `k` is `G.selectedChild sel k` with its rule, and "distributed as the
law from the rule referenced there" is the image under `Sigma.mk k.1` of the measure `ν` with the
masses of `Q` from the rule `k.1`; this holds exactly when `ν` is a probability measure, as it is
under every priced grammar, and at every proper rows the law is `ν` normalised to total mass one,
which is `ν` given that the derivation finishes; both are stated at every reference `k`, `i` and `j`
among them; `MI = G.siblingMutualInfo`; "a law on `Der(s)`" is any measure on `G.Derivation s`, and
"the law of no priced grammar" is: at every proper rows `Q'` some derivation has a mass under it
other than `Q'(τ)`.

Widened: productivity of `G` (`hprod`), the
drawn-rows
hypothesis `hQ`, and in the last clause `IsProbabilityMeasure μ` and the drawn-rows premise on `Q'`
are not read; every clause holds at every proper rows, critical and supercritical ones included. -/
theorem indepFun_selectedChild_cond_of_isProperLaw {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (Q : G.ProdFun)
    (hQp : G.IsProperLaw Q) (s : V) (sel : G.NodeSelection s) (R : V) (p : G.Production R)
    (i j : Σ S : V, Fin (G.mult R p S)) (hij : i ≠ j) :
    (∀ μ : Measure (G.Derivation s), (∀ τ, μ {τ} = ENNReal.ofReal (τ.prob Q)) →
      (μ (G.selectedApplies sel p) ≠ 0 →
        ProbabilityTheory.IndepFun (G.selectedChild sel i) (G.selectedChild sel j)
          (ProbabilityTheory.cond μ (G.selectedApplies sel p)) ∧
        ∀ (k : Σ S : V, Fin (G.mult R p S)) (ν : Measure (G.Derivation k.1)),
          (∀ τ, ν {τ} = ENNReal.ofReal (τ.prob Q)) →
          (ProbabilityTheory.cond μ (G.selectedApplies sel p)).map (G.selectedChild sel k) =
              (ProbabilityTheory.cond ν Set.univ).map (Sigma.mk k.1) ∧
            ((ProbabilityTheory.cond μ (G.selectedApplies sel p)).map (G.selectedChild sel k) =
              ν.map (Sigma.mk k.1) ↔ IsProbabilityMeasure ν)) ∧
      ∀ f g : (Σ T : V, G.Derivation T) → ℝ, G.siblingMutualInfo μ sel p i j f g = 0) ∧
    ∀ μ : Measure (G.Derivation s),
      (∃ (sel' : G.NodeSelection s) (R' : V) (p' : G.Production R')
          (i' j' : Σ S : V, Fin (G.mult R' p' S)) (f g : (Σ T : V, G.Derivation T) → ℝ),
          i' ≠ j' ∧ 0 < G.siblingMutualInfo μ sel' p' i' j' f g) →
      ∀ Q' : G.ProdFun, G.IsProperLaw Q' → ¬ ∀ τ, μ {τ} = ENNReal.ofReal (τ.prob Q') := by
  exact ⟨fun _ hμ => ⟨fun hE =>
      ⟨Skeleton.indepFun_selectedChild_cond_of_singleton_eq_prob hQp hμ sel p hE hij, fun k _ hν =>
        ⟨Skeleton.map_selectedChild_cond_of_singleton_eq_prob hQp hμ sel p hE k hν,
          Skeleton.map_selectedChild_cond_eq_map_iff_of_singleton_eq_prob hQp hμ sel p hE k hν⟩⟩,
      Skeleton.siblingMutualInfo_eq_zero_of_singleton_eq_prob hQp hμ sel p hij⟩,
    Skeleton.not_singleton_eq_prob_of_siblingMutualInfo_pos⟩

/-- **E-II-32, the plug-in value on a finite corpus is biased upward** (II.32). On every grammar,
at every proper law `Q`, let `μ` give every derivation from `s` its probability under `Q`, let the
selected node apply `p` with positive probability, and let `i ≠ j` be two references of `p`. The
sibling mutual information of `μ` is zero. On a corpus of `n ≥ 2` derivations drawn independently
with `μ`, the expected sibling mutual information of the empirical law of the corpus is positive
exactly when `f` takes two values on the derivations of positive probability from the rule of `i`,
and `g` on those from the rule of `j`. On a corpus of at most one derivation it is zero.

Reading: the empirical law of a corpus `ω` is `InformationTheory.empiricalMeasure ω`, the corpora
have the product measure, and the expectation is a lower integral in `[0, ∞]`. -/
theorem expected_siblingMutualInfo_empiricalMeasure_pos_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {s : V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {μ : Measure (G.Derivation s)}
    (hμ : ∀ τ, μ {τ} = ENNReal.ofReal (τ.prob Q)) (sel : G.NodeSelection s) {R : V}
    (p : G.Production R) (hE : μ (G.selectedApplies sel p) ≠ 0)
    {i j : Σ S : V, Fin (G.mult R p S)} (hij : i ≠ j) (f g : (Σ T : V, G.Derivation T) → ℝ) :
    G.siblingMutualInfo μ sel p i j f g = 0 ∧
    (∀ n : ℕ, 2 ≤ n →
      (0 < ∫⁻ ω, G.siblingMutualInfo (InformationTheory.empiricalMeasure ω) sel p i j f g
          ∂Measure.pi (fun _ : Fin n => μ) ↔
        (∃ σ τ : G.Derivation i.1, 0 < σ.prob Q ∧ 0 < τ.prob Q ∧ f ⟨i.1, σ⟩ ≠ f ⟨i.1, τ⟩) ∧
          ∃ σ τ : G.Derivation j.1, 0 < σ.prob Q ∧ 0 < τ.prob Q ∧ g ⟨j.1, σ⟩ ≠ g ⟨j.1, τ⟩)) ∧
    ∀ n : ℕ, n ≤ 1 → ∀ ω : Fin n → G.Derivation s,
      G.siblingMutualInfo (InformationTheory.empiricalMeasure ω) sel p i j f g = 0 := by
  exact ⟨siblingMutualInfo_eq_zero_of_singleton_eq_prob hQ hμ sel p hij f g,
    fun _ hn => lintegral_siblingMutualInfo_empiricalMeasure_pos_iff hQ hμ sel p hE hij f g hn,
    fun _ hn ω => siblingMutualInfo_empiricalMeasure_eq_zero_of_le_one sel p i j f g hn ω⟩

/-- **E-II-32, the plug-in mutual information of two independent variables** (II.32; the general
fact). For two measurable variables `X`, `Y` with values in countably separated spaces (finite sets
among them), independent under a probability measure `ν`, and `n ≥ 2` independent draws, the
expected mutual information of the empirical law is positive exactly when neither variable is almost
surely constant.

Reading: the mutual information is `klDiv` of the joint law from the product of the laws. -/
theorem expected_plugIn_mutualInfo_pos_iff {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {ν : Measure Ω} [IsProbabilityMeasure ν]
    [MeasurableSpace.CountablySeparated α] [MeasurableSpace.CountablySeparated β] {X : Ω → α}
    {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y ν) {n : ℕ}
    (hn : 2 ≤ n) :
    0 < ∫⁻ ω, InformationTheory.klDiv
          ((InformationTheory.empiricalMeasure ω).map fun x => (X x, Y x))
          (((InformationTheory.empiricalMeasure ω).map X).prod
            ((InformationTheory.empiricalMeasure ω).map Y))
          ∂Measure.pi (fun _ : Fin n => ν) ↔
      (¬ ∃ a, X =ᵐ[ν] Function.const Ω a) ∧ ¬ ∃ b, Y =ᵐ[ν] Function.const Ω b := by
  exact InformationTheory.lintegral_klDiv_empiricalMeasure_pos_iff hX hY hXY hn

/-- **E-II-33(a)** (II.33(a)). At every two
strictly positive pricing outputs `P`, `Q` on one skeleton (the drawn rows of cut
pricings included): for `α ≥ 1`, `Z^{(α)}(R) ≥ 1` wherever finite. The mask case is
`twoLawRadius_floor`.

Reading: `P`, `Q` range over `IsDrawnRows` (strictly positive);
`Z^{(α)} = G.twoLawPoweredSum P Q α`; "wherever finite" is `Z^{(α)}(R) ≠ ⊤`, at every rule `R`. The
parenthetical route (Jensen: `Z^{(α)}(R) = 𝔼_Q[(P/Q)^α]` from `R`) is not restated.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem one_le_twoLawPoweredSum_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (P Q : G.ProdFun) (hP : IsDrawnRows G P)
    (hQ : IsDrawnRows G Q) :
    ∀ α : ℝ, 1 ≤ α → ∀ R : V,
      G.twoLawPoweredSum P Q α R ≠ ⊤ → 1 ≤ G.twoLawPoweredSum P Q α R := by
  exact Skeleton.twoLawRadius_floor
    (Skeleton.isProperLaw_of_isDrawnRows hP)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hP) hQ

/-- **E-II-33(b)** (II.33(b); the criterion). At every two strictly positive
pricing outputs `P`, `Q` on one skeleton and every start `s`, with the two-law mean
matrix `M^{(α)}(R, S) := Σ_p P(p|R)^α Q(p|R)^{1−α} c_p(S)`: if `ρ(M^{(α)}|_C) > 1` for a cyclic
component `C` reachable from `s` and some `α ≥ 1`, then `Z^{(α)}(s) = ∞`, so `α_c ≤ α`. The mask
case is `maskTwoLawRadius_criterion`.

Reading: `P`, `Q` range over `IsDrawnRows`; `M^{(α)} = G.meanMatrix` of the rows
`P(p|R)^α Q(p|R)^{1−α}` (real powers of positive reals); `ρ(·|_C) = componentRadius · C`;
"a cyclic component reachable from `s`" is `C ∈ Condensation.cycComponents G` meeting
`Condensation.downClosure G s` (as `poweredSum_eq_top_of_one_le_componentRadius_criterion`); `α_c =
G.twoLawDivergenceOrder P Q s` (`EReal`). The parenthetical route (at a finite least solution the
Jacobian of the system has spectral radius at most one on every component and dominates `M^{(α)}`
there because `Z^{(α)} ≥ 1`) is not restated.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem twoLawRadius_criterion {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P Q : G.ProdFun) (hP : IsDrawnRows G P)
    (hQ : IsDrawnRows G Q) (s : V) :
    ∀ C ∈ Condensation.cycComponents G, (∃ R ∈ C, R ∈ Condensation.downClosure G s) →
      ∀ α : ℝ, 1 ≤ α →
        1 < componentRadius (G.meanMatrix (fun R p => P R p ^ α * Q R p ^ (1 - α))) C →
        G.twoLawPoweredSum P Q α s = ⊤ ∧ G.twoLawDivergenceOrder P Q s ≤ (α : EReal) := by
  exact Skeleton.twoLawRadius_criterion hP hQ s

/-- **E-II-33(c)** (II.33(c)). At every two strictly positive pricing outputs
`P`, `Q` on one skeleton and every start `s`: `M^{(1)} = M_P`; for every cyclic component
`C` reachable from `s`, `α ↦ ln ρ(M^{(α)}|_C)` is convex, below zero at `α = 1`, so
`α_C := sup{α ≥ 1 : ρ(M^{(α)}|_C) ≤ 1} ∈ (1, ∞]` is well defined, and `α_c ≤ min_C α_C` over the
reachable cyclic components. The mask case is `maskTwoLawRadius_componentOrder`.

Reading: objects as `twoLawRadius_criterion`; "convex" is on all real orders; `α_C` is the `EReal`
supremum of the orders `α ≥ 1` with `ρ(M^{(α)}|_C) ≤ 1` (so `∞` is `⊤`), "`∈ (1, ∞]`" is `1 < α_C`;
`α_c ≤ min_C α_C` is `α_c ≤ α_C` for every reachable cyclic `C` (as
`poweredSum_eq_top_of_one_le_componentRadius_criterion` reads a maximum over components). The
parenthetical route (the entries are log-convex in `α`) is not restated.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem twoLawRadius_componentOrder {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P Q : G.ProdFun) (hP : IsDrawnRows G P)
    (hQ : IsDrawnRows G Q) (s : V) :
    G.meanMatrix (fun R p => P R p ^ (1 : ℝ) * Q R p ^ (1 - 1 : ℝ)) = G.meanMatrix P ∧
    ∀ C ∈ Condensation.cycComponents G, (∃ R ∈ C, R ∈ Condensation.downClosure G s) →
      ConvexOn ℝ Set.univ (fun α : ℝ =>
        Real.log (componentRadius (G.meanMatrix (fun R p => P R p ^ α * Q R p ^ (1 - α))) C)) ∧
      Real.log (componentRadius (G.meanMatrix P) C) < 0 ∧
      (1 : EReal) < sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧
        componentRadius (G.meanMatrix (fun R p => P R p ^ a * Q R p ^ (1 - a))) C ≤ 1}) ∧
      G.twoLawDivergenceOrder P Q s ≤ sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧
        componentRadius (G.meanMatrix (fun R p => P R p ^ a * Q R p ^ (1 - a))) C ≤ 1}) := by
  exact Skeleton.twoLawRadius_componentOrder hP hQ s

/-- **E-II-33(d), the path class** (II.33(d); sharpness by shape). At every two
strictly positive pricing outputs `P`, `Q` on one skeleton and every start `s` whose
reach is in the path class (II.26(a)): the system is linear in each cyclic component and
`α_c = min_C α_C` over the reachable cyclic components.
Off the path class, strictness at every branching component with `α_C < ∞` is
`twoLawDivergenceOrder_lt_componentOrder`. The mask case is `maskTwoLawRadius_pathClass`.

Reading: objects as `twoLawRadius_componentOrder`; the path class is `Condensation.IsPathClassFrom G
s`; `min_C α_C` is the `EReal` infimum over the reachable cyclic components (`⊤` when none is
reachable, where `Der(s)` is finite and `α_c = ∞`); "the system is linear in each cyclic component"
is the route, not a further claim. The sentence "off it the Jacobian exceeds `M^{(α)}` wherever
`Z^{(α)} > 1`" is the route of `twoLawDivergenceOrder_lt_componentOrder`, not stated here (no
Jacobian object is read by any claimed clause).

Widened: productivity of `G` (`hprod`) is not read. -/
theorem twoLawRadius_pathClass {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P Q : G.ProdFun) (hP : IsDrawnRows G P)
    (hQ : IsDrawnRows G Q) (s : V) :
    Condensation.IsPathClassFrom G s →
      G.twoLawDivergenceOrder P Q s =
        ⨅ (C ∈ Condensation.cycComponents G) (_ : ∃ R ∈ C, R ∈ Condensation.downClosure G s),
          sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧
            componentRadius (G.meanMatrix (fun R p => P R p ^ a * Q R p ^ (1 - a))) C ≤ 1}) := by
  exact Skeleton.twoLawRadius_pathClass hP hQ s

/-- **E-II-33(a), the mask case** (II.33(a) with its mask reading). With `P` any
proper subcritical rows (the pricing output of an admissible mask read from a start, as in
`treeDivergence_eq_sum_treeLawVisitation_rowKL_of_maskLaw`, among them) and `Q` a pricing output or
drawn rows: for `α ≥ 1`, `Z^{(α)}(R) ≥ 1` wherever finite.

Reading: as `one_le_twoLawPoweredSum_of_isDrawnRows`, at every proper subcritical `P` (no mask
hypothesis is read).

Widened: productivity of `G` (`hprod`), the kept-set hypothesis `hA`, the gate
`hgate`,
positivity of the charge `hγ`, the mask-share hypothesis `hm` and the agreement `hPA` of `P`
with the mask's law are not read; with them the start `s`, the mask `A`, the charge `γ` and the
shares `m` go (the statement holds at every proper subcritical `P`). -/
theorem twoLawRadius_floor {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) :
    ∀ α : ℝ, 1 ≤ α → ∀ R : V,
      G.twoLawPoweredSum P Q α R ≠ ⊤ → 1 ≤ G.twoLawPoweredSum P Q α R := by
  exact Skeleton.twoLawRadius_floor hPp hPsub hQ

/-- **E-II-33(b), the mask case** (II.33(b), "at a mask pricing `P`, read the components through
productions `P` uses"). With `P` proper subcritical rows equal, on the rules
`s` reaches in `G_A`, to the mask law of a kept set `A` at a positive charge and mask shares (as in
`twoLawPoweredSum_least_fixedPoint_of_maskLaw`; `A` need not pass the gate) and
`Q` a pricing output or drawn rows, and the two-law mean matrix read with the mask's convention (a
production `P` does not use contributes `0`): if `ρ(M^{(α)}|_C) > 1` for a cyclic component `C` of
the masked skeleton `G_A` reachable from `s` in `G_A` and some `α ≥ 1`, then `Z^{(α)}(s) = ∞`, so
`α_c ≤ α`.

Reading: as `twoLawRadius_criterion` and `twoLawPoweredSum_least_fixedPoint_of_maskLaw`; the entries
of `M^{(α)}` are the production factor `twoLawFactor P Q α`, read as a real (`P(p|R)^α Q(p|R)^{1−α}`
where `P(p|R) > 0`, else `0`); "the components through productions `P` uses" are
`Condensation.cycComponents (G.maskSub A)`, reachable through
`Condensation.downClosure (G.maskSub A) s`.

Widened: productivity of `G` (`hprod`) and the gate
`hgate` are not read; `A` is a kept set (`G.KeptSet`). -/
theorem maskTwoLawRadius_criterion {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (A : G.KeptSet)
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (m : ∀ R, (G.maskSub A).Production R → ℝ)
    (hm : G.IsMaskShare A m) (P : G.ProdFun) (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P)
    (hPA : ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m R p)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) :
    ∀ C ∈ Condensation.cycComponents (G.maskSub A),
      (∃ R ∈ C, R ∈ Condensation.downClosure (G.maskSub A) s) →
      ∀ α : ℝ, 1 ≤ α →
        1 < componentRadius (G.meanMatrix (fun R p => (G.twoLawFactor P Q α R p).toReal)) C →
        G.twoLawPoweredSum P Q α s = ⊤ ∧ G.twoLawDivergenceOrder P Q s ≤ (α : EReal) := by
  exact Skeleton.maskTwoLawRadius_criterion s hγ hm hPp hPsub hPA hQ

/-- **E-II-33(c), the mask case** (II.33(c) with its mask reading). With `P` the
mask law read from `s` as in `maskTwoLawRadius_criterion` (`A` a kept set; no gate condition) and
`Q` a pricing output or drawn rows: `M^{(1)} = M_P`; for every cyclic component `C` of `G_A`
reachable from `s` in `G_A`, `α ↦ ln ρ(M^{(α)}|_C)` is convex on `ℝ`, below zero at `α = 1`,
`α_C := sup{α ≥ 1 : ρ(M^{(α)}|_C) ≤ 1} ∈ (1, ∞]`, and `α_c ≤ min_C α_C`.

Reading: as `twoLawRadius_componentOrder` and `maskTwoLawRadius_criterion`.

Widened: productivity of `G` (`hprod`) and the gate
`hgate` are not read; `A` is a kept set (`G.KeptSet`). -/
theorem maskTwoLawRadius_componentOrder {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (A : G.KeptSet)
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (m : ∀ R, (G.maskSub A).Production R → ℝ)
    (hm : G.IsMaskShare A m) (P : G.ProdFun) (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P)
    (hPA : ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m R p)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) :
    G.meanMatrix (fun R p => (G.twoLawFactor P Q 1 R p).toReal) = G.meanMatrix P ∧
    ∀ C ∈ Condensation.cycComponents (G.maskSub A),
      (∃ R ∈ C, R ∈ Condensation.downClosure (G.maskSub A) s) →
      ConvexOn ℝ Set.univ (fun α : ℝ =>
        Real.log (componentRadius
          (G.meanMatrix (fun R p => (G.twoLawFactor P Q α R p).toReal)) C)) ∧
      Real.log (componentRadius (G.meanMatrix P) C) < 0 ∧
      (1 : EReal) < sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧
        componentRadius (G.meanMatrix (fun R p => (G.twoLawFactor P Q a R p).toReal)) C ≤ 1}) ∧
      G.twoLawDivergenceOrder P Q s ≤ sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧
        componentRadius (G.meanMatrix (fun R p => (G.twoLawFactor P Q a R p).toReal)) C ≤
          1}) := by
  exact Skeleton.maskTwoLawRadius_componentOrder s hγ hm hPp hPsub hPA hQ

/-- **E-II-33(d), the path class, the mask case** (II.33(d) with its mask reading). With `P` the
mask law read from `s` as in `maskTwoLawRadius_criterion` (`A` a kept set; no gate condition) and
`Q` a pricing output or drawn rows, when the reach of `s`
through the productions `P` uses is in the path class: `α_c = min_C α_C` over the cyclic
components of `G_A` reachable from `s` in `G_A`. Strictness off the path class is
`maskTwoLawDivergenceOrder_lt_componentOrder`.

Reading: as `twoLawRadius_pathClass` and `maskTwoLawRadius_criterion`; the path class is read on
`G_A` (`Condensation.IsPathClassFrom (G.maskSub A) s`: the productions `P` uses).

Widened: productivity of `G` (`hprod`) and the gate
`hgate` are not read; `A` is a kept set (`G.KeptSet`). -/
theorem maskTwoLawRadius_pathClass {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (A : G.KeptSet)
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (m : ∀ R, (G.maskSub A).Production R → ℝ)
    (hm : G.IsMaskShare A m) (P : G.ProdFun) (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P)
    (hPA : ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m R p)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) :
    Condensation.IsPathClassFrom (G.maskSub A) s →
      G.twoLawDivergenceOrder P Q s =
        ⨅ (C ∈ Condensation.cycComponents (G.maskSub A))
          (_ : ∃ R ∈ C, R ∈ Condensation.downClosure (G.maskSub A) s),
          sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧
            componentRadius (G.meanMatrix (fun R p => (G.twoLawFactor P Q a R p).toReal)) C ≤
              1}) := by
  exact Skeleton.maskTwoLawRadius_pathClass s hγ hm hPp hPsub hPA hQ

/-- **E-II-33(d), the branching components** (II.33(d); sharpness by shape).
At every two strictly positive pricing outputs `P`, `Q` on one skeleton and every start
`s`: the criterion is strict at every cyclic component `C` reachable from `s` in which some
production references `C` at least twice, whenever `α_C < ∞`: `α_c < α_C`. The restriction `α_C < ∞`
is needed: when the two laws agree on every row reachable from `s`, `α_C = ∞ = α_c`
(`twoLawDivergenceOrder_eq_top_of_eqOn_downClosure`). The mask case is
`maskTwoLawDivergenceOrder_lt_componentOrder`.

Reading: objects as `twoLawRadius_componentOrder` (`α_C` the `EReal` supremum of the orders `α ≥ 1`
with `ρ(M^{(α)}|_C) ≤ 1`; `α_c = G.twoLawDivergenceOrder P Q s`); "some production of `C` references
`C` at least twice" is `Condensation.IsBranchingComponent G R` at a rule `R` of `C` (as
`lt_discoveryExponent_of_isBranchingComponent`); "`α_C < ∞`" is `α_C ≠ ⊤`. The sentence "off it the
Jacobian exceeds `M^{(α)}` wherever `Z^{(α)} > 1`" is the route, not a further claim.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem twoLawDivergenceOrder_lt_componentOrder {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (P Q : G.ProdFun) (hP : IsDrawnRows G P)
    (hQ : IsDrawnRows G Q) (s : V) :
    ∀ C ∈ Condensation.cycComponents G, (∃ R ∈ C, R ∈ Condensation.downClosure G s) →
      (∃ R ∈ C, Condensation.IsBranchingComponent G R) →
      sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧
        componentRadius (G.meanMatrix (fun R p => P R p ^ a * Q R p ^ (1 - a))) C ≤ 1}) ≠ ⊤ →
      G.twoLawDivergenceOrder P Q s < sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧
        componentRadius (G.meanMatrix (fun R p => P R p ^ a * Q R p ^ (1 - a))) C ≤ 1}) := by
  exact Skeleton.twoLawDivergenceOrder_lt_componentOrder hP hQ s

/-- **E-II-33(d), the need clause** (II.33(d), "the restriction is needed").
At every strictly positive pricing output `P`, every table `Q` on the same skeleton and every
start `s`: when the two agree on every row reachable from `s`, `α_c = ∞` and `α_C = ∞` at every
cyclic component `C` reachable from `s` — so the restriction `α_C < ∞` of
`twoLawDivergenceOrder_lt_componentOrder` cannot be dropped.

Reading: objects as `twoLawDivergenceOrder_lt_componentOrder` (`α_C` the `EReal` supremum of the
orders `α ≥ 1` with `ρ(M^{(α)}|_C) ≤ 1`; `α_c = G.twoLawDivergenceOrder P Q s`); "the rows reachable
from `s`" are the rules of `Condensation.downClosure G s` (reflexive), and agreement is equality of
every production's probability there; `Q` is any real table, since off the reach of `s` neither
order reads it (two priced laws are the case `Q` priced); `∞` is `⊤`. The need is shown without a
mask. -/
theorem twoLawDivergenceOrder_eq_top_of_eqOn_downClosure {V : Type*} [Fintype V] [DecidableEq V] (G
    : Skeleton V)
    (P Q : G.ProdFun) (hP : IsDrawnRows G P) (s : V)
    (hagree : ∀ R ∈ Condensation.downClosure G s, ∀ p : G.Production R, P R p = Q R p) :
    G.twoLawDivergenceOrder P Q s = ⊤ ∧
    ∀ C ∈ Condensation.cycComponents G, (∃ R ∈ C, R ∈ Condensation.downClosure G s) →
      sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧
        componentRadius (G.meanMatrix (fun R p => P R p ^ a * Q R p ^ (1 - a))) C ≤ 1}) = ⊤ := by
  exact twoLaw_orders_eq_top_of_eqOn_downClosure
    (Skeleton.isProperLaw_of_isDrawnRows hP)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hP) s hagree

/-- **E-II-33(d), the branching components, the mask case** (II.33(d) with its mask reading). With
`P` the mask law read from `s` as in `maskTwoLawRadius_criterion` (`A` a kept set; no gate
condition) and `Q` a pricing output or drawn rows: `α_c < α_C` at every cyclic component `C` of
`G_A` reachable from `s` in `G_A` in which some production (among those `P` uses) references `C` at
least twice, whenever `α_C < ∞`.

Reading: as `twoLawDivergenceOrder_lt_componentOrder` and `maskTwoLawRadius_componentOrder`; the
branching test is read on `G_A` (`Condensation.IsBranchingComponent (G.maskSub A) R`: the
productions `P` uses), and `α_C` with the mask's two-law mean matrix (`twoLawFactor P Q a`, as
`maskTwoLawRadius_componentOrder`).

Widened: productivity of `G` (`hprod`) and the gate
`hgate` are not read; `A` is a kept set (`G.KeptSet`). -/
theorem maskTwoLawDivergenceOrder_lt_componentOrder {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (s : V) (A : G.KeptSet)
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (m : ∀ R, (G.maskSub A).Production R → ℝ)
    (hm : G.IsMaskShare A m) (P : G.ProdFun) (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P)
    (hPA : ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m R p)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) :
    ∀ C ∈ Condensation.cycComponents (G.maskSub A),
      (∃ R ∈ C, R ∈ Condensation.downClosure (G.maskSub A) s) →
      (∃ R ∈ C, Condensation.IsBranchingComponent (G.maskSub A) R) →
      sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧
        componentRadius (G.meanMatrix (fun R p => (G.twoLawFactor P Q a R p).toReal)) C ≤
          1}) ≠ ⊤ →
      G.twoLawDivergenceOrder P Q s < sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧
        componentRadius (G.meanMatrix (fun R p => (G.twoLawFactor P Q a R p).toReal)) C ≤
          1}) := by
  exact Skeleton.maskTwoLawDivergenceOrder_lt_componentOrder s hγ hm hPp hPsub hPA hQ

/-- **The strata read by one tuple of the interval certificate** (an abbreviation local to this
file; II.34(b)): at a tuple's own order `β₀` the lower strata `L`, at every other order the upper
strata `U`. -/
noncomputable abbrev intervalStrata (L U : ℕ → ℝ → ℝ≥0∞) (β₀ : ℝ) : ℕ → ℝ → ℝ≥0∞ :=
  WideningGrid.intervalStrata L U β₀

/-- **The interval certificate** (an abbreviation of library objects, local to this file; II.34(b)):
at a grid `g` and a horizon `x`, from lower strata `L` and upper strata `U`, the largest value
`ln[(1 − ε^hi_+ − ε^hi_−)·L_n(β)·e^{β(a−δ)n}]/ln x` over the grid's tuples that qualify with `ε^hi_+
= e^{−u(a+δ)n}·U_n(β−u)/L_n(β)` and `ε^hi_− = e^{u′(a−δ)n}·U_n(β+u′)/L_n(β)`, and `0` when none
qualifies or none is positive (the floor of II.D11). Each tuple is read by `WideningGrid.Qualifies`
and `WideningGrid.value` at `intervalStrata L U β` (the grid's shifts `u`, `u′` are positive, so the
numerators at `β − u` and `β + u′` read `U` and the denominator at `β` reads `L`). -/
noncomputable def intervalCertExponent (g : WideningGrid) (L U : ℕ → ℝ → ℝ≥0∞) (x : ℝ) : ℝ :=
  sSup (insert 0 ((fun t : WideningGrid.Tuple =>
      WideningGrid.value (intervalStrata L U t.β) x t) ''
    {t | t ∈ g.gridTuples x ∧ WideningGrid.Qualifies (intervalStrata L U t.β) x t}))

/-- **E-II-34(a)** (II.34(a); monotone). At
every row assignment `P` (every priced grammar and every cut law among them) and start `s`, let
`P̲ ≤ P ≤ P̄` be row bounds (entrywise; no cap `P̄ ≤ 1` is needed) and `S̲_n(β)`, `S̄_n(β)` the
strata of II.24 computed from `P̲` and from `P̄`: for every `β ≥ 0` and `n`,
`S̲_n(β) ≤ S_n(β) ≤ S̄_n(β)`.

Reading: `P` is any row assignment; `S_n = G.strataSum P s n`, and the strata computed from
the bounds are `G.strataSum P̲ s n`, `G.strataSum P̄ s n` (the sums of `P̲(τ)^β`, `P̄(τ)^β` over the
derivations of size `n`, which II.24's recursion computes); "row bounds" are nonnegative
(`0 ≤ P̲`: II.24's recursion reads each row entry through its positive part, and the sum over
derivations reads the product of the entries, so the two computations agree exactly on nonnegative
rows; a negative lower bound is its positive part for the recursion). The parenthetical route
(every term of the recursion is nondecreasing in each row entry at nonnegative orders) is not
restated.

Widened: productivity of `G` (`hprod`), the
drawn-rows
hypothesis `hP` and the cap `hhi1` (`Phi ≤ 1`) are not read. -/
theorem strataSum_row_bracket {V : Type*} [Fintype V] (G : Skeleton V)
    (P : G.ProdFun)
    (Plo Phi : G.ProdFun) (hlo0 : ∀ R (p : G.Production R), 0 ≤ Plo R p)
    (hlo : ∀ R (p : G.Production R), Plo R p ≤ P R p) (hhi : ∀ R (p : G.Production R), P R p ≤ Phi R
        p)
    (s : V) :
    ∀ (n : ℕ) (β : ℝ), 0 ≤ β →
      G.strataSum Plo s n β ≤ G.strataSum P s n β ∧
      G.strataSum P s n β ≤ G.strataSum Phi s n β := by
  exact Skeleton.strataSum_row_bracket hlo0 hlo hhi s

/-- **E-II-34(b)** (II.34(b); the interval certificate). At every priced grammar
(and every cut law), start `s` and horizon `x > 1`, with row bounds `P̲ ≤ P ≤ P̄`: with
`ε^hi_+ := e^{−u(a+δ)n} S̄_n(β−u)/S̲_n(β)`, `ε^hi_− := e^{u′(a−δ)n} S̄_n(β+u′)/S̲_n(β)` and
qualification as in II.D11 with these, the interval certificate `cert̲(x)` — the largest
`ln[(1 − ε^hi_+ − ε^hi_−) S̲_n(β) e^{β(a−δ)n}]/ln x` over qualifying tuples, else `0` — satisfies
`0 ≤ cert̲(x) ≤ cert(x)` and `ν(x) ≥ x^{cert̲(x)}` whenever a tuple qualifies; the only arithmetic
requirement is that the bounds and strata are evaluated with outward rounding.

Reading: `cert̲ = intervalCertExponent` (local to this file, built from `WideningGrid.gridTuples`,
`Qualifies`, `value`); `cert(x) = WideningGrid.flooredCertExponent` at the exact strata
`G.strataSum P s` (II.D11's floored reading, as `strataSum_recursion_of_isDrawnRows`); `ν =
G.countingFunction P s`; the grid is every `WideningGrid`. "The only arithmetic requirement is
outward rounding" is stated by reading the certificate at any lower strata `L ≤ S̲` and upper strata
`U ≥ S̄` (at every size and every order `β ≥ 0`): an outward-rounded evaluation of the strata
computed from the bounds (row bounds rounded outward are again row bounds); the exact interval
certificate is the instance `L = S̲`, `U = S̄`. "A tuple qualifies" is interval qualification (the
certificate's own). Row bounds are nonnegative, as in `strataSum_row_bracket`.

Widened: productivity of `G` (`hprod`) and the cap `hhi1` (`Phi ≤ 1`) are not
read. -/
theorem intervalCertExponent_bounds {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.ProdFun) (hP : IsDrawnRows G P)
    (Plo Phi : G.ProdFun) (hlo0 : ∀ R (p : G.Production R), 0 ≤ Plo R p)
    (hlo : ∀ R (p : G.Production R), Plo R p ≤ P R p) (hhi : ∀ R (p : G.Production R), P R p ≤ Phi R
        p)
    (s : V) (g : WideningGrid) (x : ℝ) (hx : 1 < x)
    (L U : ℕ → ℝ → ℝ≥0∞) (hL : ∀ (n : ℕ) (β : ℝ), 0 ≤ β → L n β ≤ G.strataSum Plo s n β)
    (hU : ∀ (n : ℕ) (β : ℝ), 0 ≤ β → G.strataSum Phi s n β ≤ U n β) :
    0 ≤ intervalCertExponent g L U x ∧
    intervalCertExponent g L U x ≤ g.flooredCertExponent (G.strataSum P s) x ∧
    ((∃ t ∈ g.gridTuples x, WideningGrid.Qualifies (intervalStrata L U t.β) x t) →
      x ^ intervalCertExponent g L U x ≤ (G.countingFunction P s x : ℝ)) := by
  exact Skeleton.intervalCertExponent_bounds hP hlo0 hlo hhi s g hx L U hL
    hU

/-- **E-II-34(c)** (II.34(c); row bounds from a bracket). At every priced
grammar: a subsolution and a supersolution `Γ̄^lo ≤ Γ̄ ≤ Γ̄^hi` (I.11) give row bounds
`P̲(p|R) := m_p Γ̄^lo(R)/(n_R γ_{Γ̄^hi}(p)) ≤ P(p|R) ≤
P̄(p|R) := min(1, m_p Γ̄^hi(R)/(n_R γ_{Γ̄^lo}(p))) ≤ 1`, with `γ_{Γ̄^lo}`, `γ_{Γ̄^hi}` the values
through the productions at `Γ̄^lo`, `Γ̄^hi`. The cut-law arm (the bracket of the cut solve, the
cut triple) is `bracket_row_bounds_drawnRows`.

Reading: `Γ̄^lo`, `Γ̄^hi` are `G.IsSubsolution`, `G.IsSupersolution` of `Φ_{γ,m}` at the priced
grammar's charge and shares; `γ_{Γ̄^lo} = G.prodChargeFun γ Γ̄^lo`,
`γ_{Γ̄^hi} = G.prodChargeFun γ Γ̄^hi`; `Γ̄ = P.solvedCharge`, `P(p|R) = P.output R p`. How such
brackets are found, by the one-epoch check (III.7) or from below (III.8), is not part of the
statement.

Widened: productivity of `G` (`hprod`) is not
read.
-/
theorem bracket_row_bounds {V : Type*} [Fintype V] (G : Skeleton V)
    (P : G.PricedGrammar) (Γlo Γhi : V → ℝ)
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi) :
    Γlo ≤ P.solvedCharge ∧ P.solvedCharge ≤ Γhi ∧
    ∀ (R : V) (p : G.Production R),
      P.shares R p * Γlo R / ((G.n R : ℝ) * G.prodChargeFun P.charge Γhi R p) ≤ P.output R p ∧
      P.output R p ≤
        min 1 (P.shares R p * Γhi R / ((G.n R : ℝ) * G.prodChargeFun P.charge Γlo R p)) ∧
      min 1 (P.shares R p * Γhi R / ((G.n R : ℝ) * G.prodChargeFun P.charge Γlo R p)) ≤ 1 := by
  exact Skeleton.PricedGrammar.bracket_row_bounds P Γlo Γhi hlo hhi

/-- **E-II-34(c), cut-law arm** (II.34(c) with standing clause (i)). At every
cut pricing: a subsolution and a supersolution `Γ̄^lo ≤ Γ̄^cut ≤ Γ̄^hi` of the cut operator (I.11 on
the cut skeleton) give row bounds `P̲(p|R) := m_p Γ̄^lo(R)/(n_R γ_{Γ̄^hi}(p)) ≤ P^cut(p|R) ≤
P̄(p|R) := min(1, m_p Γ̄^hi(R)/(n_R γ_{Γ̄^lo}(p))) ≤ 1` on the drawn rows, with `γ_{Γ̄^lo}`,
`γ_{Γ̄^hi}` the cut values through the productions at `Γ̄^lo`, `Γ̄^hi`.

Reading: the pricing form is read at the cut triple (standing clause (i)): sub- and
supersolutions of `Φ` on `Condensation.cutGraph G` at `(cp.charge, cp.shares)`, values through the
productions `(Condensation.cutGraph G).prodChargeFun cp.charge`; the rows are `cp.drawnRows`.

Widened: productivity of `G` (`hprod`) is not
read.
-/
theorem bracket_row_bounds_drawnRows {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (cp : G.CutPricing) (Γlo Γhi : V → ℝ)
    (hlo : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo)
    (hhi : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi) :
    Γlo ≤ cp.solvedCharge ∧ cp.solvedCharge ≤ Γhi ∧
    ∀ (R : V) (p : G.Production R),
      cp.shares R p * Γlo R /
          ((G.n R : ℝ) * (Condensation.cutGraph G).prodChargeFun cp.charge Γhi R p) ≤
        cp.drawnRows R p ∧
      cp.drawnRows R p ≤ min 1 (cp.shares R p * Γhi R /
          ((G.n R : ℝ) * (Condensation.cutGraph G).prodChargeFun cp.charge Γlo R p)) ∧
      min 1 (cp.shares R p * Γhi R /
          ((G.n R : ℝ) * (Condensation.cutGraph G).prodChargeFun cp.charge Γlo R p)) ≤ 1 := by
  exact Skeleton.PricedGrammar.bracket_row_bounds cp Γlo Γhi hlo hhi

/-- **E-II-34(d)** (II.34(d); the interval certificate converges). At every
priced grammar, start `s` and every horizon `x`: as the bracket closes (`Γ̄^hi − Γ̄^lo → 0`), the
interval certificate built from the row bounds of (c) tends to `cert(x)`. The cut-law arm is
`tendsto_intervalCertExponent_bracket_drawnRows`.

Reading: the bracket is a sequence `(Γ̄^lo_k, Γ̄^hi_k)` of subsolutions and supersolutions at the
priced grammar's charge and shares with `Γ̄^hi_k − Γ̄^lo_k → 0`; at step `k` the rows are (c)'s
`P̲_k`, `P̄_k` and the interval certificate is `intervalCertExponent` at their exact strata
`G.strataSum P̲_k s`, `G.strataSum P̄_k s`; `cert(x) = WideningGrid.flooredCertExponent` at
`G.strataSum P.output s`; every grid. The reason (the grid at `x` is finite; a tuple that qualifies
exactly qualifies strictly and so in interval form once the bounds are close; one that does not
qualify exactly never qualifies in interval form) is the route of the proof, not a further claim.

Widened: productivity of `G` (`hprod`) and `hx :
1 < x`
are not read. -/
theorem tendsto_intervalCertExponent_bracket {V : Type*} [Fintype V] (G : Skeleton V)
    (P : G.PricedGrammar) (s : V) (g : WideningGrid)
    (x : ℝ) (Γlo Γhi : ℕ → V → ℝ)
    (hlo : ∀ k, G.IsSubsolution P.charge P.shares (Γlo k))
    (hhi : ∀ k, G.IsSupersolution P.charge P.shares (Γhi k))
    (hclose : Tendsto (fun k => Γhi k - Γlo k) atTop (𝓝 0)) :
    Tendsto (fun k => intervalCertExponent g
        (G.strataSum (fun R p =>
          P.shares R p * Γlo k R / ((G.n R : ℝ) * G.prodChargeFun P.charge (Γhi k) R p)) s)
        (G.strataSum (fun R p =>
          min 1 (P.shares R p * Γhi k R / ((G.n R : ℝ)
              * G.prodChargeFun P.charge (Γlo k) R p))) s)
        x)
      atTop (𝓝 (g.flooredCertExponent (G.strataSum P.output s) x)) := by
  exact Skeleton.PricedGrammar.tendsto_intervalCertExponent_bracket P s g x Γlo
    Γhi hlo hhi hclose

/-- **E-II-34(d), cut-law arm** (II.34(d) with standing clause (i)). At every
cut pricing, start `s` and every horizon `x`: as a bracket of the cut solve closes, the interval
certificate built from the row bounds of `bracket_row_bounds_drawnRows` tends to `cert(x)` of the
drawn rows.

Reading: as `tendsto_intervalCertExponent_bracket` and `bracket_row_bounds_drawnRows` (the bracket
on the cut skeleton, the strata and the certificate read on `G`).

Widened: productivity of `G` (`hprod`) and `hx :
1 < x`
are not read. -/
theorem tendsto_intervalCertExponent_bracket_drawnRows {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (cp : G.CutPricing) (s : V) (g : WideningGrid)
    (x : ℝ) (Γlo Γhi : ℕ → V → ℝ)
    (hlo : ∀ k, (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares (Γlo k))
    (hhi : ∀ k, (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares (Γhi k))
    (hclose : Tendsto (fun k => Γhi k - Γlo k) atTop (𝓝 0)) :
    Tendsto (fun k => intervalCertExponent g
        (G.strataSum (fun R p => cp.shares R p * Γlo k R /
          ((G.n R : ℝ) * (Condensation.cutGraph G).prodChargeFun cp.charge (Γhi k) R p)) s)
        (G.strataSum (fun R p => min 1 (cp.shares R p * Γhi k R /
          ((G.n R : ℝ) * (Condensation.cutGraph G).prodChargeFun cp.charge (Γlo k) R p))) s)
        x)
      atTop (𝓝 (g.flooredCertExponent (G.strataSum cp.drawnRows s) x)) := by
  exact Skeleton.CutPricing.tendsto_intervalCertExponent_bracket cp s g x Γlo
    Γhi hlo hhi hclose

/-- **E-II-35(a)** (II.35(a) and II.D19; the charged powered system). At every
priced grammar (and every cut law) and positive charge `γ′`, at every order `β` and rate `z`:
`Z^{γ′}_{β,z}(R) = Σ_τ P(τ)^β e^{−z Γ_{γ′}(τ)}` solves
`Z(R) = Σ_p P(p|R)^β e^{−z γ′(p)} Π_S Z(S)^{c_p(S)}` in `[0, ∞]` and is its least solution; the
iteration from zero increases to it; it is nonincreasing in `z`; at `z = 0` it is the powered sum
`Y_β` (II.11), whatever `γ′`.

Reading: `γ′` is `B`; `Z^{γ′}_{β,z} = G.chargedPoweredSum Q B β z` (built as the sum over
derivations, so the clause's identity is stated as: that sum is the least fixed point of the
operator `G.chargedPoweredStep Q B β z` and the supremum of its iterates `G.chargedPoweredIter`);
`Γ_{γ′} = pathStat B`; `Y_β = G.poweredSum Q β`; stated at every rule (the start `s` is any rule)
and every real `β`, `z`; `Q` ranges over `IsDrawnRows`.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem chargedPoweredSum_least_fixedPoint_chargedPoweredStep {V : Type*} [Fintype V] [DecidableEq
    V] (G : Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q)
    (B : G.ProdFun) (hB : G.IsPositiveCharge B) :
    (∀ β z : ℝ,
      G.chargedPoweredStep Q B β z (G.chargedPoweredSum Q B β z) = G.chargedPoweredSum Q B β z ∧
      (∀ Y : V → ℝ≥0∞, G.chargedPoweredStep Q B β z Y = Y → G.chargedPoweredSum Q B β z ≤ Y) ∧
      Monotone (G.chargedPoweredIter Q B β z) ∧
      ∀ R : V, ⨆ t : ℕ, G.chargedPoweredIter Q B β z t R = G.chargedPoweredSum Q B β z R) ∧
    (∀ (β : ℝ) (R : V), Antitone (fun z : ℝ => G.chargedPoweredSum Q B β z R)) ∧
    ∀ (β : ℝ) (R : V), G.chargedPoweredSum Q B β 0 R = G.poweredSum Q β R := by
  exact ⟨fun β z => ⟨chargedPoweredStep_chargedPoweredSum_of_isDrawnRows hQ B β z,
      fun Y hY =>
      chargedPoweredSum_le_of_chargedPoweredStep_eq_of_isDrawnRows hQ B β z hY,
      monotone_chargedPoweredIter Q B β z,
      iSup_chargedPoweredIter_of_isDrawnRows hQ B β z⟩,
      fun β R => antitone_chargedPoweredSum_of_isPositiveCharge hB Q β R, fun β R =>
      G.chargedPoweredSum_zero Q B β R⟩

/-- **E-II-35(b)** (II.35(b) and II.D19; the discovery exponent does not see the grading). At every
priced grammar (and every cut law) and start `s`, for every positive
charge `γ′`: `β* = inf{β ≥ 0 : 𝒫_{γ′}(β) < 0}`.

Reading: `β* = G.discoveryExponent Q s`, `𝒫_{γ′} = G.chargeGradedPressure Q B s` (`γ′` is `B`)
(`EReal`); the infimum is the real `sInf` of a set bounded below by `0`. "The discovery law (II.18)
— ceiling, limit, counting function — is the same under every grading" is read as what it says of
the objects: the discovery law is stated in `ae_tendsto_log_distinctCountUpto_discoveryExponent`,
`limsup_log_countingFunction_eq_discoveryExponent` through `β*`, `ν`, `U(N)`, none of which reads a
charge, and this clause shows the graded pressure returns the same exponent; no further claim.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem discoveryExponent_eq_sInf_chargeGradedPressure_neg {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (s : V) :
    ∀ B : G.ProdFun, G.IsPositiveCharge B →
      G.discoveryExponent Q s = sInf {β : ℝ | 0 ≤ β ∧ G.chargeGradedPressure Q B s β < 0} := by
  exact Skeleton.discoveryExponent_eq_sInf_chargeGradedPressure_neg hQ s

/-- **E-II-35(c)** (II.35(c) and II.D19; the gradings compare). At every priced
grammar (and every cut law), start `s` and positive charge `γ′`, with `γ′_min := min γ′` and
`γ′_max := max γ′` over the productions reachable from `s`: at every order `β`, `𝒫_{γ′}(β)` lies
between `𝒫(β)/γ′_max` and `𝒫(β)/γ′_min` (`𝒫` the node-graded pressure, II.D8) and has its sign; when
`γ′` is constant, `𝒫_{γ′} = 𝒫/γ′`.

Reading: `𝒫 = G.pressure Q s`, `𝒫_{γ′} = G.chargeGradedPressure Q B s` (`γ′` is `B`), both in
`EReal`, and division by a positive real is multiplication by its inverse read in `EReal` (so `⊥`
stays `⊥`); "the productions reachable from `s`" are the productions of the rules of
`Condensation.downClosure G s`, and `γ′_min`, `γ′_max` are the real infimum and supremum over them
(a
finite nonempty family: the start has a production); "lies between" is: between the smaller and the
larger of the two quotients (their order flips with the sign of `𝒫(β)`); "has its sign" is
`0 < 𝒫_{γ′} ↔ 0 < 𝒫` and `𝒫_{γ′} < 0 ↔ 𝒫 < 0`; "`γ′` constant" is `γ′ ≡ b` for a real `b > 0`.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem chargeGradedPressure_mem_between_pressure {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (s : V)
    (B : G.ProdFun) (hB : G.IsPositiveCharge B) :
    (∀ cB CB : ℝ,
      cB = (⨅ q : {q : (Σ R : V, G.Production R) // q.1 ∈ Condensation.downClosure G s},
        B q.1.1 q.1.2) →
      CB = (⨆ q : {q : (Σ R : V, G.Production R) // q.1 ∈ Condensation.downClosure G s},
        B q.1.1 q.1.2) →
      ∀ β : ℝ,
        min (((CB⁻¹ : ℝ) : EReal) * G.pressure Q s β) (((cB⁻¹ : ℝ) : EReal) * G.pressure Q s β) ≤
          G.chargeGradedPressure Q B s β ∧
        G.chargeGradedPressure Q B s β ≤
          max (((CB⁻¹ : ℝ) : EReal) * G.pressure Q s β) (((cB⁻¹ : ℝ) : EReal) * G.pressure Q s β)) ∧
    (∀ β : ℝ,
      (0 < G.chargeGradedPressure Q B s β ↔ 0 < G.pressure Q s β) ∧
      (G.chargeGradedPressure Q B s β < 0 ↔ G.pressure Q s β < 0)) ∧
    ∀ b : ℝ, 0 < b → ∀ β : ℝ,
      G.chargeGradedPressure Q (fun _ _ => b) s β = ((b⁻¹ : ℝ) : EReal) * G.pressure Q s β := by
  exact ⟨chargeGradedPressure_mem_between hQ s hB, chargeGradedPressure_pos_iff_and_neg_iff
      hQ s hB, chargeGradedPressure_const hQ s⟩

/-- **E-II-35(d)** (II.35(d) and II.D19; the rate). At every priced grammar
(and every cut law, through the re-chart), start `s` and positive charge `γ′`:
`h_{γ′} = H(s)/𝔼_P[Γ_{γ′}]` is the expected surprisal per unit of `γ′`-charge; at the node grading
(the unit charge `γ_u ≡ 1`) it is the entropy per node, and
`h_{γ′} = h_{γ_u} · 𝔼_P|τ| / 𝔼_P[Γ_{γ′}]`.

Reading: `h_{γ′} = G.entropyRatePerCharge Q B s` (`γ′` is `B`), built as `H(s)/𝔼_P[Γ_{γ′}]` with
`H(s) = derivationEntropy` and `𝔼_P[Γ_{γ′}]` the cross expected charge `expectedCharge B Q s`
(at the cut law of a cut pricing the re-chart's `Γ̄′(s)` at `γ′`, standing clause (ii)); the claim
is that
these are the expectations under the law: `H(s) = 𝔼_P[s_P]` (the mean surprisal, `τ.codeLength Q`),
`𝔼_P[Γ_{γ′}] = 𝔼_P[pathStat B]`, positive, so the ratio has no zero denominator; at `γ′ ≡ 1`
(`G.unitCharge`) `𝔼_P[Γ_{γ_u}] = 𝔼_P|τ|` (`nodeCount`). "Each term in pricing form (II.D6,
II.30(a))" points to `entropyLedger_eq_derivationEntropy` (b) (`H(s) = Σ_R v_s(R) H_R`, the row
entropy in pricing form) and `cross_reading_output` (one linear solve), not restated.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem entropyRatePerCharge_eq_derivationEntropy_div {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) (s : V) (B : G.ProdFun) (hB : G.IsPositiveCharge B) :
    Integrable (fun τ : G.Derivation s => τ.codeLength Q) (G.derivationMeasure Q hQp s) ∧
    G.derivationEntropy Q s = ∫ τ, τ.codeLength Q ∂G.derivationMeasure Q hQp s ∧
    Integrable (fun τ : G.Derivation s => τ.pathStat B) (G.derivationMeasure Q hQp s) ∧
    G.expectedCharge B Q s = ∫ τ, τ.pathStat B ∂G.derivationMeasure Q hQp s ∧
    0 < G.expectedCharge B Q s ∧
    G.entropyRatePerCharge Q B s =
      (∫ τ, τ.codeLength Q ∂G.derivationMeasure Q hQp s) /
        ∫ τ, τ.pathStat B ∂G.derivationMeasure Q hQp s ∧
    Integrable (fun τ : G.Derivation s => (DerivationLaw.nodeCount τ : ℝ))
      (G.derivationMeasure Q hQp s) ∧
    G.expectedCharge G.unitCharge Q s =
      ∫ τ, (DerivationLaw.nodeCount τ : ℝ) ∂G.derivationMeasure Q hQp s ∧
    G.entropyRatePerCharge Q G.unitCharge s =
      G.derivationEntropy Q s /
        ∫ τ, (DerivationLaw.nodeCount τ : ℝ) ∂G.derivationMeasure Q hQp s ∧
    G.entropyRatePerCharge Q B s =
      G.entropyRatePerCharge Q G.unitCharge s *
        (∫ τ, (DerivationLaw.nodeCount τ : ℝ) ∂G.derivationMeasure Q hQp s) /
          G.expectedCharge B Q s := by
  exact entropyRatePerCharge_readings hQp
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) s hB

/-- **E-II-36(a)** (II.36(a) and II.D19; the exchange rate). At every priced grammar with law `P`
(and every cut law, through the re-chart) and start `s`, for positive charges `γ`, `γ′` and any real
function `γ″` on the productions: `xr_{γ→γ′} = 𝔼_P[Γ_{γ′}]/𝔼_P[Γ_γ]` is one linear solve each
(II.30(a)), `xr_{γ→γ′} = h_γ/h_{γ′}` whenever `H(s) > 0` (some reachable rule has two productions),
`xr_{γ→γ′} xr_{γ′→γ} = 1`, `xr_{γ→γ″} = xr_{γ→γ′} xr_{γ′→γ″}`, and rescaling `γ′` by `c > 0` scales
`xr_{γ→γ′}` by `c`.

Reading: `xr_{γ→γ′} = G.exchangeRate Q A B s` (`γ`, `γ′`, `γ″` are `A`, `B`, `C`) (built as the
ratio of the cross expected charges `expectedCharge`); the claims: it is the ratio of the
expectations `𝔼_P[pathStat B]/𝔼_P[pathStat A]` under the law (integrable), and the ratio of the two
solves
`((I − M)^{-1} d^{γ′})(s)` and `((I − M)^{-1} d^{γ})(s)` with `M = G.meanMatrix Q`,
`d^{γ′} = G.chargePerNode B Q` and `I − M` invertible (non-junk); `h = G.entropyRatePerCharge`;
"(some reachable rule has two productions)" is stated as the equivalence `H(s) > 0 ↔` some rule of
`Condensation.downClosure G s` has at least two productions; `cγ′` is the pointwise product. -/
theorem exchangeRate_eq_div_one_sub_meanMatrix_inv {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (hprod : G.Productive) (Q : G.ProdFun) (hQ : IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) (s : V) :
    IsUnit (1 - G.meanMatrix Q) ∧
    (∀ A B : G.ProdFun, G.IsPositiveCharge A → G.IsPositiveCharge B →
      Integrable (fun τ : G.Derivation s => τ.pathStat A) (G.derivationMeasure Q hQp s) ∧
      Integrable (fun τ : G.Derivation s => τ.pathStat B) (G.derivationMeasure Q hQp s) ∧
      G.exchangeRate Q A B s =
        (∫ τ, τ.pathStat B ∂G.derivationMeasure Q hQp s) /
          ∫ τ, τ.pathStat A ∂G.derivationMeasure Q hQp s ∧
      G.exchangeRate Q A B s =
        ((1 - G.meanMatrix Q)⁻¹ *ᵥ G.chargePerNode B Q) s /
          ((1 - G.meanMatrix Q)⁻¹ *ᵥ G.chargePerNode A Q) s ∧
      (0 < G.derivationEntropy Q s →
        G.exchangeRate Q A B s = G.entropyRatePerCharge Q A s / G.entropyRatePerCharge Q B s) ∧
      G.exchangeRate Q A B s * G.exchangeRate Q B A s = 1 ∧
      (∀ C : G.ProdFun,
        G.exchangeRate Q A C s = G.exchangeRate Q A B s * G.exchangeRate Q B C s) ∧
      ∀ c : ℝ, 0 < c →
        G.exchangeRate Q A (fun R p => c * B R p) s = c * G.exchangeRate Q A B s) ∧
    (0 < G.derivationEntropy Q s ↔ ∃ R ∈ Condensation.downClosure G s, 2 ≤ G.n R) := by
  exact ⟨G.isUnit_one_sub_meanMatrix (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ),
      fun
      A B hA hB => ⟨Skeleton.integrable_pathStat_of_isSubcriticalLaw hQp
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) A s,
      Skeleton.integrable_pathStat_of_isSubcriticalLaw hQp
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) B s,
      Skeleton.exchangeRate_eq_integral_div_integral hQp
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) A B s,
      Skeleton.exchangeRate_eq_inv_one_sub_mulVec_div
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) A B s,
      Skeleton.exchangeRate_eq_entropyRatePerCharge_div hQp
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) hA hB s,
      Skeleton.exchangeRate_mul_exchangeRate_swap hQp
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) hA hB s, fun _ =>
      Skeleton.exchangeRate_eq_mul_exchangeRate hQp
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) hA hB s, fun _ hc =>
      Skeleton.exchangeRate_const_mul_right Q A B s hc⟩,
      Skeleton.derivationEntropy_pos_iff hprod hQp
      (Skeleton.isPositiveLaw_of_isDrawnRows hQ)
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) s⟩

/-- **E-II-36(b)** (II.36(b) and II.D19; code length as cross-entropy). At every
priced grammar with law `P` (and every cut law) and start `s`, for a strictly positive law `Q′`
on the skeleton: the code-length charge `1 + γ^code_{Q′}` is a positive charge, and the cross
expected charge of `P` at it is `𝔼_P|τ| + H(s) + KL_s(P ‖ Q′)` (II.28(a)): the nats `P` wastes in
`Q′`'s code are `KL_s(P ‖ Q′) = 𝔼_P[Γ_{1+γ^code_{Q′}}] − 𝔼_P[Γ_{γ_u}] − H(s)`.

Reading: `Q′` is proper and strictly positive (a law); `1 + γ^code_{Q′} = G.codeLengthCharge Q′`;
the cross expected charge `𝔼_P[Γ_{γ′}]` is `G.expectedCharge B Q s` (II.D15); `𝔼_P|τ|` is the mean
of `nodeCount` under the law (integrable) and `𝔼_P[Γ_{γ_u}] = G.expectedCharge G.unitCharge Q s`;
`KL_s = VisitKL.treeDivergence G s Q Q′`; `H(s) = derivationEntropy`. "One linear solve beyond the
entropy ledger" describes the computation (the solve of `cross_reading_output` at the code-length
charge) and is not a further claim.

Widened: productivity of `G` (`hprod`) is not read. -/
theorem expectedCharge_codeLengthCharge_eq_add_treeDivergence {V : Type*} [Fintype V] [DecidableEq
    V] (G : Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) (s : V) (Q' : G.ProdFun) (hQ'p : G.IsProperLaw Q')
    (hQ'pos : G.IsPositiveLaw Q') :
    G.IsPositiveCharge (G.codeLengthCharge Q') ∧
    Integrable (fun τ : G.Derivation s => (DerivationLaw.nodeCount τ : ℝ))
      (G.derivationMeasure Q hQp s) ∧
    G.expectedCharge (G.codeLengthCharge Q') Q s =
      (∫ τ, (DerivationLaw.nodeCount τ : ℝ) ∂G.derivationMeasure Q hQp s) +
        G.derivationEntropy Q s + VisitKL.treeDivergence G s Q Q' ∧
    VisitKL.treeDivergence G s Q Q' =
      G.expectedCharge (G.codeLengthCharge Q') Q s - G.expectedCharge G.unitCharge Q s -
        G.derivationEntropy Q s := by
  exact ⟨Skeleton.isPositiveCharge_codeLengthCharge G fun R p => ⟨hQ'p.1 R p,
      PoweredComponent.apply_le_one hQ'p p⟩, (Skeleton.derivation_mean_readings hQp
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) s).2.2.1,
      Skeleton.expectedCharge_codeLengthCharge_eq hQp
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) s hQ'pos,
      Skeleton.treeDivergence_eq_expectedCharge_codeLengthCharge_sub hQp
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) s hQ'pos⟩

/-- **E-II-36(c)** (II.36(c) and II.31; charge inference as minimum description length). On an
admissible skeleton, at every start `s`, for a strictly positive subcritical law
`Q̂` (a corpus's law) and a positive charge `γ`: the description length of `Q̂` in the code of the
equal-share pricing at `γ` exceeds its entropy by `KL_s(Q̂ ‖ χ_γ(𝟙))`; the excess is zero exactly on
the inference cone `𝒢(Q̂)` (II.31), so the charges that make a corpus cheapest to describe are the
inferred ones when the cone is nonempty.

Reading: `Q̂` is proper, strictly positive and subcritical; the description length of `Q̂` in the
code of `Q′` is the mean code length `𝔼_{Q̂}[−ln Q′(τ)]` (`τ.codeLength Q′` under the law of `Q̂`,
integrable); `χ_γ(𝟙) = G.chart γ G.equalShares`; `𝒢(Q̂) = G.inferredCharges Q̂`. "Zero exactly on
the cone" compares the divergence from `s` with a cone read at every rule, so it is stated for a
start from which every rule is reachable (`∀ R, R ∈ Condensation.downClosure G s`: the admissibility
clause "only rules reachable from the start", assumed here because the statement needs it — off the
reach the divergence from `s` reads nothing); "the charges that make a corpus cheapest to describe"
are the positive charges minimising the description length among positive charges. -/
theorem inferredCharges_eq_codeLength_minimizers {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (hprod : G.Productive) (s : V) (Qh : G.ProdFun) (hQhp : G.IsProperLaw Qh)
    (hQhpos : G.IsPositiveLaw Qh) (hQhsub : G.IsSubcriticalLaw Qh) :
    (∀ γ : G.ProdFun, G.IsPositiveCharge γ →
      Integrable (fun τ : G.Derivation s => τ.codeLength (G.chart γ G.equalShares))
        (G.derivationMeasure Qh hQhp s) ∧
      ∫ τ, τ.codeLength (G.chart γ G.equalShares) ∂G.derivationMeasure Qh hQhp s =
        G.derivationEntropy Qh s + VisitKL.treeDivergence G s Qh (G.chart γ G.equalShares)) ∧
    ((∀ R : V, R ∈ Condensation.downClosure G s) →
      (∀ γ : G.ProdFun, G.IsPositiveCharge γ →
        (VisitKL.treeDivergence G s Qh (G.chart γ G.equalShares) = 0 ↔
          γ ∈ G.inferredCharges Qh)) ∧
      ((G.inferredCharges Qh).Nonempty →
        {γ : G.ProdFun | G.IsPositiveCharge γ ∧ ∀ γ' : G.ProdFun, G.IsPositiveCharge γ' →
          ∫ τ, τ.codeLength (G.chart γ G.equalShares) ∂G.derivationMeasure Qh hQhp s ≤
            ∫ τ, τ.codeLength (G.chart γ' G.equalShares) ∂G.derivationMeasure Qh hQhp s} =
          G.inferredCharges Qh)) := by
  exact ⟨fun _ hγ => Skeleton.integral_codeLength_eq_derivationEntropy_add_treeDivergence hQhp
      hQhsub (ChargedChartBijection.chart_mem hprod hγ
      Skeleton.isShareVector_equalShares).2.1 s, fun hreach => ⟨fun _ hγ =>
      Skeleton.treeDivergence_chart_equalShares_eq_zero_iff hprod s hQhp hQhpos hQhsub
      hreach hγ, fun hne => Skeleton.setOf_isMin_codeLength_eq_inferredCharges hprod s
      hQhp hQhpos hQhsub hreach hne⟩⟩

/-- **E-II-36(c), every proper subcritical law** (II.36(c), II.31 and II.D14, the mask case; I.D13
and I.23(b); charge inference as minimum description length, read on the support). At every
skeleton with every rule productive, at every start `s`, for a
proper subcritical law `Q̂` (strictly positive or not): on the preconditioned restriction `G_A` of
`G` to the kept set `A = supp(Q̂)`, `Q̂` read on `G_A` is proper, strictly positive and
subcritical with the entropy of `Q̂`; at every positive charge `γ` of `G_A` the description length
of `Q̂` in the code of `χ^{G_A}_γ(𝟙)` exceeds that entropy by `KL_s(Q̂ ‖ χ^{G_A}_γ(𝟙))`, the excess
is zero exactly on the inference cone `𝒢_{G_A}(Q̂)`, and the charges under which `Q̂` is cheapest
to describe are the inferred ones when that cone is nonempty. On the full skeleton, a law with a
zero on a row it visits has a positive excess in the code of `χ_γ(𝟙)` at every positive charge. At a
strictly positive `Q̂` with every rule reachable from `s`, `γ` lies in the cone `𝒢(Q̂)` of `G`
exactly when its restriction lies in `𝒢_{G_A}(Q̂)`. The strictly positive instance is
`inferredCharges_eq_codeLength_minimizers`.

Reading: the kept set is the law's own support `hQhp.support` (the productions with `0 < Q̂(p|R)`, a
kept set because `Q̂` is proper: every rule keeps one); the restriction is the mask `G.maskSub
hQhp.support` and its preconditioning at `s` (I.23(b): the rules the start no longer reaches are
dropped) is the library `(G.maskSub hQhp.support).precondition s`, written `H`, with start `s' =
reachStart s`; `Q̂` read on `H` is `Qs = restrictProdFun s (G.supportRestrict Qh Qh _)`
(`Q̂(p.1|R.1)`), as in `geometricMixtureRows_support_lawShares`. A charge of `G_A` is a charge of
`H` (`H.ProdFun`), the equal-share pricing is `H.chart γ H.equalShares`, the cone is
`H.inferredCharges Qs` (II.31 on `G_A`; `H` is preconditioned by construction, so no reachability
hypothesis is carried). "Its entropy" is the entropy of `Q̂` from `s` on `G`, identified with the
entropy of `Qs` from `s'` on `H`. The derivation measure of `Qs` takes the properness proof as a
bound `hQs` (clause one shows it). The description length is the mean code length (integrable), as
in `inferredCharges_eq_codeLength_minimizers`. "A row it visits" is a rule of positive visitation
`0 < G.treeLawVisitation Qh s R` (II.D14); "the excess" on the full skeleton is the divergence in
the identity of the second-to-last conjunct, which holds at every proper subcritical `Q̂`. That
every rule is reachable from the start (`∀ R, R ∈ Condensation.downClosure G s`) is assumed only in
the last clause, which compares the cones on `G` and on `G_A`. -/
theorem inferredCharges_eq_codeLength_minimizers_supportMask {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V)
    (hprod : G.Productive) (s : V) (Qh : G.ProdFun) (hQhp : G.IsProperLaw Qh)
    (hQhsub : G.IsSubcriticalLaw Qh) :
    let H := (G.maskSub hQhp.support).precondition s
    let s' := (G.maskSub hQhp.support).reachStart s
    let Qs : H.ProdFun :=
      (G.maskSub hQhp.support).restrictProdFun s
        (G.supportRestrict Qh Qh hQhp.isKeptSet_supportMask)
    (H.Productive ∧ H.IsProperLaw Qs ∧ H.IsPositiveLaw Qs ∧ H.IsSubcriticalLaw Qs ∧
      H.derivationEntropy Qs s' = G.derivationEntropy Qh s) ∧
    (∀ hQs : H.IsProperLaw Qs,
      (∀ γ : H.ProdFun, H.IsPositiveCharge γ →
        Integrable (fun τ : H.Derivation s' => τ.codeLength (H.chart γ H.equalShares))
          (H.derivationMeasure Qs hQs s') ∧
        ∫ τ, τ.codeLength (H.chart γ H.equalShares) ∂H.derivationMeasure Qs hQs s' =
          H.derivationEntropy Qs s' + VisitKL.treeDivergence H s' Qs (H.chart γ H.equalShares)) ∧
      (∀ γ : H.ProdFun, H.IsPositiveCharge γ →
        (VisitKL.treeDivergence H s' Qs (H.chart γ H.equalShares) = 0 ↔
          γ ∈ H.inferredCharges Qs)) ∧
      ((H.inferredCharges Qs).Nonempty →
        {γ : H.ProdFun | H.IsPositiveCharge γ ∧ ∀ γ' : H.ProdFun, H.IsPositiveCharge γ' →
          ∫ τ, τ.codeLength (H.chart γ H.equalShares) ∂H.derivationMeasure Qs hQs s' ≤
            ∫ τ, τ.codeLength (H.chart γ' H.equalShares) ∂H.derivationMeasure Qs hQs s'} =
          H.inferredCharges Qs)) ∧
    (∀ γ : G.ProdFun, G.IsPositiveCharge γ →
      Integrable (fun τ : G.Derivation s => τ.codeLength (G.chart γ G.equalShares))
        (G.derivationMeasure Qh hQhp s) ∧
      ∫ τ, τ.codeLength (G.chart γ G.equalShares) ∂G.derivationMeasure Qh hQhp s =
        G.derivationEntropy Qh s + VisitKL.treeDivergence G s Qh (G.chart γ G.equalShares) ∧
      ((∃ (R : V) (p : G.Production R), 0 < G.treeLawVisitation Qh s R ∧ Qh R p = 0) →
        0 < VisitKL.treeDivergence G s Qh (G.chart γ G.equalShares))) ∧
    (G.IsPositiveLaw Qh → (∀ R, R ∈ Condensation.downClosure G s) →
      ∀ γ : G.ProdFun, (γ ∈ G.inferredCharges Qh ↔
        (G.maskSub hQhp.support).restrictProdFun s
            (G.supportRestrict Qh γ hQhp.isKeptSet_supportMask) ∈
          H.inferredCharges Qs)) := by
  exact ⟨Skeleton.maskSub_support_precondition_readings s hQhp hQhsub,
      Skeleton.chargeInference_precondition_supportMask s hQhp hQhsub, fun _ hγ =>
      ⟨(Skeleton.integral_codeLength_eq_derivationEntropy_add_treeDivergence hQhp hQhsub
      (ChargedChartBijection.chart_mem hprod hγ Skeleton.isShareVector_equalShares).2.1
      s).1, (Skeleton.integral_codeLength_eq_derivationEntropy_add_treeDivergence hQhp hQhsub
      (ChargedChartBijection.chart_mem hprod hγ Skeleton.isShareVector_equalShares).2.1
      s).2, Skeleton.treeDivergence_chart_equalShares_pos_of_visited_zero G hprod s hQhp
      hQhsub hγ⟩, fun hpos hall γ => Skeleton.mem_inferredCharges_iff_restrict_mem hQhp
      hpos hQhsub hall γ⟩

/-- **E-II-36(b)′, every positive charge** (II.36(b)′ and II.D19; code length as cross-entropy).
At every priced grammar with law `P` (and every cut law) and start `s`, for a
strictly positive law `Q′` on the skeleton and every positive charge `γ`: the code-length charge of
`Q′` on `γ`, `γ + γ^code_{Q′}`, is a positive charge, and the cross expected charge of `P` at it is
`𝔼_P[Γ_γ] + H(s) + KL_s(P ‖ Q′)`: the nats `P` wastes in `Q′`'s code are
`KL_s(P ‖ Q′) = 𝔼_P[Γ_{γ+γ^code_{Q′}}] − 𝔼_P[Γ_γ] − H(s)`. The step charge is the instance
`expectedCharge_codeLengthCharge_eq_add_treeDivergence` (`γ ≡ 1`, where
`1 + γ^code_{Q′} = G.codeLengthCharge Q′`).

Reading: `Q′` is proper and strictly positive (a law); `γ^code_{Q′} = G.codeStat Q′` (`p ↦ −ln
Q′(p|R)`), so the code-length charge on `γ` is written inline as `fun R p => γ R p + G.codeStat Q′ R
p`; the cross expected charge `𝔼_P[Γ_{γ′}]` is `G.expectedCharge γ′ Q s` (II.D15); `𝔼_P[Γ_γ]` in the
first identity is the mean of the accumulated charge `τ.pathStat γ` under the law (integrable), in
the second the cross expected charge at `γ` (the two agree,
`exchangeRate_eq_div_one_sub_meanMatrix_inv`); `KL_s = VisitKL.treeDivergence G s Q Q′`; `H(s) =
derivationEntropy`. As in `expectedCharge_codeLengthCharge_eq_add_treeDivergence`, "one linear solve
beyond the entropy ledger" describes the computation and is not a further claim. Widened:
productivity is not assumed. -/
theorem expectedCharge_add_codeStat_eq_add_treeDivergence {V : Type*} [Fintype V] [DecidableEq V] (G
    : Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) (s : V) (Q' : G.ProdFun) (hQ'p : G.IsProperLaw Q')
    (hQ'pos : G.IsPositiveLaw Q') (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) :
    G.IsPositiveCharge (fun R p => γ R p + G.codeStat Q' R p) ∧
    Integrable (fun τ : G.Derivation s => τ.pathStat γ) (G.derivationMeasure Q hQp s) ∧
    G.expectedCharge (fun R p => γ R p + G.codeStat Q' R p) Q s =
      (∫ τ, τ.pathStat γ ∂G.derivationMeasure Q hQp s) +
        G.derivationEntropy Q s + VisitKL.treeDivergence G s Q Q' ∧
    VisitKL.treeDivergence G s Q Q' =
      G.expectedCharge (fun R p => γ R p + G.codeStat Q' R p) Q s -
        G.expectedCharge γ Q s - G.derivationEntropy Q s := by
  exact ⟨Skeleton.isPositiveCharge_add_codeStat hQ'p hγ,
      Skeleton.integrable_pathStat_of_isSubcriticalLaw hQp
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) γ s,
      Skeleton.expectedCharge_add_codeStat_eq hQp
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) s hQ'pos γ,
      Skeleton.treeDivergence_eq_expectedCharge_add_codeStat_sub hQp
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) s hQ'pos γ⟩

/-! ### I. Maximum entropy at a fixed expected charge (II.37, with II.D20)

Readings common to the statements of this section. The grammar is admissible at the start `s` and
the
charge `γ`: `G.IsAdmissibleGrammar s γ` (preconditioned at `s`, productive, `γ` positive on
every active production — every production, `G` being preconditioned). A charge on the cut skeleton
is a charge on the same productions, so it is one of the `γ` quantified here. `Der(s)` is
`G.Derivation s` and `Γ_γ(τ) = τ.pathStat γ`. A law on `Der(s)` is a real function `q` on the
derivations with `q ≥ 0` and `HasSum q 1` (a law on a countable set; no grammar structure is asked
of it); its expected charge is `c` when `HasSum (fun τ => q τ * τ.pathStat γ) c`, and its entropy is
`∑' τ, negMulLog (q τ)`, carried with its `Summable` conjunct so that no junk value is read. The
objects of II.D20 are the library's: `Z^γ_θ = G.chargeCensus γ θ`, `θ_γ = G.chargeCensusWall γ s`
(`EReal`; `(θ_γ, ∞)` is `{θ : ℝ | θ_γ < θ}`), `Γ_min = G.minDerivationCharge γ`, the cheapest mask
`G.cheapestMask γ`, the maximum-entropy rows `Q_θ = G.maxEntropyRows γ θ`, whose law on `Der(s)` is
`τ ↦ τ.prob (G.maxEntropyRows γ θ)`. `sup_τ Γ_γ(τ)` is read without a supremum object: `c < sup Γ`
is `∃ τ, c < Γ(τ)`. -/

/-- **E-II-37(a)** (II.37(a), with II.D20; existence and uniqueness). At every
admissible grammar, start `s` and positive charge `γ`, for every `c` with
`Γ_min(s) < c < sup_τ Γ_γ(τ)`: there is exactly one `θ > θ_γ` at which the maximum-entropy law has
expected charge `c`; at that `θ` the maximum-entropy law is a law on `Der(s)` with
expected charge `c` and entropy `θc + ln Z^γ_θ(s)`, and every law on `Der(s)` with
expected charge `c` has finite entropy at most `θc + ln Z^γ_θ(s)`, with equality
exactly when it is that law. So the law of greatest entropy among the laws with expected
charge `c` exists, is unique, and is the maximum-entropy law at that `θ`.

Reading: see the section head; `ln Z^γ_θ(s)` reads the census in `ℝ` (`toReal`; it is finite
above the abscissa of convergence `θ_γ`, a clause of the proof, not a hypothesis); "exactly one law
of greatest entropy" is stated as: the named law is in the class, attains the bound, and is the only
law of the class that does. -/
theorem maxEntropy_existsUnique {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (c : ℝ)
    (hlo : G.minDerivationCharge γ s < c) (hhi : ∃ τ : G.Derivation s, c < τ.pathStat γ) :
    (∃! θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) ∧
      HasSum (fun τ : G.Derivation s => τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ) c) ∧
    ∀ θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) →
      HasSum (fun τ : G.Derivation s => τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ) c →
      (∀ τ : G.Derivation s, 0 ≤ τ.prob (G.maxEntropyRows γ θ)) ∧
      HasSum (fun τ : G.Derivation s => τ.prob (G.maxEntropyRows γ θ)) 1 ∧
      HasSum (fun τ : G.Derivation s => Real.negMulLog (τ.prob (G.maxEntropyRows γ θ)))
        (θ * c + Real.log (G.chargeCensus γ θ s).toReal) ∧
      ∀ q : G.Derivation s → ℝ, (∀ τ, 0 ≤ q τ) → HasSum q 1 →
        HasSum (fun τ => q τ * τ.pathStat γ) c →
        Summable (fun τ => Real.negMulLog (q τ)) ∧
        ∑' τ, Real.negMulLog (q τ) ≤ θ * c + Real.log (G.chargeCensus γ θ s).toReal ∧
        (∑' τ, Real.negMulLog (q τ) = θ * c + Real.log (G.chargeCensus γ θ s).toReal ↔
          ∀ τ, q τ = τ.prob (G.maxEntropyRows γ θ)) := by
  exact Skeleton.maxEntropy_existsUnique hadm c hlo hhi

/-- **E-II-37(a), the expected charge in `θ`** (II.37(a), with II.D20). At
every admissible grammar, start `s` and positive charge `γ`, the expected charge
`c(θ) = Σ_τ Q_θ(τ)·Γ_γ(τ)` of the maximum-entropy law is finite at every `θ > θ_γ`, continuous on
`(θ_γ, ∞)`, strictly decreasing there unless `Γ_γ` is constant on `Der(s)`, tends to `Γ_min(s)`
as `θ → ∞`, and, when `Der(s)` is infinite, the abscissa of convergence `θ_γ` is a real number and
`c(θ) → ∞` as `θ ↓ θ_γ`.

Reading: see the section head; `c(θ)` is the `tsum`, with its `Summable` conjunct on
`(θ_γ, ∞)`; "`Γ_γ` constant on `Der(s)`" is negated as `∃ τ τ', Γ(τ) ≠ Γ(τ')`; "when `Der(s)` is
infinite" is `Infinite (G.Derivation s)`, and "`θ ↓ θ_γ`" is read at a real abscissa `t`
(`θ_γ = t`, stated: at an infinite `Der(s)` the census from `s` is infinite at every `θ ≤ 0`, so
`θ_γ` is not `⊥`), along `𝓝[>] t`. -/
theorem summable_maxEntropy_expectedCharge {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) :
    (∀ θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) →
      Summable (fun τ : G.Derivation s => τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ)) ∧
    ContinuousOn
      (fun θ : ℝ => ∑' τ : G.Derivation s, τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ)
      {θ : ℝ | G.chargeCensusWall γ s < (θ : EReal)} ∧
    ((∃ τ τ' : G.Derivation s, τ.pathStat γ ≠ τ'.pathStat γ) →
      StrictAntiOn
        (fun θ : ℝ => ∑' τ : G.Derivation s, τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ)
        {θ : ℝ | G.chargeCensusWall γ s < (θ : EReal)}) ∧
    Tendsto (fun θ : ℝ => ∑' τ : G.Derivation s, τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ)
      atTop (𝓝 (G.minDerivationCharge γ s)) ∧
    (Infinite (G.Derivation s) → ∃ t : ℝ, G.chargeCensusWall γ s = (t : EReal) ∧
      Tendsto
        (fun θ : ℝ => ∑' τ : G.Derivation s, τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ)
        (𝓝[>] t) atTop) := by
  exact ⟨summable_prob_maxEntropyRows_mul_pathStat hadm, continuousOn_maxEntropy_expectedCharge
      hadm, strictAntiOn_maxEntropy_expectedCharge hadm, tendsto_maxEntropy_expectedCharge_atTop
      hadm, exists_tendsto_maxEntropy_expectedCharge_nhdsGT hadm⟩

/-- **E-II-37(b)** (II.37(b), with II.D20, I.21, I.22; pricing coordinates).
At every admissible grammar, start `s` and positive charge `γ`, at every `θ > θ_γ`: the
maximum-entropy law is proper, strictly positive and subcritical, so it is the pricing output of
exactly one share vector at every positive charge (I.21), and, on the cut, of exactly one share
vector of the cut skeleton at every positive charge of the cut (I.22); at `γ` itself its expected
charges are `Γ̄(R) = −∂_θ ln Z^γ_θ(R)` and its shares are
`m_p = n_R·Q_θ(p|R)·(γ(p) + Σ_S c_p(S)·Γ̄(S))/Γ̄(R)`. The law is named by a property, and its shares
are read off the chart.

Reading: the law is named by its rows `G.maxEntropyRows γ θ`; "a positive charge" on `G` is
`G.IsPositiveCharge` (every production is active, `G` being preconditioned), on the cut
`(Condensation.cutGraph G).IsPositiveCharge`, whose production type is that of `G` (as
`bijOn_chart_cutGraph_and_realRadius` reads it); "the pricing output of `m` at `γ'`" is `G.chart γ'
m`; the expected charges at `γ` are `G.expectedCharge γ Q_θ` (the expected charge from each rule,
`isSubcriticalLaw_iff_summable_chargePerNode_theory`), and `−∂_θ ln Z^γ_θ(R)` is a `HasDerivAt` of
the census read in `ℝ`; the shares at `γ` are `G.chartInv γ Q_θ`. -/
theorem existsUnique_shareVector_chart_eq_maxEntropyRows {V : Type*} [Fintype V] [DecidableEq V] (G
    : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) :
    ∀ θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) →
      G.IsProperLaw (G.maxEntropyRows γ θ) ∧ G.IsPositiveLaw (G.maxEntropyRows γ θ) ∧
      G.IsSubcriticalLaw (G.maxEntropyRows γ θ) ∧
      (∀ γ' : G.ProdFun, G.IsPositiveCharge γ' →
        ∃! m : G.ProdFun, G.IsShareVector m ∧ G.chart γ' m = G.maxEntropyRows γ θ) ∧
      (∀ γcut : (Condensation.cutGraph G).ProdFun,
        (Condensation.cutGraph G).IsPositiveCharge γcut →
        ∃! m : (Condensation.cutGraph G).ProdFun, (Condensation.cutGraph G).IsShareVector m ∧
          (Condensation.cutGraph G).chart γcut m = G.maxEntropyRows γ θ) ∧
      (∀ R : V, HasDerivAt (fun θ' : ℝ => Real.log (G.chargeCensus γ θ' R).toReal)
        (-G.expectedCharge γ (G.maxEntropyRows γ θ) R) θ) ∧
      ∀ (R : V) (p : G.Production R),
        G.chartInv γ (G.maxEntropyRows γ θ) R p =
          (G.n R : ℝ) * G.maxEntropyRows γ θ R p *
            (γ R p + ∑ S, (G.mult R p S : ℝ) * G.expectedCharge γ (G.maxEntropyRows γ θ) S) /
            G.expectedCharge γ (G.maxEntropyRows γ θ) R := by
  exact fun θ hθ => ⟨isProperLaw_maxEntropyRows hadm hθ, isPositiveLaw_maxEntropyRows hadm hθ,
      isSubcriticalLaw_maxEntropyRows hadm hθ, fun γ' hγ' => existsUnique_chart_eq_maxEntropyRows
      hadm hθ hγ', existsUnique_cutGraph_chart_eq_maxEntropyRows hadm hθ,
      hasDerivAt_log_chargeCensus hadm hθ, chartInv_maxEntropyRows γ θ⟩

/-- **E-II-37(c), infinite `Der(s)`** (II.37(c), with II.D20, II.D9, I.30; range and ends). At
every admissible grammar, start `s` and positive charge `γ` with infinitely
many derivations from `s`: the accumulated charge is unbounded on `Der(s)`, and every `c > Γ_min(s)`
is the expected charge of the maximum-entropy law at some `θ > θ_γ` (`c = Γ_min(s)` is
attained by the end law of `finite_nonempty_setOf_pathStat_eq_minDerivationCharge`); the law at the
abscissa of convergence `θ_γ`, where it exists, is critical — proper, its mean matrix of spectral
radius exactly one, of total mass one from every rule, with infinite expected charge — and refused
by the chart (as I.30): no pricing output at any positive charge and share vector, and no cut law of
a cut pricing, gives the derivations from `s` masses proportional to `e^{−θ_γ Γ_γ(τ)}`; and `θ_γ =
0` exactly when every cyclic component reachable from `s` is rigid (II.D9).

Reading: see the section head; "infinite" is `Infinite (G.Derivation s)`; "the law at the abscissa
of convergence exists" is: the abscissa `θ_γ` is a real `t` and `Z^γ_t(s) < ∞`, the law then named
by `G.maxEntropyRows γ t`; "critical" and "refused" are read as `sizeTiltRows_critical_at_sizeWall`
and `not_exists_pricingOutput_eq_sizeTilt_at_sizeWall` read them (the refusal on derivation masses,
so no junk rows are read); the spectral radius is read over `ℂ`; the expected charge is the `[0, ∞]`
sum. Reachable and rigid as in `zero_lt_censusGrowth_iff_not_isRigid` (`Condensation.downClosure`,
`Condensation.IsRigid`). The `θ_γ = 0` clause is read under the hypothesis "`Der(s)` infinite" (at a
finite `Der(s)` no cyclic component is reachable and `θ_γ = ⊥`,
`chargeCensusWall_eq_bot_of_finite_derivation`). -/
theorem exists_maxEntropy_expectedCharge_eq_of_infinite {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hinf : Infinite
        (G.Derivation s)) :
    (∀ c : ℝ, ∃ τ : G.Derivation s, c < τ.pathStat γ) ∧
    (∀ c : ℝ, G.minDerivationCharge γ s < c → ∃ θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) ∧
      HasSum (fun τ : G.Derivation s => τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ) c) ∧
    (∀ t : ℝ, G.chargeCensusWall γ s = (t : EReal) → G.chargeCensus γ t s ≠ ⊤ →
      (∃ _hP : G.IsProperLaw (G.maxEntropyRows γ t),
        spectralRadius ℂ ((G.meanMatrix (G.maxEntropyRows γ t)).map Complex.ofReal) = 1) ∧
      (∀ R : V, ∑' τ : G.Derivation R,
        ENNReal.ofReal (Skeleton.Derivation.prob (G.maxEntropyRows γ t) τ) = 1) ∧
      ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob (G.maxEntropyRows γ t)) *
        ENNReal.ofReal (τ.pathStat γ) = ⊤ ∧
      (∀ γ' m : G.ProdFun, G.IsPositiveCharge γ' → G.IsShareVector m →
        ∀ Γ : V → ℝ, G.IsNonnegFixedPoint γ' m Γ →
          ¬ ∃ a : ℝ, 0 < a ∧ ∀ τ : G.Derivation s,
            τ.prob (G.pricingOutput γ' m Γ) = a * Real.exp (-(t * τ.pathStat γ))) ∧
      ∀ cp : G.CutPricing, ¬ ∃ a : ℝ, 0 < a ∧ ∀ τ : G.Derivation s,
        τ.prob cp.drawnRows = a * Real.exp (-(t * τ.pathStat γ))) ∧
    (G.chargeCensusWall γ s = 0 ↔ ∀ C ∈ Condensation.cycComponents G,
      (∃ R ∈ C, R ∈ Condensation.downClosure G s) → Condensation.IsRigid G C) := by
  exact ⟨exists_lt_pathStat_of_infinite hadm hinf, exists_hasSum_maxEntropy_expectedCharge_eq hadm
      hinf, fun t hΓt hZ => ⟨maxEntropyRows_wall_critical hadm hΓt hZ,
      tsum_prob_maxEntropyRows_eq_one hadm hZ, tsum_prob_mul_pathStat_maxEntropyRows_eq_top hadm
      hΓt hZ, fun γ' m hγ' hm Γ hfix =>
      not_exists_pricingOutput_prob_eq_mul_exp_of_chargeCensusWall_eq hadm hΓt hγ' hm hfix,
      not_exists_drawnRows_prob_eq_mul_exp_of_chargeCensusWall_eq hadm hΓt⟩,
      chargeCensusWall_eq_zero_iff hadm hinf⟩

/-- **E-II-37(c), finite `Der(s)`** (II.37(c), with II.D20). At every
admissible grammar, start `s` and positive charge `γ` with finitely many derivations from `s`:
`θ` ranges over all of `ℝ` (the abscissa of convergence `θ_γ` is `−∞`), and `θ = 0` gives the
uniform law on `Der(s)`.

Reading: "finitely many" is `Finite (G.Derivation s)`; "the abscissa of convergence is `−∞`" is
`G.chargeCensusWall γ s = ⊥` (the census from `s` is finite at every real `θ`); the uniform law
gives every derivation the mass `1/|Der(s)|` (`Nat.card`). -/
theorem chargeCensusWall_eq_bot_of_finite_derivation {V : Type*} [Fintype V] (G : Skeleton V) (s :
    V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hfin : Finite (G.Derivation s)) :
    G.chargeCensusWall γ s = ⊥ ∧
    ∀ τ : G.Derivation s,
      τ.prob (G.maxEntropyRows γ 0) = 1 / (Nat.card (G.Derivation s) : ℝ) := by
  exact ⟨chargeCensusWall_eq_bot_of_finite γ hfin, prob_maxEntropyRows_zero_eq_inv_card hadm hfin⟩

/-- **E-II-37(c), the ends** (II.37(c), with II.D20, I.24). At every admissible
grammar, start `s` and positive charge `γ`: the cheapest derivations (those of accumulated charge
`Γ_min(s)`) form a finite nonempty set, and they are exactly the derivations that use only
cheapest productions — the mask of the cheapest derivations read as a restriction; among the laws
on `Der(s)` with expected charge `Γ_min(s)`, the uniform law on the cheapest
derivations has the greatest entropy, `ln` of their number, and is the only law that attains it.
When `Der(s)` is finite, the same holds at the largest charge `Γ_max(s) = max_τ Γ_γ(τ)` with the
dearest derivations; their mask is `pathStat_eq_maxDerivationCharge_iff`.

Reading: see the section head; the cheapest set is `{τ | Γ(τ) = Γ_min(s)}` and "uses only cheapest
productions" is: every production application of `τ` (`τ.uses`) lies in `G.cheapestMask γ`; the
uniform law on a finite set `A` gives `1/|A|` on `A` and `0` off it (`Nat.card` of the subtype);
`Γ_max(s)` is the supremum `⨆ τ, Γ(τ)` over the finite `Der(s)`. The link to I.24 is the
identification of the maximiser's support with the derivations of the mask; that the maximum-entropy
laws converge to it as `θ → ±∞` is `tendsto_prob_maxEntropyRows`. -/
theorem finite_nonempty_setOf_pathStat_eq_minDerivationCharge {V : Type*} [Fintype V] (G : Skeleton
    V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) :
    {τ : G.Derivation s | τ.pathStat γ = G.minDerivationCharge γ s}.Finite ∧
    {τ : G.Derivation s | τ.pathStat γ = G.minDerivationCharge γ s}.Nonempty ∧
    HasSum (fun τ : G.Derivation s => if τ.pathStat γ = G.minDerivationCharge γ s then
      1 / (Nat.card {σ : G.Derivation s // σ.pathStat γ = G.minDerivationCharge γ s} : ℝ)
      else 0) 1 ∧
    HasSum (fun τ : G.Derivation s => (if τ.pathStat γ = G.minDerivationCharge γ s then
      1 / (Nat.card {σ : G.Derivation s // σ.pathStat γ = G.minDerivationCharge γ s} : ℝ)
      else 0) * τ.pathStat γ) (G.minDerivationCharge γ s) ∧
    (∀ τ : G.Derivation s, τ.pathStat γ = G.minDerivationCharge γ s ↔
      ∀ u ∈ τ.uses, u.2 ∈ G.cheapestMask γ u.1) ∧
    (∀ q : G.Derivation s → ℝ, (∀ τ, 0 ≤ q τ) → HasSum q 1 →
      HasSum (fun τ => q τ * τ.pathStat γ) (G.minDerivationCharge γ s) →
      Summable (fun τ => Real.negMulLog (q τ)) ∧
      ∑' τ, Real.negMulLog (q τ) ≤
        Real.log (Nat.card {τ : G.Derivation s //
          τ.pathStat γ = G.minDerivationCharge γ s} : ℝ) ∧
      (∑' τ, Real.negMulLog (q τ) =
          Real.log (Nat.card {τ : G.Derivation s //
            τ.pathStat γ = G.minDerivationCharge γ s} : ℝ) ↔
        ∀ τ, q τ = if τ.pathStat γ = G.minDerivationCharge γ s then
          1 / (Nat.card {σ : G.Derivation s //
            σ.pathStat γ = G.minDerivationCharge γ s} : ℝ) else 0)) ∧
    (Finite (G.Derivation s) →
      HasSum (fun τ : G.Derivation s =>
        if τ.pathStat γ = ⨆ σ : G.Derivation s, σ.pathStat γ then
          1 / (Nat.card {σ : G.Derivation s //
            σ.pathStat γ = ⨆ σ' : G.Derivation s, σ'.pathStat γ} : ℝ) else 0) 1 ∧
      HasSum (fun τ : G.Derivation s =>
        (if τ.pathStat γ = ⨆ σ : G.Derivation s, σ.pathStat γ then
          1 / (Nat.card {σ : G.Derivation s //
            σ.pathStat γ = ⨆ σ' : G.Derivation s, σ'.pathStat γ} : ℝ) else 0) *
          τ.pathStat γ) (⨆ σ : G.Derivation s, σ.pathStat γ) ∧
      ∀ q : G.Derivation s → ℝ, (∀ τ, 0 ≤ q τ) → HasSum q 1 →
        HasSum (fun τ => q τ * τ.pathStat γ) (⨆ σ : G.Derivation s, σ.pathStat γ) →
        ∑' τ, Real.negMulLog (q τ) ≤
          Real.log (Nat.card {τ : G.Derivation s //
            τ.pathStat γ = ⨆ σ : G.Derivation s, σ.pathStat γ} : ℝ) ∧
        (∑' τ, Real.negMulLog (q τ) =
            Real.log (Nat.card {τ : G.Derivation s //
              τ.pathStat γ = ⨆ σ : G.Derivation s, σ.pathStat γ} : ℝ) ↔
          ∀ τ, q τ = if τ.pathStat γ = ⨆ σ : G.Derivation s, σ.pathStat γ then
            1 / (Nat.card {σ : G.Derivation s //
              σ.pathStat γ = ⨆ σ' : G.Derivation s, σ'.pathStat γ} : ℝ) else 0)) := by
  exact ⟨finite_setOf_pathStat_eq_minDerivationCharge hadm.charge_pos s,
      exists_pathStat_eq_minDerivationCharge hadm.productive hadm.charge_pos s,
      (hasSum_uniform_cheapest hadm.productive hadm.charge_pos s).1, (hasSum_uniform_cheapest
      hadm.productive hadm.charge_pos s).2, pathStat_eq_minDerivationCharge_iff
      hadm.productive hadm.charge_pos, fun q hq0 hq hc => negMulLog_le_log_card_cheapest
      hadm.productive hadm.charge_pos s q hq0 hq hc, fun _ => ⟨(hasSum_uniform_dearest
      hadm.productive γ s).1, (hasSum_uniform_dearest hadm.productive γ s).2, fun q hq0 hq hc =>
      negMulLog_le_log_card_dearest hadm.productive γ s q hq0 hq hc⟩⟩

/-- **E-II-37(c), the greatest accumulated charge** (II.37(c)). On a productive skeleton, at any
real charge `γ` and a rule `R` with finitely many derivations, every rule that `R` references has
finitely many derivations, and `Γ_max(R)` is the maximum over the productions `p` of `R` of
`γ(p) + Σ_S c_p(S)·Γ_max(S)`.

Reading: `Γ_max(R)` is `maxDerivationCharge`, the supremum of the accumulated charges; `R`
references `S` when some production `p` of `R` has `c_p(S) ≠ 0`. -/
theorem maxDerivationCharge_recursion {V : Type*} [Fintype V] {G : Skeleton V} (hG : G.Productive)
    (γ : G.ProdFun) (R : V) [Finite (G.Derivation R)] :
    (∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → Finite (G.Derivation S)) ∧
    (∀ p : G.Production R, γ R p + ∑ S, (G.mult R p S : ℝ) * G.maxDerivationCharge γ S ≤
      G.maxDerivationCharge γ R) ∧
    ∃ p : G.Production R, G.maxDerivationCharge γ R =
      γ R p + ∑ S, (G.mult R p S : ℝ) * G.maxDerivationCharge γ S := by
  exact ⟨fun p _ h => finite_derivation_of_mult_ne_zero hG p h,
    prodCharge_le_maxDerivationCharge hG γ, exists_isDearestProduction hG γ R⟩

/-- **E-II-37(c), the mask of the dearest derivations** (II.37(c)). On a productive skeleton, at any
real charge `γ` and a rule `R` with finitely many derivations, a derivation from `R` has the
greatest accumulated charge if and only if every production it applies is a dearest production of
its rule, one that attains the maximum of `maxDerivationCharge_recursion`. So the dearest
derivations are the derivations of a mask.

Reading: the mask is `dearestMask γ`, the applications are `τ.uses`. -/
theorem pathStat_eq_maxDerivationCharge_iff {V : Type*} [Fintype V] {G : Skeleton V}
    (hG : G.Productive) (γ : G.ProdFun) {R : V}
    [hR : Finite (G.Derivation R)] (τ : G.Derivation R) :
    τ.pathStat γ = G.maxDerivationCharge γ R ↔ ∀ u ∈ τ.uses, u.2 ∈ G.dearestMask γ u.1 := by
  exact Skeleton.pathStat_eq_maxDerivationCharge_iff hG γ τ

/-- **E-II-37(c), the limits at the ends** (II.37(c), with II.D20). At every admissible grammar,
start `s` and positive charge `γ`, the maximum-entropy law at `θ` tends, derivation by derivation,
to the uniform law on the cheapest derivations as `θ → ∞`; when `Der(s)` is finite it tends to the
uniform law on the dearest derivations as `θ → −∞`.

Reading: the law at `θ` is `τ ↦ τ.prob (G.maxEntropyRows γ θ)`; the uniform laws are those of
`finite_nonempty_setOf_pathStat_eq_minDerivationCharge`, `1/|A|` on the set `A` of cheapest
(dearest) derivations and `0` off it; the largest charge is the supremum over the finite `Der(s)`.
No rate is stated. -/
theorem tendsto_prob_maxEntropyRows {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (τ : G.Derivation s) :
    Tendsto (fun θ : ℝ => τ.prob (G.maxEntropyRows γ θ)) atTop
      (𝓝 (if τ.pathStat γ = G.minDerivationCharge γ s then
        1 / (Nat.card {σ : G.Derivation s // σ.pathStat γ = G.minDerivationCharge γ s} : ℝ)
        else 0)) ∧
    (Finite (G.Derivation s) →
      Tendsto (fun θ : ℝ => τ.prob (G.maxEntropyRows γ θ)) atBot
        (𝓝 (if τ.pathStat γ = ⨆ σ : G.Derivation s, σ.pathStat γ then
          1 / (Nat.card
            {σ : G.Derivation s // σ.pathStat γ = ⨆ σ' : G.Derivation s, σ'.pathStat γ} : ℝ)
          else 0))) := by
  exact ⟨tendsto_prob_maxEntropyRows_atTop G s γ hadm τ,
    fun _ => tendsto_prob_maxEntropyRows_atBot G s γ hadm τ⟩

/-- **E-II-37(d)** (II.37(d), with II.D20, I.D18, I.29; the unit charge). On a
productive grammar, preconditioned at its start `s`: at the unit charge `γ ≡ 1` a
`θ` lies above the abscissa of convergence `θ_γ` exactly when `e^{−θ}` lies below the singular point
`x_G`, and the maximum-entropy law at `θ` is the flat law at `x = e^{−θ}`; the flat base (the
flat law at the parameter `x_U`) has the unit base's expected size `n̄_U`, and it is the law of
greatest entropy among the laws on `Der(s)` with expected size `n̄_U`: every such law has finite
entropy at most the flat base's, with equality exactly at the flat base.

Reading: the second clause is an equality of rows at every real `θ`; the rows name a law where the
partition sum at `θ` converges, above `θ_γ` and at `θ_γ` itself where the sum is finite there. The
unit charge is `G.unitCharge` (positive, so with `hG` and `hpre` the grammar is
admissible at it); the flat law at `x` is `G.sizeTiltRows G.unitCharge x` and
`x_G = G.sizeWall G.unitCharge s` (as `sizeTransform_unitCharge_ne_top_of_lt_sizeWall`,
`sizeTiltRows_unitCharge_chartInv_unique` read them); `x_U` is `G.boltzmannParameter s` and `n̄_U`
the unit base's solved charge `G.chargedLfp G.unitCharge G.equalShares s` (as
`sizeTiltExpectedSize_eq_boltzmannTargetSize_iff` reads them); the length of a derivation is
`DerivationLaw.nodeCount` (the accumulated unit charge); the flat base's entropy is
`G.derivationEntropy` of its rows. -/
theorem chargeCensusWall_unitCharge_lt_iff_lt_sizeWall {V : Type*} [Fintype V] (G : Skeleton V)
    (hG : G.Productive) (s : V) (hpre : G.IsPreconditioned s) :
    (∀ θ : ℝ, G.chargeCensusWall G.unitCharge s < (θ : EReal) ↔
      ENNReal.ofReal (Real.exp (-θ)) < G.sizeWall G.unitCharge s) ∧
    (∀ θ : ℝ, G.maxEntropyRows G.unitCharge θ = G.sizeTiltRows G.unitCharge (Real.exp (-θ))) ∧
    HasSum (fun τ : G.Derivation s =>
        τ.prob (G.sizeTiltRows G.unitCharge (G.boltzmannParameter s)) *
          (DerivationLaw.nodeCount τ : ℝ))
      (G.chargedLfp G.unitCharge G.equalShares s) ∧
    ∀ q : G.Derivation s → ℝ, (∀ τ, 0 ≤ q τ) → HasSum q 1 →
      HasSum (fun τ => q τ * (DerivationLaw.nodeCount τ : ℝ))
        (G.chargedLfp G.unitCharge G.equalShares s) →
      Summable (fun τ => Real.negMulLog (q τ)) ∧
      ∑' τ, Real.negMulLog (q τ) ≤
        G.derivationEntropy (G.sizeTiltRows G.unitCharge (G.boltzmannParameter s)) s ∧
      (∑' τ, Real.negMulLog (q τ) =
          G.derivationEntropy (G.sizeTiltRows G.unitCharge (G.boltzmannParameter s)) s ↔
        ∀ τ, q τ = τ.prob (G.sizeTiltRows G.unitCharge (G.boltzmannParameter s))) := by
  exact ⟨chargeCensusWall_unitCharge_lt_iff s, fun θ => maxEntropyRows_unitCharge_eq_sizeTiltRows
      θ, hasSum_prob_sizeTiltRows_boltzmannParameter_mul_nodeCount hG s hpre,
      flatBase_maxEntropy hG s hpre⟩

/-- **W-II.37** (the skeleton of the witness of E-II-37(e)): rules `A = true`, `B = false`;
`A → a⟨A⟩ | ⟨B⟩` (productions `true` the stay, `false` the exit to `B`), `B → b⟨B⟩ | e`
(productions `true` the stay, `false` terminal). -/
def occupancyConstraintGrammar : Skeleton Bool where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p = true then (if S = R then 1 else 0)
    else (if R = true ∧ S = false then 1 else 0)
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **E-II-37(e), witness W-II.37** (II.37(e); the constraint must grow along every cyclic
component). On `A → a⟨A⟩ | ⟨B⟩`, `B → b⟨B⟩ | e`, over the proper subcritical laws:
holding the expected number of `A`-nodes at `2` is holding `A`'s stay output at `1/2`, and so is
holding the radius of `A`'s component at `1/2`; under it the entropy from `A` is `2 ln 2 + h(q)/(1 −
q)`, `q` the stay output of `B` and `h` the binary entropy; so the entropy is unbounded under either
constraint and no law attains a maximum.

Reading: a law is its rows `Q` (proper and subcritical: a derivation finishes with probability one
and the expected counts are finite); the expected number of `A`-nodes from `A` is `expectedVisits Q
hQ A A`; the radius of `A`'s component is `componentRadius (meanMatrix Q) (Condensation.component
occupancyConstraintGrammar A)`;
the entropy from `A` is `derivationEntropy Q A`; `h = Real.binEntropy` (natural log).
"No maximum" is: no law meeting the constraint has entropy at least that of every other law
meeting it. The radius arm ("holding one component's radius instead fails the same way") is
carried by the equivalence with the same stay-output constraint.

Kept, though the proof does not read it: that the law supposed to have the greatest entropy is
itself subcritical and meets the constraint. A maximum is attained at one of the laws compared; the
conditions on the laws it is compared with are read. -/
theorem witness_occupancyConstraintGrammar_not_exists_maximal :
    (∀ (Q : occupancyConstraintGrammar.ProdFun) (hQ : occupancyConstraintGrammar.IsProperLaw Q),
      occupancyConstraintGrammar.IsSubcriticalLaw Q →
      (occupancyConstraintGrammar.expectedVisits Q hQ true true = 2 ↔ Q true true = 1 / 2) ∧
      (componentRadius (occupancyConstraintGrammar.meanMatrix Q) (Condensation.component
          occupancyConstraintGrammar true) =
          1 / 2 ↔ Q true true = 1 / 2) ∧
      (Q true true = 1 / 2 →
        occupancyConstraintGrammar.derivationEntropy Q true =
          2 * Real.log 2 + Real.binEntropy (Q false true) / (1 - Q false true))) ∧
    (∀ M : ℝ, ∃ (Q : occupancyConstraintGrammar.ProdFun) (hQ :
        occupancyConstraintGrammar.IsProperLaw Q),
      occupancyConstraintGrammar.IsSubcriticalLaw Q ∧ occupancyConstraintGrammar.expectedVisits Q hQ
          true true = 2 ∧
      M < occupancyConstraintGrammar.derivationEntropy Q true) ∧
    ¬ ∃ (Q : occupancyConstraintGrammar.ProdFun) (hQ : occupancyConstraintGrammar.IsProperLaw Q),
      occupancyConstraintGrammar.IsSubcriticalLaw Q ∧ occupancyConstraintGrammar.expectedVisits Q hQ
          true true = 2 ∧
      ∀ (Q' : occupancyConstraintGrammar.ProdFun) (hQ' : occupancyConstraintGrammar.IsProperLaw Q'),
        occupancyConstraintGrammar.IsSubcriticalLaw Q' → occupancyConstraintGrammar.expectedVisits
            Q' hQ' true true = 2 →
        occupancyConstraintGrammar.derivationEntropy Q' true
            ≤ occupancyConstraintGrammar.derivationEntropy Q true := by
  exact ⟨OccupancyConstraintWitness.occupancy_constraint_expectedVisits_eq_two_iff,
      OccupancyConstraintWitness.occupancy_constraint_exists_isProperLaw_entropy_gt,
      OccupancyConstraintWitness.occupancy_constraint_not_exists_isProperLaw_maximal⟩

/-- **E-II-37(f)** (II.37(f); a whole-grammar radius target). On every grammar, at every start `s`,
and for a target `r < 1` of the spectral radius of the whole grammar's mean matrix that some law
meets: among the laws whose mean matrix has spectral radius `r`, a law of greatest entropy from `s`
exists. It need not be strictly positive (`exists_eq_zero_of_realRadius_eq_zero`, at `r = 0`);
uniqueness, and strict positivity at `0 < r < 1`, are not claimed.

Reading: a law is its rows `Q` (proper; not required strictly positive — the positivity of the
maximiser is not claimed, so the class is the closed one); the mean matrix is `G.meanMatrix Q` and
its spectral radius `realRadius` (so `ρ(M) = r < 1` makes the law subcritical); the entropy from `s`
is `G.derivationEntropy Q s`; "a target that some law meets" is the hypothesis that the constraint
set is nonempty (a target no law meets — a positive `r` on an acyclic grammar, say — has no law to
maximise over, and the existence claimed is that of a maximiser in a nonempty class).

Widened: productivity of `G` (`hG`) and preconditioning at `s` (`hpre`) are not
read. -/
theorem exists_maxEntropy_of_realRadius_eq {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (r : ℝ)
    (hr : r < 1)
    (hfeas : ∃ Q : G.ProdFun, G.IsProperLaw Q ∧ realRadius (G.meanMatrix Q) = r) :
    ∃ Q : G.ProdFun, G.IsProperLaw Q ∧ realRadius (G.meanMatrix Q) = r ∧
      ∀ Q' : G.ProdFun, G.IsProperLaw Q' → realRadius (G.meanMatrix Q') = r →
        G.derivationEntropy Q' s ≤ G.derivationEntropy Q s := by
  exact Skeleton.exists_maxEntropy_of_realRadius_eq s hr hfeas

/-- **E-II-55(a), the maximum-entropy law** (II.55(a): the chart reading of II.37(b), its route
through I.35, with II.D20, I.D21). At every admissible grammar, start `s` and positive charge `γ`,
at every `θ > θ_γ`: `Q_θ` is the named law of the weights `e^{−θγ(p)}`, with normaliser `Z^γ_θ`, and
its size-weighted total from `s` is finite (every node carries charge at least `min γ`, so `|τ| ≤
Γ_γ(τ)/min γ`); the share vectors of II.37(b) are I.35(b), read at `s` (I.35(d)).

Reading: see the section head; the weights are `fun R p => Real.exp (-(θ * γ R p))`, the named
law `G.namedRows` of them (I.D21), the tree total `NamedLaw.treeTotal` and the
size-weighted total `NamedLaw.sizeTotal` (`Σ_τ |τ|·e^{−θΓ_γ(τ)}`, in `[0, ∞]`); "normaliser
`Z^γ_θ`" is `Z(R) = G.chargeCensus γ θ R` at every rule. The weights are strictly positive by
construction, so I.35(b)'s `ω > 0` is not restated. -/
theorem maxEntropyLaw_door {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) :
    ∀ θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) →
      G.maxEntropyRows γ θ = G.namedRows (fun R p => Real.exp (-(θ * γ R p))) ∧
      (∀ R, NamedLaw.treeTotal (G := G) (fun R p => Real.exp (-(θ * γ R p))) R =
        G.chargeCensus γ θ R) ∧
      NamedLaw.sizeTotal (G := G) (fun R p => Real.exp (-(θ * γ R p))) s ≠ ⊤ := by
  exact NamedLaw.maxEntropyLaw_door s γ hadm

/-- **E-II-37(f), positivity can fail** (II.37(f); a whole-grammar radius target). The law of
greatest entropy under a whole-grammar radius target need not be strictly
positive: at `r = 0` every reachable cycle loses a production. Every proper law whose mean matrix
has spectral radius `0` has a nilpotent mean matrix — no cycle of rules survives on the
productions it keeps — and, when a cyclic component is reachable from `s`, it gives some
production of a rule reachable from `s` the value `0`. So on such a grammar no law meeting the
target `r = 0`, the maximiser of `exists_maxEntropy_of_realRadius_eq` included, is strictly
positive.

Reading: a law is its rows `Q` (proper), its mean matrix `G.meanMatrix Q`, its spectral radius
`realRadius`, as in `exists_maxEntropy_of_realRadius_eq`; "no cycle of rules survives" is
`IsNilpotent` of the mean matrix (every closed path of references through productions with positive
value would give a positive diagonal entry of a power); "a cyclic component is reachable" is
`¬ Condensation.IsAcyclicBelow G s`, "reachable from `s`" is `Condensation.downClosure G s`.
Widened: stated at every skeleton and start, not only at the admissible ones
(productive, preconditioned at `s`), since none of these is used. This statement settles positivity
at `r = 0` only; uniqueness of the law of greatest entropy, and its strict positivity at
`0 < r < 1`, are not claimed. -/
theorem exists_eq_zero_of_realRadius_eq_zero {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (s : V) (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (hr : realRadius (G.meanMatrix Q) = 0) :
    IsNilpotent (G.meanMatrix Q) ∧
      (¬ Condensation.IsAcyclicBelow G s →
        ∃ R ∈ Condensation.downClosure G s, ∃ p : G.Production R, Q R p = 0) := by
  exact ⟨isNilpotent_of_realRadius_eq_zero hr,
    fun h => G.exists_eq_zero_of_realRadius_meanMatrix_eq_zero s hQ.1 hr h⟩

/-- **E-II-37(f), witness: a law of greatest entropy with a zero** (II.37(f)). On
`S → ⟨A⟩ | ⟨B⟩ | s`, `A → a⟨A⟩ | ⟨B⟩ | e`, `B → b⟨B⟩ | ⟨A⟩ | e`, among the proper laws whose mean
matrix has spectral radius `1/2`: the greatest entropy from `A` is `ln 20`, it is attained, and a
law attains it exactly when its rows are `(1/2, 2/5, 1/10)` at `A` and `(1/2, 0, 1/2)` at
`B`. The reference from `B` to `A` has probability zero.

Reading: the rules `S, A, B` are `0, 1, 2`; at `A` and `B` the productions are the self-reference,
the crossing and the exit, in this order. `S` is not reached from `A`, so its row is free. -/
theorem witness_crossedLoops_maxEntropy_eq_zero :
    (∃ Q : RadiusTargetEntropyWitness.crossedLoops.ProdFun,
      RadiusTargetEntropyWitness.crossedLoops.IsProperLaw Q ∧
        realRadius (RadiusTargetEntropyWitness.crossedLoops.meanMatrix Q) = 1 / 2 ∧
          RadiusTargetEntropyWitness.crossedLoops.derivationEntropy Q 1 = Real.log 20) ∧
    ∀ Q : RadiusTargetEntropyWitness.crossedLoops.ProdFun,
      RadiusTargetEntropyWitness.crossedLoops.IsProperLaw Q →
        realRadius (RadiusTargetEntropyWitness.crossedLoops.meanMatrix Q) = 1 / 2 →
          RadiusTargetEntropyWitness.crossedLoops.derivationEntropy Q 1 ≤ Real.log 20 ∧
          (RadiusTargetEntropyWitness.crossedLoops.derivationEntropy Q 1 = Real.log 20 ↔
            Q 1 = ![1 / 2, 2 / 5, 1 / 10] ∧ Q 2 = ![1 / 2, 0, 1 / 2]) := by
  exact ⟨⟨RadiusTargetEntropyWitness.oneWayLaw, RadiusTargetEntropyWitness.isProperLaw_oneWayLaw,
      RadiusTargetEntropyWitness.realRadius_oneWayLaw,
      (RadiusTargetEntropyWitness.derivationEntropy_loop_eq_iff
        RadiusTargetEntropyWitness.isProperLaw_oneWayLaw
        RadiusTargetEntropyWitness.realRadius_oneWayLaw).2 ⟨rfl, rfl⟩⟩,
    fun _ hQ hr => ⟨RadiusTargetEntropyWitness.derivationEntropy_loop_le hQ hr,
      RadiusTargetEntropyWitness.derivationEntropy_loop_eq_iff hQ hr⟩⟩

/-- **E-II-37(f), witness: two laws of greatest entropy** (II.37(f)). On
`S → ⟨A⟩ | ⟨B⟩ | s`, `A → a⟨A⟩ | ⟨B⟩ | e`, `B → b⟨B⟩ | ⟨A⟩ | e` there are two proper laws whose
mean matrices have spectral radius `1/2`, both of greatest entropy from `S` among the proper laws of
that radius, and a derivation from `S` to which they give different probabilities. -/
theorem witness_crossedLoops_two_laws_maxEntropy :
    ∃ Q₁ Q₂ : RadiusTargetEntropyWitness.crossedLoops.ProdFun,
      (∀ Q, Q = Q₁ ∨ Q = Q₂ → RadiusTargetEntropyWitness.crossedLoops.IsProperLaw Q ∧
        realRadius (RadiusTargetEntropyWitness.crossedLoops.meanMatrix Q) = 1 / 2 ∧
          ∀ Q' : RadiusTargetEntropyWitness.crossedLoops.ProdFun,
            RadiusTargetEntropyWitness.crossedLoops.IsProperLaw Q' →
              realRadius (RadiusTargetEntropyWitness.crossedLoops.meanMatrix Q') = 1 / 2 →
                RadiusTargetEntropyWitness.crossedLoops.derivationEntropy Q' 0 ≤
                  RadiusTargetEntropyWitness.crossedLoops.derivationEntropy Q 0) ∧
      ∃ τ : RadiusTargetEntropyWitness.crossedLoops.Derivation 0, τ.prob Q₁ ≠ τ.prob Q₂ := by
  exact RadiusTargetEntropyWitness.exists_two_laws_of_greatest_entropy

section StatementsII37

open StoppedPath
open scoped NNReal

/-! #### II.37(g) — the best rate of entropy per unit of charge -/

/-- **E-II-37(g), the best rate of entropy per unit of charge** (II.37(g)). At an admissible grammar
there is a least `θ` at which the charge census from `s` is at most one. It is the least upper bound
of the entropy over the expected charge, over all laws on the derivations from `s` with finite
expected charge, and some law attains it exactly when `θ` lies above the abscissa of convergence.

Reading: the charge census `Z^γ_θ(s)` is `G.chargeCensus γ θ s`, in `[0, ∞]`; the abscissa of
convergence is `G.chargeCensusWall γ s`, an extended real; the rates of all laws with finite
expected charge are the set `G.entropyPerChargeRates γ s`. -/
theorem exists_isLeast_and_isLUB_entropyPerChargeRates {V : Type*} [Fintype V] {G : Skeleton V}
    {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) :
    ∃ θ : ℝ, IsLeast {θ : ℝ | G.chargeCensus γ θ s ≤ 1} θ ∧
      IsLUB (G.entropyPerChargeRates γ s) θ ∧
      (θ ∈ G.entropyPerChargeRates γ s ↔ G.chargeCensusWall γ s < (θ : EReal)) := by
  exact PricedGrammars.Skeleton.exists_isLeast_and_isLUB_entropyPerChargeRates hadm

/-- **E-II-37(g), the dichotomy** (II.37(g)). At an admissible grammar either the charge census from
`s` is one at exactly one point above its abscissa of convergence, or the abscissa is a real number
at which the census is at most one.

Reading: the charge census `Z^γ_θ(s)` is `G.chargeCensus γ θ s`, in `[0, ∞]`; the abscissa of
convergence is `G.chargeCensusWall γ s`, an extended real. -/
theorem existsUnique_chargeCensus_eq_one_or_wall_le_one {V : Type*} [Fintype V] {G : Skeleton V}
    {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) :
    (∃! θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) ∧ G.chargeCensus γ θ s = 1) ∨
      ∃ t : ℝ, G.chargeCensusWall γ s = (t : EReal) ∧ G.chargeCensus γ t s ≤ 1 := by
  exact PricedGrammars.Skeleton.existsUnique_chargeCensus_eq_one_or_wall_le_one hadm

/-- **E-II-37(g), not both** (II.37(g)). At an admissible grammar, where the charge census from `s`
is one at some point above its abscissa of convergence, it is above one at the abscissa.

Reading: the charge census `Z^γ_θ(s)` is `G.chargeCensus γ θ s`, in `[0, ∞]`; the abscissa of
convergence is `G.chargeCensusWall γ s`, an extended real. -/
theorem not_wall_le_one_of_chargeCensus_eq_one {V : Type*} [Fintype V] {G : Skeleton V} {s : V}
    {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) {θ t : ℝ}
    (hθ : G.chargeCensusWall γ s < ↑θ) (h : G.chargeCensus γ θ s = 1)
    (ht : G.chargeCensusWall γ s = ↑t) :
    ¬ G.chargeCensus γ t s ≤ 1 := by
  exact PricedGrammars.Skeleton.not_wall_le_one_of_chargeCensus_eq_one hadm hθ h ht

/-- **E-II-37(g), the best rate is attained exactly once** (II.37(g)). At an admissible grammar,
where the charge census from `s` is one at `θ`, a law on the derivations from `s` of finite expected
charge `c` has entropy at most `θ·c`, with equality exactly at the maximum-entropy law at `θ`.

Reading: the charge census `Z^γ_θ(s)` is `G.chargeCensus γ θ s`, in `[0, ∞]`; the maximum-entropy
law at `θ` has the rows `G.maxEntropyRows γ θ`. -/
theorem tsum_negMulLog_le_mul_of_chargeCensus_eq_one {V : Type*} [Fintype V] {G : Skeleton V}
    {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) {θ : ℝ}
    (h : G.chargeCensus γ θ s = 1) {q : G.Derivation s → ℝ}
    (hq0 : ∀ (τ : G.Derivation s), 0 ≤ q τ) (hq : HasSum q 1) {c : ℝ}
    (hc : HasSum (fun τ => q τ * Derivation.pathStat γ τ) c) :
    ∑' τ, Real.negMulLog (q τ) ≤ θ * c ∧
      (∑' τ, Real.negMulLog (q τ) = θ * c ↔ ∀ τ, q τ = τ.prob (G.maxEntropyRows γ θ)) := by
  exact PricedGrammars.Skeleton.tsum_negMulLog_le_mul_of_chargeCensus_eq_one hadm h hq0 hq hc

/-- **E-II-37(g), every derivation has the same surprisal per unit of charge** (II.37(g)). At an
admissible grammar, where the charge census from `s` is one at `θ`, the maximum-entropy law `P` at
`θ` has `−ln P(τ) = θ·Γ_γ(τ)` for every derivation `τ` from `s`, `Γ_γ(τ)` its total charge.

Reading: the charge census `Z^γ_θ(s)` is `G.chargeCensus γ θ s`, in `[0, ∞]`; the maximum-entropy
law at `θ` has the rows `G.maxEntropyRows γ θ`. -/
theorem neg_log_prob_maxEntropyRows_of_chargeCensus_eq_one {V : Type*} [Fintype V]
    {G : Skeleton V} {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) {θ : ℝ}
    (h : G.chargeCensus γ θ s = 1) (τ : G.Derivation s) :
    -Real.log (τ.prob (G.maxEntropyRows γ θ)) = θ * τ.pathStat γ := by
  exact PricedGrammars.Skeleton.neg_log_prob_maxEntropyRows_of_chargeCensus_eq_one hadm h τ

/-- **E-II-37(g), at the wall the best rate is not attained** (II.37(g)). At an admissible grammar,
where the charge census from `s` is at most one at its abscissa of convergence `t`, every law on the
derivations from `s` of finite expected charge `c` has entropy below `t·c`.

Reading: the charge census `Z^γ_θ(s)` is `G.chargeCensus γ θ s`, in `[0, ∞]`; the abscissa of
convergence is `G.chargeCensusWall γ s`, an extended real. -/
theorem tsum_negMulLog_lt_mul_of_wall_le_one {V : Type*} [Fintype V] {G : Skeleton V} {s : V}
    {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) {t : ℝ} (ht : G.chargeCensusWall γ s = ↑t)
    (h : G.chargeCensus γ t s ≤ 1) {q : G.Derivation s → ℝ}
    (hq0 : ∀ (τ : G.Derivation s), 0 ≤ q τ) (hq : HasSum q 1) {c : ℝ}
    (hc : HasSum (fun τ => q τ * Derivation.pathStat γ τ) c) :
    ∑' τ, Real.negMulLog (q τ) < t * c := by
  exact PricedGrammars.Skeleton.tsum_negMulLog_lt_mul_of_wall_le_one hadm ht h hq0 hq hc

/-- **E-II-37(g), at the wall the best rate is approached** (II.37(g)). At an admissible grammar,
where the charge census from `s` is at most one at its abscissa of convergence `t`: as `θ` decreases
to `t`, the expected charge of the maximum-entropy law at `θ` leaves every bound, and its entropy
divided by its expected charge tends to `t`.

Reading: the charge census `Z^γ_θ(s)` is `G.chargeCensus γ θ s`, in `[0, ∞]`; the abscissa of
convergence is `G.chargeCensusWall γ s`, an extended real; the maximum-entropy law at `θ` has the
rows `G.maxEntropyRows γ θ`. -/
theorem tendsto_maxEntropy_rate_nhdsGT {V : Type*} [Fintype V] {G : Skeleton V} {s : V}
    {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) {t : ℝ} (ht : G.chargeCensusWall γ s = ↑t)
    (h : G.chargeCensus γ t s ≤ 1) :
    Tendsto (fun θ => ∑' τ : G.Derivation s, τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ)
        (𝓝[>] t) atTop ∧
      Tendsto (fun θ => (∑' τ : G.Derivation s, Real.negMulLog (τ.prob (G.maxEntropyRows γ θ))) /
        ∑' τ : G.Derivation s, τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ) (𝓝[>] t) (𝓝 t) := by
  exact PricedGrammars.Skeleton.tendsto_maxEntropy_rate_nhdsGT hadm ht h

open EntropyPerChargeWitness PathRuleSpreadWitness in
/-- **E-II-37(g), the rate can be attained** (II.37(g)). On `A → ⟨A⟩ | ε` at the unit charge the
census is one at `ln 2`, above the abscissa of convergence, the best rate is `ln 2`, and a law
attains it.

Reading: the grammar with `k` references in its stay is `stayRule k`; the charge census `Z^γ_θ(s)`
is `G.chargeCensus γ θ s`, in `[0, ∞]`; the abscissa of convergence is `G.chargeCensusWall γ s`, an
extended real; the rates of all laws with finite expected charge are the set
`G.entropyPerChargeRates γ s`. -/
theorem witness_stayRule_mem_entropyPerChargeRates :
    (stayRule 1).chargeCensusWall (fun _ _ => 1) () < ((Real.log 2 : ℝ) : EReal) ∧
      (stayRule 1).chargeCensus (fun _ _ => 1) (Real.log 2) () = 1 ∧
      IsLUB ((stayRule 1).entropyPerChargeRates (fun _ _ => 1) ()) (Real.log 2) ∧
      Real.log 2 ∈ (stayRule 1).entropyPerChargeRates (fun _ _ => 1) () := by
  exact PricedGrammars.EntropyPerChargeWitness.mem_entropyPerChargeRates_single

open EntropyPerChargeWitness PathRuleSpreadWitness in
/-- **E-II-37(g), the rate need not be attained** (II.37(g)). On `A → ⟨A⟩⟨A⟩ | ε` at the unit charge
the abscissa of convergence is `ln 2`, the census there is at most one, the best rate is `ln 2`, and
no law of finite expected charge attains it.

Reading: the grammar with `k` references in its stay is `stayRule k`; the charge census `Z^γ_θ(s)`
is `G.chargeCensus γ θ s`, in `[0, ∞]`; the abscissa of convergence is `G.chargeCensusWall γ s`, an
extended real; the rates of all laws with finite expected charge are the set
`G.entropyPerChargeRates γ s`. -/
theorem witness_stayRule_not_mem_entropyPerChargeRates :
    (stayRule 2).chargeCensusWall unitCharge () = ((Real.log 2 : ℝ) : EReal) ∧
      (stayRule 2).chargeCensus unitCharge (Real.log 2) () ≤ 1 ∧
      IsLUB ((stayRule 2).entropyPerChargeRates unitCharge ()) (Real.log 2) ∧
      Real.log 2 ∉ (stayRule 2).entropyPerChargeRates unitCharge () := by
  exact PricedGrammars.EntropyPerChargeWitness.not_mem_entropyPerChargeRates_double

end StatementsII37

/-! ### J. The escort: the whole-output law raised to an order, as a chart-defined share vector
(II.38) -/

/-- **E-II-38(a)** (II.38(a)). At every priced grammar (and every cut law) with
law `P` from `s`, at every order `β` where `Y_β(s) < ∞` (every `β > β*`, II.11(c); at `β = β*` on
a branching reach `Y_{β*}(s)` may be finite — the escort then exists but is critical, as in
`witness_doubleStayExitGraph_escortRows_critical`): the escort `P_β(τ) := P(τ)^β / Y_β(s)` is a
proper law on `Der(s)`, and it is the law of a context-free assignment: the rows
`Q_β(p|R) = P(p|R)^β Π_S Y_β(S)^{c_p(S)} / Y_β(R)` are proper and strictly positive, they give every
derivation from `s` the mass `P_β(τ)`, and for `β > β*` the branching law they generate from `s` is
`P_β`.

Reading: `Q` ranges over `IsDrawnRows`; the rows `Q_β` are `escortRows G Q β`; the orders are `β ≥
0` (II.D8's range) with `Y_β(s) ≠ ∞`, which contains every `β > β*` and the critical case; "proper
on `Der(s)`" is `HasSum … 1` of the masses; the rows are stated on the whole skeleton, so the reach
of `s` is the skeleton (`IsPreconditioned s`, the standard preconditioning, needed here because
`Y_β` may be infinite at a rule off the reach); "the branching law they generate" is the library
`derivationMeasure` (junk `0` off subcriticality, hence asserted for `β > β*` only, where
`isSubcriticalLaw_escortRows_of_discoveryExponent_lt` gives subcriticality), on singletons. The
facts of the opening sentence (`Y_β(s) < ∞` above `β*`, `= ∞` below, `β* < 1`) are
`poweredSum_least_fixedPoint_poweredStep`(c),(d) and
`isSubcriticalLaw_escortRows_of_discoveryExponent_lt`. The rows name the target law; the share
vector that prices to it is the one of `existsUnique_shareVector_chart_eq_escortRows`. -/
theorem prob_escortRows_eq_rpow_div_poweredSum {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (s : V)
    (hpre : G.IsPreconditioned s) (β : ℝ) (hβ : 0 ≤ β) (hY : G.poweredSum Q β s ≠ ⊤) :
    HasSum (fun τ : G.Derivation s => τ.prob Q ^ β / (G.poweredSum Q β s).toReal) 1 ∧
    G.IsProperLaw (escortRows G Q β) ∧ G.IsPositiveLaw (escortRows G Q β) ∧
    (∀ τ : G.Derivation s,
      τ.prob (escortRows G Q β) = τ.prob Q ^ β / (G.poweredSum Q β s).toReal) ∧
    (G.discoveryExponent Q s < β →
      ∃ h : G.IsProperLaw (escortRows G Q β), ∀ τ : G.Derivation s,
        G.derivationMeasure (escortRows G Q β) h s {τ} =
          ENNReal.ofReal (τ.prob Q ^ β / (G.poweredSum Q β s).toReal)) := by
  exact ⟨hasSum_escort hQ hβ hY,
      isProperLaw_escortRows_of_isPreconditioned hQ hpre
      hβ
      hY, isPositiveLaw_escortRows_of_isPreconditioned hQ hpre hβ hY, fun τ =>
      prob_escortRows_of_isPreconditioned hQ hpre hβ hY τ, fun hlt =>
      derivationMeasure_escortRows_singleton G hQ hpre hβ hY hlt⟩

/-- **E-II-38(b)** (II.38(b)). `Q_β` is subcritical: its mean matrix — the dressed
matrix of order `β`, entries `Σ_p Q_β(p|R) c_p(S)`, similar to the Jacobian of the powered system
at its least solution — has radius below one for every `β > β*`; the radius tends to one as
`β ↓ β*` on a reach with a cyclic component, and equals one at `β*` where `Y_{β*}(s)` is finite:
`β*` is the escort's abscissa of convergence; at `β < β*` there is no escort (`Y_β = ∞`).

Reading: `Q`, `s`, preconditioning as in `prob_escortRows_eq_rpow_div_poweredSum`; the dressed
matrix is the library mean matrix `G.meanMatrix (escortRows G Q β)` (definitionally `tiltMean` of
the powered rows); "radius below one" is `IsSubcriticalLaw`; the similarity is conjugation by the
diagonal of `Y_β` with the library Jacobian `Skeleton.censusJacobian` of the powered system (at the
variable `z = 1`) at `Y_β`; "a reach with a cyclic component" is `¬ IsAcyclicBelow G s`; the radius
is the library `realRadius`; "`β ↓ β*`" is the limit along `𝓝[>] β*`; the orders below `β*` are
`0 ≤ β < β*` (II.D8's range; on an acyclic reach `β* = 0` and the clause is empty). -/
theorem isSubcriticalLaw_escortRows_of_discoveryExponent_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V)
    (hprod : G.Productive) (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (s : V)
    (hpre : G.IsPreconditioned s) :
    (∀ β : ℝ, G.discoveryExponent Q s < β →
      G.IsSubcriticalLaw (escortRows G Q β) ∧
      G.meanMatrix (escortRows G Q β) =
        Matrix.diagonal (fun R => ((G.poweredSum Q β R).toReal)⁻¹) *
          Skeleton.censusJacobian G (fun R p => Q R p ^ β) 1
            (fun S => (G.poweredSum Q β S).toReal) *
          Matrix.diagonal (fun S => (G.poweredSum Q β S).toReal)) ∧
    (∀ β : ℝ, 0 ≤ β → β < G.discoveryExponent Q s → G.poweredSum Q β s = ⊤) ∧
    (¬ Condensation.IsAcyclicBelow G s →
      Tendsto (fun β => realRadius (G.meanMatrix (escortRows G Q β)))
        (𝓝[>] (G.discoveryExponent Q s)) (𝓝 1) ∧
      (G.poweredSum Q (G.discoveryExponent Q s) s ≠ ⊤ →
        realRadius (G.meanMatrix (escortRows G Q (G.discoveryExponent Q s))) = 1)) := by
  exact ⟨fun β hβ => ⟨isSubcriticalLaw_escortRows hQ hpre hβ,
      meanMatrix_escortRows_of_discoveryExponent_lt hQ hpre hβ⟩, fun β hβ0 hβ =>
      poweredSum_eq_top_of_lt_discoveryExponent hβ0 hβ, fun hcyc => ⟨tendsto_realRadius_escortRows
      hprod hQ hpre hcyc,
      fun hY => realRadius_escortRows_discoveryExponent G hprod hQ
      hpre hcyc hY⟩⟩

/-- **E-II-38(b), the order `β*` on a linear reach** (II.38, opening sentence: "at `β = β*` itself
`Y_{β*}(s)` is infinite on a linear reach"). At every priced grammar (and every cut law) and start
`s` with infinitely many derivations, if no component reachable from `s` is branching, then
`Y_{β*}(s) = ∞`: there is no escort of order `β*`. (On a branching reach the sum can be finite and
the escort critical: `witness_doubleStayExitGraph_escortRows_critical`.)

Reading: as in `isSubcriticalLaw_escortRows_of_discoveryExponent_lt`; "no component reachable from
`s` is branching" is: no rule of the down-closure of `s` lies in a branching component
(`Condensation.IsBranchingComponent`), as in `natDomain_diff_interior_eq_critical`; "infinitely
many" is `Infinite (G.Derivation s)`. -/
theorem poweredSum_discoveryExponent_eq_top_of_linear {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (hprod : G.Productive) (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (s : V)
    (hpre : G.IsPreconditioned s) (hinf : Infinite (G.Derivation s))
    (hlin : ∀ R ∈ Condensation.downClosure G s, ¬ Condensation.IsBranchingComponent G R) :
    G.poweredSum Q (G.discoveryExponent Q s) s = ⊤ := by
  exact PricedGrammars.NaturalDomain.poweredSum_discoveryExponent_eq_top_of_linear hprod hpre hlin
    ⟨Skeleton.isProperLaw_of_isDrawnRows hQ, Skeleton.isPositiveLaw_of_isDrawnRows hQ,
      Skeleton.isSubcriticalLaw_of_isDrawnRows hQ⟩

open StayExitInference RigidSelfLoopWitness in
/-- **E-II-38(d), witness: the order zero on a self-loop** (II.38, opening sentence). On
`S → ⟨S⟩ | a`, admissible and priced at every positive charge: at every priced grammar `β* = 0`,
every order `β > 0` has a finite powered sum, so an escort, `Y_0(s) = ∞`, and no law on the
derivations gives all of them one mass.

Reading: the skeleton is `RigidSelfLoopWitness.skeleton`; the priced grammar whose existence is
stated at each charge has the law `(1/2, 1/2)`; "no law gives all derivations one mass" is over
the probability measures on `Der(s)`. -/
theorem witness_selfLoop_poweredSum_zero_eq_top :
    (∀ γ : skeleton.ProdFun, skeleton.IsPositiveCharge γ →
      skeleton.IsAdmissibleGrammar () γ ∧
        ∃ P : skeleton.PricedGrammar, P.charge = γ ∧ P.output = law (1 / 2)) ∧
    ∀ P : skeleton.PricedGrammar, P.discoveryExponent () = 0 ∧
      (∀ β : ℝ, 0 < β → skeleton.poweredSum P.output β () ≠ ⊤) ∧
      skeleton.poweredSum P.output 0 () = ⊤ ∧
      ¬ ∃ μ : ProbabilityMeasure (skeleton.Derivation ()),
        ∀ τ τ', (μ : Measure (skeleton.Derivation ())) {τ} =
          (μ : Measure (skeleton.Derivation ())) {τ'} := by
  exact ⟨fun _ hγ =>
      ⟨⟨fun _ => CountFlow.UsedReaches.refl, skeleton_productive, hγ.isActiveCharge ()⟩,
        Skeleton.exists_pricedGrammar_charge_output skeleton_productive hγ
          (law_isProperLaw one_half_pos one_half_lt_one)
          (law_isPositiveLaw one_half_pos one_half_lt_one)
          (law_isSubcriticalLaw one_half_pos one_half_lt_one)⟩,
    SelfLoopTiltOrderWitness.poweredSum_zero_eq_top⟩

/-- **E-II-38(c)** (II.38(c)). Hence at every positive charge `Q_β`
is the pricing of `G` at exactly one share vector `m_β = χ_γ⁻¹(Q_β)` (I.21): an operation on shares
defined through the chart; `β = 1` is the base; `β → ∞` concentrates on the most probable
derivations (the set of derivations above any probability is finite, II.18(a)); `β ↓ β*` approaches
the abscissa of convergence (`isSubcriticalLaw_escortRows_of_discoveryExponent_lt`); the community's
square-root sampling is `β = 1/2`, admissible exactly when `β* < 1/2`.

Reading: `Q`, `s`, preconditioning as in `prob_escortRows_eq_rpow_div_poweredSum`; `χ_γ⁻¹` is the
library law-keeping share vector `lawShares γ` (= `chartInv γ`), "the pricing of `G` at `m`" is
`chart γ m`; "`β = 1` is the base" is `Q_1 = Q`, and at a priced grammar `P` with law `Q` the share
vector at `β = 1` is `P.shares` at `P.charge`; "concentrates on the most probable derivations" is:
the derivations of greatest probability form a nonempty finite set `M`, every other derivation is
strictly less probable, and the escort mass of `M` tends to `1` as `β → ∞`; "`β = 1/2` admissible"
is: at a positive charge some share vector prices to `Q_{1/2}`. What is set in the grammar is the
share vector; the rows `Q_β` only name the law it prices to. -/
theorem existsUnique_shareVector_chart_eq_escortRows {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (hprod : G.Productive) (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (s : V)
    (hpre : G.IsPreconditioned s) :
    (∀ β : ℝ, G.discoveryExponent Q s < β → ∀ γ : G.ProdFun, G.IsPositiveCharge γ →
      G.IsShareVector (G.lawShares γ (escortRows G Q β)) ∧
      G.chart γ (G.lawShares γ (escortRows G Q β)) = escortRows G Q β ∧
      ∀ m : G.ProdFun, G.IsShareVector m → G.chart γ m = escortRows G Q β →
        m = G.lawShares γ (escortRows G Q β)) ∧
    escortRows G Q 1 = Q ∧
    (∀ P : G.PricedGrammar, P.output = Q → G.lawShares P.charge (escortRows G Q 1) = P.shares) ∧
    (∃ M : Finset (G.Derivation s), M.Nonempty ∧
      (∀ τ ∈ M, ∀ τ' : G.Derivation s, τ'.prob Q ≤ τ.prob Q) ∧
      (∀ τ : G.Derivation s, τ ∉ M → ∃ τ' : G.Derivation s, τ.prob Q < τ'.prob Q) ∧
      Tendsto (fun β : ℝ => ∑ τ ∈ M, τ.prob (escortRows G Q β)) atTop (𝓝 1)) ∧
    ∀ γ : G.ProdFun, G.IsPositiveCharge γ →
      ((∃ m : G.ProdFun, G.IsShareVector m ∧ G.chart γ m = escortRows G Q (1 / 2)) ↔
        G.discoveryExponent Q s < 1 / 2) := by
  exact ⟨fun β hβ γ hγ => lawShares_escortRows G hprod hQ hpre hβ hγ,
      escortRows_one hQ,
      fun P hP => lawShares_charge_escortRows_one G hprod hQ P hP,
      exists_mostProbable_tendsto_escortRows hprod hQ hpre, fun γ hγ =>
      exists_chart_eq_escortRows_half_iff hprod hQ hpre hγ⟩

/-- **E-II-38(d), witness** (II.38(d)). `Q_β` is
not the row `P(p|R)^β / Σ_q P(q|R)^β` (each row raised to the power and renormalised on its own):
on `s → ⟨s⟩ | e` at `P(stay) = q`, `Y_β(s) = (1 − q)^β / (1 − q^β)` and `Q_β(stay) = q^β`, against
the row-wise renormalised power `q^β / (q^β + (1 − q)^β)`; at `q = 1/2`, `β = 2`: `1/4` against
`1/2`. A witness grammar.

Reading: the skeleton is `stayGrammar` (one rule, the stay `true`, the exit `false`) and the law
`P(stay) = q` is `stayGrammarLaw q`, `0 < q < 1`; at every positive charge a priced grammar
with that law exists; the two closed forms are stated at every `β > 0` (`β* = 0` here); the
row-wise renormalised power is written out on the row. The row-wise power appears only for this
comparison. -/
theorem witness_stayGrammar_escortRows_ne_rowwise (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ γ : stayGrammar.ProdFun, stayGrammar.IsPositiveCharge γ →
      ∃ P : stayGrammar.PricedGrammar, P.charge = γ ∧ P.output = stayGrammarLaw q) ∧
    (∀ β : ℝ, 0 < β →
      stayGrammar.poweredSum (stayGrammarLaw q) β () =
          ENNReal.ofReal ((1 - q) ^ β / (1 - q ^ β)) ∧
        escortRows stayGrammar (stayGrammarLaw q) β () true = q ^ β) ∧
    escortRows stayGrammar (stayGrammarLaw (1 / 2)) 2 () true = 1 / 4 ∧
    stayGrammarLaw (1 / 2) () true ^ (2 : ℝ) /
        ∑ p : Bool, stayGrammarLaw (1 / 2) () p ^ (2 : ℝ) = 1 / 2 ∧
    escortRows stayGrammar (stayGrammarLaw (1 / 2)) 2 () true ≠
      stayGrammarLaw (1 / 2) () true ^ (2 : ℝ) /
        ∑ p : Bool, stayGrammarLaw (1 / 2) () p ^ (2 : ℝ) := by
  exact RigidSelfLoopWitness.escort_not_rowwise_witness q hq0 hq1

/-- **E-II-55(b), the escort** (II.55(b): the chart reading of II.38(c), its route through I.35,
with II.11(a), I.D21). For every `β > β*`, `Q_β` is the named law of the weights `P(p|R)^β`, with
normaliser `Y_β`; the weights are strictly positive and, `Q_β` being subcritical (II.38(b)), its
size-weighted total is finite from every rule (I.35(c)), so `m_β` is I.35(b) at those weights.

Reading: `Q`, `s`, preconditioning as in `prob_escortRows_eq_rpow_div_poweredSum`; the weights are
`fun R p => Q R p ^ β` (real power), the named law `G.namedRows` of them; "normaliser `Y_β`" is
`Z(R) = G.poweredSum Q β R` at every rule (both in `[0, ∞]`); the size-weighted total is
`NamedLaw.sizeTotal`. The abscissa of convergence `β*` and its reading at `β = 1/2` are II.38's own
(`isSubcriticalLaw_escortRows_of_discoveryExponent_lt`,
`existsUnique_shareVector_chart_eq_escortRows`). -/
theorem escortLaw_door {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hprod : G.Productive) (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (s : V)
    (hpre : G.IsPreconditioned s) :
    ∀ β : ℝ, G.discoveryExponent Q s < β →
      (∀ R (p : G.Production R), 0 < Q R p ^ β) ∧
      (∀ R, NamedLaw.treeTotal (G := G) (fun R p => Q R p ^ β) R = G.poweredSum Q β R) ∧
      escortRows G Q β = G.namedRows (fun R p => Q R p ^ β) ∧
      ∀ R, NamedLaw.sizeTotal (G := G) (fun R p => Q R p ^ β) R ≠ ⊤ := by
  exact NamedLaw.escortLaw_door hprod Q hQ s hpre

open RampBaseUniformWitness OneRuleTwoTerminalsWitness in
/-- **E-II-38(d), witness: the two can agree** (II.38(d)). On `S → a | b`, admissible at every
positive charge, at every proper strictly positive law (it is subcritical and priced) and every
order `β`, the escort rows are the powered entries renormalised over the rule.

Reading: the skeleton is `twoWordSkeleton` (one rule, two productions, no reference). -/
theorem witness_twoWord_escortRows_eq_rowwise :
    (∀ γ : twoWordSkeleton.ProdFun, twoWordSkeleton.IsPositiveCharge γ →
      twoWordSkeleton.IsAdmissibleGrammar () γ) ∧
    ∀ Q : twoWordSkeleton.ProdFun, twoWordSkeleton.IsProperLaw Q →
      twoWordSkeleton.IsPositiveLaw Q →
      twoWordSkeleton.IsSubcriticalLaw Q ∧
      (∀ γ : twoWordSkeleton.ProdFun, twoWordSkeleton.IsPositiveCharge γ →
        ∃ P : twoWordSkeleton.PricedGrammar, P.charge = γ ∧ P.output = Q) ∧
      ∀ (β : ℝ) (p : twoWordSkeleton.Production ()),
        escortRows twoWordSkeleton Q β () p = Q () p ^ β / ∑ q, Q () q ^ β := by
  exact ⟨fun _ hγ =>
      ⟨fun _ => CountFlow.UsedReaches.refl, twoWordSkeleton_productive, hγ.isActiveCharge ()⟩,
    fun _ hQp hQ =>
      ⟨OneRuleTwoTerminalsWitness.isSubcriticalLaw_of_nonneg hQp.1,
        fun _ hγ => Skeleton.exists_pricedGrammar_charge_output twoWordSkeleton_productive hγ
          hQp hQ (OneRuleTwoTerminalsWitness.isSubcriticalLaw_of_nonneg hQp.1),
        fun β p => escortRows_eq_rowwise hQ β p⟩⟩

/-- **E-II-38(e)** (II.38(e); the admission certificate). At every priced
grammar (and every cut law) with law `P` and start `s`, at every order `β ≥ 0`: if for some
margin `x > 1` and some `b ≥ 0` on the rules the tree operator of the weights `x·P(p|R)^β` — or
of any table above them, so an upward rounding of the powers suffices — maps `b` below itself,
`T_{x·P^β}(b) ≤ b` (a one-epoch check), then `Y_β(s) ≤ b(s)`, the escort at `β` is proper,
strictly positive and subcritical, at every positive charge exactly one share vector prices to
it, and when `β > 0`, `β > β*`.

Reading: `Q` ranges over `IsDrawnRows` (as `prob_escortRows_eq_rpow_div_poweredSum`); the table
"above the weights" is a real table `w` with `x·Q(p|R)^β ≤ w(p|R)` at every production (the weights
themselves are one such table); the tree operator is the library `DerivationLaw.weightedTreeOp`;
`Y_β = G.poweredSum Q β`, and the bound is stated at every rule (wider than `Y_β(s) ≤ b(s)`: the
supersolution holds at every rule); the escort rows are `escortRows G Q β`; "exactly one share
vector" is read as in `existsUnique_shareVector_chart_eq_escortRows` through the law-keeping share
vector `lawShares γ`; `β* = G.discoveryExponent Q s`. No preconditioning is assumed (wider than
`prob_escortRows_eq_rpow_div_poweredSum`): the certificate is read at every rule, so it bounds `Y_β`
on the whole skeleton; the converse needs it (`exists_escort_certificate`). The certificate admits
an order; what is set in the grammar is the share vector. -/
theorem escort_certificate {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hprod : G.Productive) (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (s : V)
    (β : ℝ) (hβ : 0 ≤ β) (x : ℝ) (hx : 1 < x) (w : G.ProdFun)
    (hw : ∀ R (p : G.Production R), x * Q R p ^ β ≤ w R p) (b : V → ℝ) (hb : ∀ S, 0 ≤ b S)
    (hTb : ∀ R, DerivationLaw.weightedTreeOp G w b R ≤ b R) :
    (∀ R, G.poweredSum Q β R ≤ ENNReal.ofReal (b R)) ∧
    G.IsProperLaw (escortRows G Q β) ∧ G.IsPositiveLaw (escortRows G Q β) ∧
    G.IsSubcriticalLaw (escortRows G Q β) ∧
    (∀ γ : G.ProdFun, G.IsPositiveCharge γ →
      G.IsShareVector (G.lawShares γ (escortRows G Q β)) ∧
      G.chart γ (G.lawShares γ (escortRows G Q β)) = escortRows G Q β ∧
      ∀ m : G.ProdFun, G.IsShareVector m → G.chart γ m = escortRows G Q β →
        m = G.lawShares γ (escortRows G Q β)) ∧
    (0 < β → G.discoveryExponent Q s < β) := by
  exact Skeleton.escort_certificate G hprod Q hQ s β hβ x hx w hw b hb hTb

/-- **E-II-38(e), converse** (II.38(e)). For every `β > β*` a certificate
exists: some margin `x > 1` and some `b ≥ 0` on the rules with `T_{x·P^β}(b) ≤ b`. A proposed
order is therefore admitted by a certificate and refused at (b)'s abscissa of convergence
(`isSubcriticalLaw_escortRows_of_discoveryExponent_lt`).

Reading: `Q`, `s`, preconditioning as in `prob_escortRows_eq_rpow_div_poweredSum` (needed here: off
the reach of `s` the powered sum may be infinite, and the certificate is read at every rule); the
certificate is produced at the weights `x·Q^β` themselves (the table form of `escort_certificate`
follows with `w` the weights); the tree operator is `DerivationLaw.weightedTreeOp`. -/
theorem exists_escort_certificate {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hprod : G.Productive) (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (s : V)
    (hpre : G.IsPreconditioned s) :
    ∀ β : ℝ, G.discoveryExponent Q s < β →
      ∃ x : ℝ, 1 < x ∧ ∃ b : V → ℝ, (∀ S, 0 ≤ b S) ∧
        ∀ R, DerivationLaw.weightedTreeOp G (fun T p => x * Q T p ^ β) b R ≤ b R := by
  exact Skeleton.exists_escort_certificate G hprod Q hQ s hpre

/-- **E-II-38(e), the square root** (II.38(e) with II.38(c)). The
square-root sampler (`β = 1/2`) is admitted iff a certificate exists at `β = 1/2`: a certificate
(margin `x > 1`, a table `w ≥ x·P^{1/2}`, `b ≥ 0` with `T_w(b) ≤ b`) exists exactly when
`β* < 1/2`, and exactly when, at any positive charge, some share vector prices to `Q_{1/2}`.

Reading: `Q`, `s`, preconditioning as in `prob_escortRows_eq_rpow_div_poweredSum`; the certificate
is that of `escort_certificate` (the table form, which contains the weights themselves); "admitted"
is read as in `existsUnique_shareVector_chart_eq_escortRows`'s last clause: at the positive charge
`γ` some share vector `m` has `chart γ m = Q_{1/2}`. -/
theorem escort_certificate_half_iff {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hprod : G.Productive) (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (s : V)
    (hpre : G.IsPreconditioned s) :
    ((∃ x : ℝ, 1 < x ∧ ∃ w : G.ProdFun, (∀ R (p : G.Production R), x * Q R p ^ (1 / 2 : ℝ) ≤ w R p)
        ∧
        ∃ b : V → ℝ, (∀ S, 0 ≤ b S) ∧ ∀ R, DerivationLaw.weightedTreeOp G w b R ≤ b R) ↔
      G.discoveryExponent Q s < 1 / 2) ∧
    ∀ γ : G.ProdFun, G.IsPositiveCharge γ →
      ((∃ m : G.ProdFun, G.IsShareVector m ∧ G.chart γ m = escortRows G Q (1 / 2)) ↔
        ∃ x : ℝ, 1 < x ∧ ∃ w : G.ProdFun,
          (∀ R (p : G.Production R), x * Q R p ^ (1 / 2 : ℝ) ≤ w R p) ∧
          ∃ b : V → ℝ, (∀ S, 0 ≤ b S) ∧ ∀ R, DerivationLaw.weightedTreeOp G w b R ≤ b R) := by
  exact Skeleton.escort_certificate_half_iff G hprod Q hQ s hpre

/-- **E-II-38(e), witness: the margin cannot be dropped** (II.38(e)). A plain
supersolution (margin `x = 1`) can exist at the abscissa of convergence, where the escort is
critical: on `A → ⟨A⟩⟨A⟩ | a` at the law `P = ((2 − √3)/4, (2 + √3)/4)` (so `P(stay)·P(exit) =
1/16`), the discovery exponent is `β* = 1/2`; at `β = 1/2` the powered sum is finite and the weights
`P^{1/2}` have a nonnegative supersolution `T_{P^{1/2}}(b) ≤ b`, yet the escort is the critical law
`(1/2, 1/2)`: not subcritical, and no share vector at any positive charge prices to it. A witness
grammar (I.35's witness `R → ⟨R⟩⟨R⟩ | ε` at `(1/2, 1/2)` read as an escort).

Reading: the skeleton is the library `DiversityDivergence.doubleStayExitGraph` (one rule `0`,
production `0` the stay with two occurrences of `A`, production `1` the exit); the law is written
as the literal row; "the law of a priced grammar" is `IsDrawnRows`; the tree operator is
`DerivationLaw.weightedTreeOp` at the scalar one; "refused" is: no share vector `m` at a positive
charge `γ` has `chart γ m` equal to the escort. -/
theorem witness_doubleStayExitGraph_escortRows_critical :
    IsDrawnRows DiversityDivergence.doubleStayExitGraph
        (fun _ p => if p = 0 then (2 - Real.sqrt 3) / 4 else (2 + Real.sqrt 3) / 4) ∧
    DiversityDivergence.doubleStayExitGraph.discoveryExponent
        (fun _ p => if p = 0 then (2 - Real.sqrt 3) / 4 else (2 + Real.sqrt 3) / 4) 0 = 1 / 2 ∧
    DiversityDivergence.doubleStayExitGraph.poweredSum
        (fun _ p => if p = 0 then (2 - Real.sqrt 3) / 4 else (2 + Real.sqrt 3) / 4)
        (1 / 2) 0 ≠ ⊤ ∧
    (∃ b : Fin 1 → ℝ, (∀ S, 0 ≤ b S) ∧ ∀ R,
      DerivationLaw.weightedTreeOp DiversityDivergence.doubleStayExitGraph
        (fun _ p => (if p = 0 then (2 - Real.sqrt 3) / 4 else (2 + Real.sqrt 3) / 4) ^ (1 / 2 : ℝ))
        b R ≤ b R) ∧
    escortRows DiversityDivergence.doubleStayExitGraph
        (fun _ p => if p = 0 then (2 - Real.sqrt 3) / 4 else (2 + Real.sqrt 3) / 4) (1 / 2) =
      (fun _ _ => 1 / 2) ∧
    ¬ DiversityDivergence.doubleStayExitGraph.IsSubcriticalLaw
        (escortRows DiversityDivergence.doubleStayExitGraph
          (fun _ p => if p = 0 then (2 - Real.sqrt 3) / 4 else (2 + Real.sqrt 3) / 4) (1 / 2)) ∧
    ∀ γ m : DiversityDivergence.doubleStayExitGraph.ProdFun,
      DiversityDivergence.doubleStayExitGraph.IsPositiveCharge γ →
      DiversityDivergence.doubleStayExitGraph.IsShareVector m →
      DiversityDivergence.doubleStayExitGraph.chart γ m ≠
        escortRows DiversityDivergence.doubleStayExitGraph
          (fun _ p => if p = 0 then (2 - Real.sqrt 3) / 4 else (2 + Real.sqrt 3) / 4) (1 / 2) := by
  exact EscortMarginWitness.escort_margin_witness

/-- **E-II-38(e), witness: `β > 0` cannot be dropped** (II.38(e)). On an
acyclic reach `β* = 0`, and `β = 0` admits a certificate: so a certificate at `β = 0` does not
certify `β > β*`. Stated for every grammar with an acyclic reach (every acyclic grammar is a
witness; a grammar with one rule and one terminal production is the smallest).

Reading: `Q`, `s`, preconditioning as in `prob_escortRows_eq_rpow_div_poweredSum` (needed: the
certificate is read at every rule, and off the reach a cyclic component would make `Y_0` infinite);
"an acyclic reach" is `Condensation.IsAcyclicBelow G s`; the certificate at `β = 0` is produced at
the weights `x·Q^0` themselves. Widened: productivity is not assumed. -/
theorem escort_certificate_order_zero {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (s : V)
    (hpre : G.IsPreconditioned s) (hacyc : Condensation.IsAcyclicBelow G s) :
    G.discoveryExponent Q s = 0 ∧
    ∃ x : ℝ, 1 < x ∧ ∃ b : V → ℝ, (∀ S, 0 ≤ b S) ∧
      ∀ R, DerivationLaw.weightedTreeOp G (fun T p => x * Q T p ^ (0 : ℝ)) b R ≤ b R := by
  exact Skeleton.escort_certificate_order_zero G Q hQ s hpre hacyc

/-! ### II.39 — the geometric mixture of two pricings -/

/-- **E-II-39(a)** (II.39(a) and II.D21; the geometric mixture is context-free). At every two
strictly positive pricing outputs `P`, `Q` on one skeleton (any charges of any families, any share
vectors, the cut laws of cut pricings included), every start `s` and every order `α ∈ [0, 1]`:
`0 < Z^{(α)}(R) ≤ 1` at every rule, reachable from `s` or not; the rows `Q_α` are proper and
strictly positive at every rule; they are the named-law reading (I.D16) of the mixture weights
`ω_α`; `μ_α` is a law on `Der(s)` and the law the rows generate from `s` is `μ_α`:
`Π_{u∈τ} Q_α(p_u|R_u) = P(τ)^α Q(τ)^{1−α} / Z^{(α)}(s)` at every `τ ∈ Der(s)`. The mask case is
`prob_geometricMixtureRows_eq_geometricMixtureLaw_mask`.

Reading: `P`, `Q` range over `IsDrawnRows` (strictly positive); `Z^{(α)} = twoLawPoweredSum P Q α`,
`ω_α = geometricMixtureWeights`, `μ_α = geometricMixtureLaw`, `Q_α = geometricMixtureRows`;
"proper" is: the row of every rule sums to one; the
named-law reading is the library `namedRows` of `ω_α`, stated at every rule;
"`μ_α` is a law" is `HasSum … 1`; "the law they generate" is the product of the rows along `τ`
(`Derivation.prob`), the identity of (a). -/
theorem prob_geometricMixtureRows_eq_geometricMixtureLaw {V : Type*} [Fintype V] [DecidableEq V] (G
    : Skeleton V)
    (P Q : G.ProdFun) (hP : IsDrawnRows G P)
    (hQ : IsDrawnRows G Q) (s : V) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∀ R : V,
      0 < G.twoLawPoweredSum P Q α R ∧ G.twoLawPoweredSum P Q α R ≤ 1) ∧
    (∀ R : V, ∑ p : G.Production R, geometricMixtureRows G P Q α R p = 1 ∧
      ∀ p : G.Production R, 0 < geometricMixtureRows G P Q α R p) ∧
    G.namedRows (geometricMixtureWeights G P Q α) = geometricMixtureRows G P Q α ∧
    HasSum (geometricMixtureLaw G P Q α s) 1 ∧
    ∀ τ : G.Derivation s,
      τ.prob (geometricMixtureRows G P Q α) = geometricMixtureLaw G P Q α s τ := by
  exact ⟨fun R => ⟨twoLawPoweredSum_pos_of_isDrawnRows hP hQ α R,
      twoLawPoweredSum_le_one_of_isDrawnRows hP hQ hα R⟩, fun R =>
      ⟨sum_geometricMixtureRows_of_isDrawnRows hP hQ hα R, fun p =>
      geometricMixtureRows_pos_of_isDrawnRows hP hQ hα R p⟩,
      namedRows_geometricMixtureWeights_of_isDrawnRows hP hQ α,
      hasSum_geometricMixtureLaw_of_isDrawnRows hP hQ hα s, fun τ =>
      prob_geometricMixtureRows_of_isDrawnRows hP hQ hα s τ⟩

/-- **E-II-39(a), the mask case** (II.39(a) with II.D14's mask case and II.D21). On one
skeleton, let `P` be the pricing output of an admissible mask read from
`s` (I.23(b); rows with zeros on the masked productions, a proper subcritical law on the same
skeleton) and `Q` a strictly positive pricing output, at an order `α ∈ (0, 1]`. Then
`0 < Z^{(α)}(R) ≤ 1` at every rule, reached from `s` through productions `P` uses or not; the rows
`Q_α` are proper at every rule and strictly positive on the productions `P` uses; they are the
named law of `ω_α`; `μ_α` is a law on `Der(s)` and the rows generate it from
`s`: `Π_{u∈τ} Q_α(p_u|R_u) = P(τ)^α Q(τ)^{1−α} / Z^{(α)}(s)` at every `τ ∈ Der(s)` (both sides
`0` at a derivation `P` does not reach).

Reading: `P` is `IsMaskPricingRows G s P`, `Q` is `IsDrawnRows`; "the productions `P` uses" is
those `p` with `P(p|R) > 0`; other readings as
`prob_geometricMixtureRows_eq_geometricMixtureLaw`. -/
theorem prob_geometricMixtureRows_eq_geometricMixtureLaw_mask {V : Type*} [Fintype V] [DecidableEq
    V] (G : Skeleton V)
    (s : V) (P Q : G.ProdFun)
    (hP : IsMaskPricingRows G s P) (hQ : IsDrawnRows G Q) (α : ℝ)
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    (∀ R : V,
      0 < G.twoLawPoweredSum P Q α R ∧ G.twoLawPoweredSum P Q α R ≤ 1) ∧
    (∀ R : V,
      ∑ p : G.Production R, geometricMixtureRows G P Q α R p = 1 ∧
      ∀ p : G.Production R, 0 < P R p → 0 < geometricMixtureRows G P Q α R p) ∧
    G.namedRows (geometricMixtureWeights G P Q α) = geometricMixtureRows G P Q α ∧
    HasSum (geometricMixtureLaw G P Q α s) 1 ∧
    ∀ τ : G.Derivation s,
      τ.prob (geometricMixtureRows G P Q α) = geometricMixtureLaw G P Q α s τ := by
  exact ⟨fun R => ⟨twoLawPoweredSum_pos_of_maskPricingRows hP hQ α R,
      twoLawPoweredSum_le_one_of_maskPricingRows hP hQ hα R⟩, fun R =>
      ⟨sum_geometricMixtureRows_of_maskPricingRows hP hQ hα R, fun p hp =>
      geometricMixtureRows_pos_of_maskPricingRows hP hQ hα R p hp⟩,
      namedRows_geometricMixtureWeights_of_maskPricingRows hP hQ α,
      hasSum_geometricMixtureLaw_of_maskPricingRows hP hQ hα, fun τ =>
      prob_geometricMixtureRows_of_maskPricingRows hP hQ hα τ⟩

/-- **E-II-39(b)** (II.39(b); the geometric mixture is subcritical). At every
two pricing outputs `P`, `Q` on one skeleton (`Q` strictly positive; `P` strictly
positive at `α ∈ [0, 1]`, or the pricing output of an admissible mask read from `s` at
`α ∈ (0, 1]`), every start `s`: `P(τ)^α Q(τ)^{1−α} ≤ α P(τ) + (1−α) Q(τ)` at every derivation (the
weighted mean inequality), so the expected size under `μ_α` is at most
`(α 𝔼_P|τ| + (1−α) 𝔼_Q|τ|) / Z^{(α)}(s)`, finite (II.3), and `Q_α` is subcritical (I.20(a)).

Reading: `P` is `IsDrawnRows` or `IsMaskPricingRows G s P`, the order range following the case
(II.D21); `|τ| = DerivationLaw.nodeCount τ`; "`𝔼_P|τ|` finite" is summability of
`P(τ)|τ|` over `Der(s)`, and likewise for `Q` and for `μ_α` (`geometricMixtureLaw`); the
expectations are the corresponding `tsum`s; "subcritical" is `IsSubcriticalLaw` of the rows
`geometricMixtureRows` on the whole skeleton. -/
theorem isSubcriticalLaw_geometricMixtureRows_geom_mean_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V)
    (s : V) (P Q : G.ProdFun)
    (hQ : IsDrawnRows G Q) (α : ℝ)
    (hPα : (IsDrawnRows G P ∧ α ∈ Set.Icc (0 : ℝ) 1) ∨
      (IsMaskPricingRows G s P ∧ α ∈ Set.Ioc (0 : ℝ) 1)) :
    (∀ τ : G.Derivation s,
      τ.prob P ^ α * τ.prob Q ^ (1 - α) ≤ α * τ.prob P + (1 - α) * τ.prob Q) ∧
    Summable (fun τ : G.Derivation s => τ.prob P * (DerivationLaw.nodeCount τ : ℝ)) ∧
    Summable (fun τ : G.Derivation s => τ.prob Q * (DerivationLaw.nodeCount τ : ℝ)) ∧
    Summable (fun τ : G.Derivation s =>
      geometricMixtureLaw G P Q α s τ * (DerivationLaw.nodeCount τ : ℝ)) ∧
    ∑' τ : G.Derivation s,
        geometricMixtureLaw G P Q α s τ * (DerivationLaw.nodeCount τ : ℝ) ≤
      (α * ∑' τ : G.Derivation s, τ.prob P * (DerivationLaw.nodeCount τ : ℝ) +
        (1 - α) * ∑' τ : G.Derivation s, τ.prob Q * (DerivationLaw.nodeCount τ : ℝ)) /
        (G.twoLawPoweredSum P Q α s).toReal ∧
    G.IsSubcriticalLaw (geometricMixtureRows G P Q α) := by
  exact ⟨geom_mean_le_of_drawn_or_mask hPα hQ,
      summable_nodeCount_left_of_drawn_or_mask
      hPα hQ, summable_nodeCount_right_of_drawn_or_mask hPα hQ,
      summable_nodeCount_geometricMixtureLaw_of_drawn_or_mask hPα hQ,
      tsum_nodeCount_geometricMixtureLaw_le_of_drawn_or_mask hPα hQ,
      isSubcriticalLaw_geometricMixtureRows_of_drawn_or_mask hPα hQ⟩

/-- **E-II-39(c)** (II.39(c); a chart-defined share vector). At every two
strictly positive pricing outputs `P`, `Q` on one productive skeleton and every
order `α ∈ [0, 1]`: at every positive charge `γ` the mixture is the pricing at exactly one share
vector `m_α := χ_γ^{-1}(Q_α)` (I.21), and at every positive charge of the cut skeleton it is the
pricing of the cut at exactly one share vector (I.22) — an operation on shares defined through the
chart. `α = 1` returns the shares of `P`'s law at `γ`; `α = 0` those of `Q`'s. The mask case is
`lawShares_geometricMixtureRows_on_supportMask`.

Reading: `P`, `Q` range over `IsDrawnRows`; `χ_γ^{-1}` is the library law-keeping share vector
`lawShares γ` (= `chartInv γ`), "the pricing at `m`" is `chart γ m`; the cut skeleton is
`Condensation.cutGraph G`, whose productions are those of `G`, so the rows `Q_α` are read on it as
they stand (as `bijOn_chart_cutGraph_and_realRadius`); "returns the shares of `P`'s law" is
`lawShares γ Q_1 = lawShares γ P` at every positive charge (and likewise `Q_0`, `Q`). The rows `Q_α`
do not depend on a start (no start is bound). What is set in the grammar is the share vector; the
rows only name the law it prices to.

Kept, though the proof does not read it: that `γ` is a positive charge, in the clause on the ends
`α = 0` and `α = 1`. The shares of a law are read at a charge, and a charge is positive. -/
theorem existsUnique_shareVector_chart_eq_geometricMixtureRows {V : Type*} [Fintype V] [DecidableEq
    V] (G : Skeleton V)
    (hprod : G.Productive) (P Q : G.ProdFun) (hP : IsDrawnRows G P)
    (hQ : IsDrawnRows G Q) :
    (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ γ : G.ProdFun, G.IsPositiveCharge γ →
      G.IsShareVector (G.lawShares γ (geometricMixtureRows G P Q α)) ∧
      G.chart γ (G.lawShares γ (geometricMixtureRows G P Q α)) = geometricMixtureRows G P Q α ∧
      ∀ m : G.ProdFun, G.IsShareVector m → G.chart γ m = geometricMixtureRows G P Q α →
        m = G.lawShares γ (geometricMixtureRows G P Q α)) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ γcut : (Condensation.cutGraph G).ProdFun,
      (Condensation.cutGraph G).IsPositiveCharge γcut →
      ∃! m : (Condensation.cutGraph G).ProdFun, (Condensation.cutGraph G).IsShareVector m ∧
        (Condensation.cutGraph G).chart γcut m = geometricMixtureRows G P Q α) ∧
    ∀ γ : G.ProdFun, G.IsPositiveCharge γ →
      G.lawShares γ (geometricMixtureRows G P Q 1) = G.lawShares γ P ∧
      G.lawShares γ (geometricMixtureRows G P Q 0) = G.lawShares γ Q := by
  exact ⟨fun α hα γ hγ => geometricMixtureRows_lawShares hprod hP hQ hα hγ, fun α hα γcut
      hγcut => existsUnique_cutGraph_chart_eq_geometricMixtureRows hprod hP hQ hα hγcut,
      fun γ
      _ => ⟨lawShares_geometricMixtureRows_one_of_isDrawnRows hP Q γ,
      lawShares_geometricMixtureRows_zero_of_isDrawnRows hP hQ γ⟩⟩

/-- **E-II-39(c), the mask case** (II.39(c) with I.23, I.27(a)). With `P` the
pricing output of an admissible mask read from `s` and `Q` a strictly positive pricing output, both
on one skeleton, at every order `α ∈ (0, 1]`: the mixture is read on the preconditioned
support of `P` — the productions `P` uses, preconditioned at `s` — and there, at every positive
charge, it is the pricing at exactly one share vector `m_α := χ_γ^{-1}(Q_α)`; `α = 1` returns the
shares of `P`'s law there.

Reading: the preconditioned support of `P` is the restriction along the support of `P` at `s`,
`G.restrictToKept (G.supportMask P) s _` (the start derives within the support of a proper
subcritical law: `NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw`), as in
`prob_geometricMixtureRows_eq_geometricMixtureLaw_mask`, `geometricMixture_mask_door` and
`geometricMixtureRows_safe_of_mem_interior_mask`; a row assignment of `G` is read on it through
`keptProdFun`; its positive charges are those of that skeleton; `χ_γ^{-1}` is `lawShares γ` of
that skeleton; other readings as `existsUnique_shareVector_chart_eq_geometricMixtureRows`.

Kept, though the proof does not read it: that `γ` is a positive charge, in the clause on the end
`α = 1`. The shares of a law are read at a charge, and a charge is positive. -/
theorem lawShares_geometricMixtureRows_on_supportMask {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (s : V) (P Q : G.ProdFun)
    (hP : IsMaskPricingRows G s P) (hQ : IsDrawnRows G Q) :
    (∀ α ∈ Set.Ioc (0 : ℝ) 1,
      ∀ γ : (G.restrictToKept (G.supportMask P) s
        (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
          (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
          s)).ProdFun,
      (G.restrictToKept (G.supportMask P) s
        (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
          (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
          s)).IsPositiveCharge γ →
      (G.restrictToKept (G.supportMask P) s
          (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
            s)).IsShareVector
        ((G.restrictToKept (G.supportMask P) s
          (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
            s)).lawShares γ
          (G.keptProdFun (G.supportMask P) s
            (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
              (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
            (geometricMixtureRows G P Q α))) ∧
      (G.restrictToKept (G.supportMask P) s
          (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
            s)).chart γ
        ((G.restrictToKept (G.supportMask P) s
          (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
            s)).lawShares γ
          (G.keptProdFun (G.supportMask P) s
            (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
              (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
            (geometricMixtureRows G P Q α))) =
        G.keptProdFun (G.supportMask P) s
          (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
          (geometricMixtureRows G P Q α) ∧
      ∀ m : (G.restrictToKept (G.supportMask P) s
          (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
            s)).ProdFun,
        (G.restrictToKept (G.supportMask P) s
          (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
            s)).IsShareVector m →
        (G.restrictToKept (G.supportMask P) s
            (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
              (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
              s)).chart γ m =
          G.keptProdFun (G.supportMask P) s
            (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
              (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
            (geometricMixtureRows G P Q α) →
        m = (G.restrictToKept (G.supportMask P) s
            (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
              (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
              s)).lawShares γ
          (G.keptProdFun (G.supportMask P) s
            (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
              (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
            (geometricMixtureRows G P Q α))) ∧
    ∀ γ : (G.restrictToKept (G.supportMask P) s
        (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
          (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
          s)).ProdFun,
      (G.restrictToKept (G.supportMask P) s
        (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
          (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
          s)).IsPositiveCharge γ →
      (G.restrictToKept (G.supportMask P) s
          (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
            s)).lawShares γ
          (G.keptProdFun (G.supportMask P) s
            (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
              (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
            (geometricMixtureRows G P Q 1)) =
        (G.restrictToKept (G.supportMask P) s
          (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
            s)).lawShares γ
          (G.keptProdFun (G.supportMask P) s
            (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
              (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
            P) := by
  exact ⟨(Skeleton.geometricMixtureRows_keptSupport_lawShares s
      (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) hQ).1,
    fun γ _ => (Skeleton.geometricMixtureRows_keptSupport_lawShares s
      (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) hQ).2 γ⟩

open RampBaseUniformWitness OneRuleTwoTerminalsWitness in
/-- **E-II-39(c), witness: a mask mixture that no share vector of the whole grammar prices**
(II.39(c)). On `S → a | b`, admissible at every positive charge, let `P = (1, 0)`: it is the
pricing output of an admissible mask. At every strictly positive pricing output `Q` and every real
order `α` the mixture is `P` itself, and it is the pricing output of no positive charge and no share
vector.

Reading: the skeleton is `twoWordSkeleton`, `a` the production `true`; `P` is any row with these
two entries; the mask is `IsMaskPricingRows`, `Q` ranges over `IsDrawnRows`. -/
theorem witness_twoWord_geometricMixtureRows_face :
    (∀ γ : twoWordSkeleton.ProdFun, twoWordSkeleton.IsPositiveCharge γ →
      twoWordSkeleton.IsAdmissibleGrammar () γ) ∧
    ∀ P : twoWordSkeleton.ProdFun, (∀ p : Bool, P () p = if p = true then 1 else 0) →
      IsMaskPricingRows twoWordSkeleton () P ∧
      ∀ Q : twoWordSkeleton.ProdFun, IsDrawnRows twoWordSkeleton Q →
        ∀ α : ℝ,
          geometricMixtureRows twoWordSkeleton P Q α = P ∧
          ∀ γ m : twoWordSkeleton.ProdFun, twoWordSkeleton.IsPositiveCharge γ →
            twoWordSkeleton.IsShareVector m →
              geometricMixtureRows twoWordSkeleton P Q α ≠ twoWordSkeleton.chart γ m := by
  exact ⟨fun _ hγ =>
      ⟨fun _ => CountFlow.UsedReaches.refl, twoWordSkeleton_productive, hγ.isActiveCharge ()⟩,
    fun _ hP => ⟨isMaskPricingFrom_single_production hP,
      fun _ hQ _ => geometricMixtureRows_face hP (Skeleton.isPositiveLaw_of_isDrawnRows hQ)⟩⟩

/-- **E-II-39(d), witness** (II.39(d)).
`Q_α` is not `ω_α(p) / Σ_{q∈R} ω_α(q)` (each row mixed and renormalised on its own): on
`s → ⟨s⟩ | e` with stay outputs `P(stay) = p`, `Q(stay) = q`, `Q_α(stay) = p^α q^{1−α}` and
`Z^{(α)}(s) = (1−p)^α (1−q)^{1−α} / (1 − p^α q^{1−α})`, against the row-wise
`p^α q^{1−α} / (p^α q^{1−α} + (1−p)^α (1−q)^{1−α})`; at `p = 1/5`, `q = 4/5`, `α = 1/2`:
`Z^{(1/2)}(s) = 2/3`, `Q_{1/2}(stay) = 2/5` against `1/2`, and at the unit charge
`m_{1/2} = (32/25, 18/25)`. A witness grammar.

Reading: the skeleton is `stayGrammar` (one rule, the stay `true`, the exit `false`); the laws
`P(stay) = p`, `Q(stay) = q` are `stayGrammarLaw p`, `stayGrammarLaw q`, `0 < p, q < 1`, each
the output of a priced grammar at every positive charge; the closed forms are stated at every
`α ∈ [0, 1]`; the row-wise mean is the mixture weights `geometricMixtureWeights` of the row
divided by their sum over the row, and `Q_{1/2}(stay)` differs from it at `p = 1/5`, `q = 4/5`
(`2/5` against `1/2`); `m_{1/2}` is `lawShares unitCharge Q_{1/2}`, listed as `(stay, exit)`. The
row-wise mean appears only for this comparison. -/
theorem witness_stayGrammar_geometricMixture_ne_rowwise (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 :
    0 < q) (hq1 : q < 1) :
    (∀ γ : stayGrammar.ProdFun, stayGrammar.IsPositiveCharge γ →
      (∃ P : stayGrammar.PricedGrammar, P.charge = γ ∧ P.output = stayGrammarLaw p) ∧
      ∃ P : stayGrammar.PricedGrammar, P.charge = γ ∧ P.output = stayGrammarLaw q) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      stayGrammar.twoLawPoweredSum (stayGrammarLaw p) (stayGrammarLaw q) α () =
          ENNReal.ofReal ((1 - p) ^ α * (1 - q) ^ (1 - α) / (1 - p ^ α * q ^ (1 - α))) ∧
        geometricMixtureRows stayGrammar (stayGrammarLaw p) (stayGrammarLaw q) α () true =
          p ^ α * q ^ (1 - α) ∧
        geometricMixtureWeights stayGrammar (stayGrammarLaw p) (stayGrammarLaw q) α ()
              true /
            ∑ b : Bool, geometricMixtureWeights stayGrammar (stayGrammarLaw p)
              (stayGrammarLaw q) α () b =
          p ^ α * q ^ (1 - α) / (p ^ α * q ^ (1 - α) + (1 - p) ^ α * (1 - q) ^ (1 - α))) ∧
    stayGrammar.twoLawPoweredSum (stayGrammarLaw (1 / 5)) (stayGrammarLaw (4 / 5))
        (1 / 2) () = 2 / 3 ∧
    geometricMixtureRows stayGrammar (stayGrammarLaw (1 / 5)) (stayGrammarLaw (4 / 5))
        (1 / 2) () true = 2 / 5 ∧
    geometricMixtureWeights stayGrammar (stayGrammarLaw (1 / 5)) (stayGrammarLaw (4 / 5))
        (1 / 2) () true /
      ∑ b : Bool, geometricMixtureWeights stayGrammar
          (stayGrammarLaw (1 / 5)) (stayGrammarLaw (4 / 5)) (1 / 2) () b = 1 / 2 ∧
    geometricMixtureRows stayGrammar (stayGrammarLaw (1 / 5)) (stayGrammarLaw (4 / 5))
        (1 / 2) () true ≠
      geometricMixtureWeights stayGrammar (stayGrammarLaw (1 / 5)) (stayGrammarLaw (4 / 5))
        (1 / 2) () true /
      ∑ b : Bool, geometricMixtureWeights stayGrammar
          (stayGrammarLaw (1 / 5)) (stayGrammarLaw (4 / 5)) (1 / 2) () b ∧
    stayGrammar.lawShares stayGrammar.unitCharge
        (geometricMixtureRows stayGrammar (stayGrammarLaw (1 / 5)) (stayGrammarLaw (4 / 5))
          (1 / 2)) () true = 32 / 25 ∧
    stayGrammar.lawShares stayGrammar.unitCharge
        (geometricMixtureRows stayGrammar (stayGrammarLaw (1 / 5)) (stayGrammarLaw (4 / 5))
          (1 / 2)) () false = 18 / 25 := by
  exact RigidSelfLoopWitness.geometricMixture_selfLoop_witness p q hp0 hp1 hq0 hq1

/-- **E-II-55(c), the geometric mixture** (II.55(c): the chart reading of II.39(c), its route
through I.35, with II.D21, I.D21; both laws strictly positive). At every two strictly positive
pricing outputs `P`, `Q` on one skeleton and every order `α ∈ [0, 1]`: the mixture weights
`ω_α` are positive on `G`, their tree total is `Z^{(α)}`, `Q_α` is their named law, and (II.39(b))
their size-weighted total is finite, so `m_α` is I.35(b) at `ω_α`. The mask case is
`geometricMixture_mask_door`.

Reading: `P`, `Q` range over `IsDrawnRows`; `ω_α = geometricMixtureWeights G P Q α`, `Z^{(α)} =
twoLawPoweredSum P Q α`, `Q_α = geometricMixtureRows G P Q α`; the size-weighted total is
`NamedLaw.sizeTotal`. The clause reads the size at a start `s` (I.35(d)); the theorem has it from
every rule, which a strictly positive pair gives at once (every rule is a start of II.39(b)). -/
theorem geometricMixture_door {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P Q : G.ProdFun) (hP : IsDrawnRows G P) (hQ : IsDrawnRows G Q) :
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      (∀ R (p : G.Production R), 0 < geometricMixtureWeights G P Q α R p) ∧
      (∀ R, NamedLaw.treeTotal (geometricMixtureWeights G P Q α) R =
        G.twoLawPoweredSum P Q α R) ∧
      G.namedRows (geometricMixtureWeights G P Q α) = geometricMixtureRows G P Q α ∧
      ∀ R, NamedLaw.sizeTotal (geometricMixtureWeights G P Q α) R ≠ ⊤ := by
  exact NamedLaw.geometricMixture_door P Q hP hQ

/-- **E-II-55(d), the geometric mixture, the mask case** (II.55(d): the chart reading of II.39(c),
its route through I.35, with II.D14's mask case, I.23, I.27(a)). With `P` the pricing output of an
admissible mask read from `s` and `Q` a strictly positive pricing output, both on one
skeleton, at every order `α ∈ (0, 1]`: on the preconditioned support of `P` the mixture weights are
positive, their tree total is `Z^{(α)}`, the named law of the weights read there is `Q_α` read
there, and their size-weighted total from `s` is finite (II.39(b), read at `s`, I.35(d)); so `m_α`
is I.35(b) at `ω_α` on that skeleton.

Reading: the preconditioned support of `P` is the restriction along the support of `P` at `s`,
`G.restrictToKept (G.supportMask P) s _` (the start derives within the support of a proper
subcritical law: `NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw`); a weight table or
row assignment of `G` is read on it through `keptProdFun`, its start is `keptStart`; other
readings as `geometricMixture_door`. -/
theorem geometricMixture_mask_door {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (P Q : G.ProdFun)
    (hP : IsMaskPricingRows G s P) (hQ : IsDrawnRows G Q) :
    ∀ α ∈ Set.Ioc (0 : ℝ) 1,
      (∀ R (p : (G.restrictToKept (G.supportMask P) s
          (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
            s)).Production R),
        0 < G.keptProdFun (G.supportMask P) s
          (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
          (geometricMixtureWeights G P Q α) R p) ∧
      (∀ R, NamedLaw.treeTotal (G.keptProdFun (G.supportMask P) s
          (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
          (geometricMixtureWeights G P Q α)) R =
        G.twoLawPoweredSum P Q α R.1) ∧
      (G.restrictToKept (G.supportMask P) s
          (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
            s)).namedRows
          (G.keptProdFun (G.supportMask P) s
            (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
              (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
            (geometricMixtureWeights G P Q α)) =
        G.keptProdFun (G.supportMask P) s
          (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
          (geometricMixtureRows G P Q α) ∧
      NamedLaw.sizeTotal (G.keptProdFun (G.supportMask P) s
          (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
          (geometricMixtureWeights G P Q α))
        (G.keptStart (G.supportMask P) s
          (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)) ≠
          ⊤ := by
  exact NamedLaw.geometricMixture_mask_door s P Q (isProperLaw_of_maskPricingRows hP)
    (isSubcriticalLaw_of_maskPricingRows hP) hQ

/-! ### II.40 — the arithmetic mixture is no grammar below two sibling references -/

/-- **E-II-40(a)** (II.40(a) with II.D18 and II.32; positive sibling dependence). At every two
strictly positive pricing outputs `P`, `Q` on one admissible
skeleton (any charges of any families, any share vectors, the cut laws of cut pricings
included), every start `s` and every `λ ∈ (0, 1)`, let `mix_λ(P, Q) := λP + (1 − λ)Q` be the
arithmetic mixture of the two derivation laws from `s`. Let `p` be a production of a rule reachable
from `s`, with references `i ≠ j` to `S_i` and `S_j` (possibly one rule), such that
`P(·|R) ≠ Q(·|R)` at some rule `R` reachable from `S_i` and at some rule reachable from `S_j`
(possibly the same rule). Then, at the first node applying `p` in pre-order,
`MI_{mix_λ(P, Q)}(p; i, j; f, g) > 0` for `f`, `g` the indicators of some events `E ⊆ Der(S_i)`,
`F ⊆ Der(S_j)`; hence `mix_λ(P, Q)` is the law of no proper assignment on the skeleton — of no share
vector at any charge.

Reading: `P`, `Q` range over `IsDrawnRows` (strictly positive), with their properness as the
typing arguments of the derivation laws; `mix_λ(P, Q)` is the measure
`ofReal λ • G.derivationMeasure P hPp s + ofReal (1 − λ) • G.derivationMeasure Q hQp s` — a law
named by a formula on whole derivations; "reachable from" is `G.reachSet` (the rule itself
counting); a reference is `i : Σ S, Fin (c_p(S))`, its rule `i.1`; "`P(·|R) ≠ Q(·|R)`" is: some
production of `R` gets different values; the selection is the library `G.preorderSelection s p` and
`MI = G.siblingMutualInfo`; the indicator of `E` on the sub-derivation at reference `i` is the
indicator of the image `Sigma.mk i.1 '' E`; "the law of no proper assignment" is: at every proper
row assignment `Q'`, whether subcritical, critical or supercritical, some derivation `τ` has a mass
under `mix_λ(P, Q)` other than `Q'(τ)`, `τ.prob Q'`; every pricing output at every charge and share
vector is among these. II.D2's measure `G.derivationMeasure Q' _ s` has the masses of `Q'` at a
subcritical `Q'` and is the zero measure at every other; `mix_λ(P, Q)` is not the zero measure, so
it differs from that measure too. -/
theorem exists_siblingMutualInfo_mix_pos_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (P Q : G.ProdFun) (hP : IsDrawnRows G P)
    (hQ : IsDrawnRows G Q) (hPp : G.IsProperLaw P) (hQp : G.IsProperLaw Q) (s : V) (lam : ℝ)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (R₀ : V) (hR₀ : R₀ ∈ G.reachSet s) (p : G.Production R₀)
    (i j : Σ S : V, Fin (G.mult R₀ p S)) (hij : i ≠ j)
    (hi : ∃ R ∈ G.reachSet i.1, ∃ q : G.Production R, P R q ≠ Q R q)
    (hj : ∃ R ∈ G.reachSet j.1, ∃ q : G.Production R, P R q ≠ Q R q) :
    (∃ (E : Set (G.Derivation i.1)) (F : Set (G.Derivation j.1)),
      0 < G.siblingMutualInfo
        (ENNReal.ofReal lam • G.derivationMeasure P hPp s +
          ENNReal.ofReal (1 - lam) • G.derivationMeasure Q hQp s)
        (G.preorderSelection s p) p i j
        ((Sigma.mk i.1 '' E).indicator 1) ((Sigma.mk j.1 '' F).indicator 1)) ∧
    ∀ Q' : G.ProdFun, G.IsProperLaw Q' →
      ¬ ∀ τ : G.Derivation s,
        (ENNReal.ofReal lam • G.derivationMeasure P hPp s +
          ENNReal.ofReal (1 - lam) • G.derivationMeasure Q hQp s) {τ} =
            ENNReal.ofReal (τ.prob Q') := by
  exact ⟨Skeleton.exists_siblingMutualInfo_mix_pos P Q hP hQ hPp hQp s lam hlam R₀ hR₀ p
      i j hij hi hj, Skeleton.mixture_not_singleton_eq_prob P Q hP hQ hPp hQp s lam hlam
      R₀ hR₀ p i j hij hi hj⟩

/-- **The shares of the witness of II.40(b)** on the skeleton `s → ⟨R⟩⟨R⟩`, `R → a | a′`
(the library `AnnotatedSiblingWitness.skeleton`: `s = 0`, `R = 1`): share `1` on the one
production of `s`, `(x, 2 − x)` on `(a, a′)`. -/
noncomputable def annotatedSiblingShares (x : ℝ) : AnnotatedSiblingWitness.skeleton.ProdFun :=
  fun R p => if R = 0 then 1 else
    if (((show Fin (![1, 2] R) from p) : ℕ) = 0) then x else 2 - x

/-- **E-II-40(b), witness** (II.40(b); the arithmetic mixture has positive sibling mutual
information). On `s → ⟨R⟩⟨R⟩`, `R → a | a′` at the unit charge, let `P` be the pricing at the
shares `(2/5, 8/5)` at `R` (row `(1/5, 4/5)`) and `Q` at `(8/5, 2/5)` (row `(4/5, 1/5)`), and
`λ = 1/2`. The productions applied at the two children of the root have, under `μ`, the joint law
`μ(a, a) = μ(a′, a′) = 17/50`, `μ(a, a′) = μ(a′, a) = 4/25`, margins `(1/2, 1/2)`, covariance
`9/100 = λ(1 − λ)(4/5 − 1/5)²`, and sibling mutual information
`(17/25) ln(34/25) + (8/25) ln(16/25) = (17 ln 17 + 49 ln 2 − 50 ln 5)/25 ≈ 0.06628` nats, where
every priced grammar on this skeleton has zero (II.32). A witness grammar.

Reading: the skeleton is the library `AnnotatedSiblingWitness.skeleton` with its production
`startProd`, references `ref 0`, `ref 1`, the reading `childProd` (the index of the production
applied at the root of a sub-derivation: `a ↦ 0`, `a′ ↦ 1`) and `child k` (that reading at reference
`k` of the pre-order-first node applying `startProd`, the root); the shares are
`annotatedSiblingShares`, the pricing outputs `chart unitCharge`; `μ` is
`ofReal (1/2) • μ_P + ofReal (1/2) • μ_Q` on the derivations from `s`, the properness of the two
rows being part of the claim; the joint law and the margins are the images of `μ` under the
reference readings, on singletons; the covariance is Mathlib's `covariance`; the sibling mutual
information is stated in closed form, in both stated forms, with the bounds `0.0662 < MI < 0.0663`;
"every priced grammar" is read as every proper row assignment of the skeleton (every pricing output
among them). -/
theorem witness_annotatedSiblingGrammar_siblingMutualInfo_pos :
    AnnotatedSiblingWitness.skeleton.IsShareVector (annotatedSiblingShares (2 / 5)) ∧
    AnnotatedSiblingWitness.skeleton.IsShareVector (annotatedSiblingShares (8 / 5)) ∧
    AnnotatedSiblingWitness.skeleton.chart AnnotatedSiblingWitness.skeleton.unitCharge
        (annotatedSiblingShares (2 / 5)) 1 (0 : Fin 2) = 1 / 5 ∧
    AnnotatedSiblingWitness.skeleton.chart AnnotatedSiblingWitness.skeleton.unitCharge
        (annotatedSiblingShares (2 / 5)) 1 (1 : Fin 2) = 4 / 5 ∧
    AnnotatedSiblingWitness.skeleton.chart AnnotatedSiblingWitness.skeleton.unitCharge
        (annotatedSiblingShares (8 / 5)) 1 (0 : Fin 2) = 4 / 5 ∧
    AnnotatedSiblingWitness.skeleton.chart AnnotatedSiblingWitness.skeleton.unitCharge
        (annotatedSiblingShares (8 / 5)) 1 (1 : Fin 2) = 1 / 5 ∧
    ∃ (hP : AnnotatedSiblingWitness.skeleton.IsProperLaw
          (AnnotatedSiblingWitness.skeleton.chart AnnotatedSiblingWitness.skeleton.unitCharge
            (annotatedSiblingShares (2 / 5))))
      (hQ : AnnotatedSiblingWitness.skeleton.IsProperLaw
          (AnnotatedSiblingWitness.skeleton.chart AnnotatedSiblingWitness.skeleton.unitCharge
            (annotatedSiblingShares (8 / 5)))),
      let ν : Measure (AnnotatedSiblingWitness.skeleton.Derivation 0) :=
        ENNReal.ofReal (1 / 2) • AnnotatedSiblingWitness.skeleton.derivationMeasure _ hP 0 +
          ENNReal.ofReal (1 / 2) • AnnotatedSiblingWitness.skeleton.derivationMeasure _ hQ 0
      ν.map (fun τ => (AnnotatedSiblingWitness.child 0 τ, AnnotatedSiblingWitness.child 1 τ))
          {(0, 0)} = 17 / 50 ∧
      ν.map (fun τ => (AnnotatedSiblingWitness.child 0 τ, AnnotatedSiblingWitness.child 1 τ))
          {(1, 1)} = 17 / 50 ∧
      ν.map (fun τ => (AnnotatedSiblingWitness.child 0 τ, AnnotatedSiblingWitness.child 1 τ))
          {(0, 1)} = 4 / 25 ∧
      ν.map (fun τ => (AnnotatedSiblingWitness.child 0 τ, AnnotatedSiblingWitness.child 1 τ))
          {(1, 0)} = 4 / 25 ∧
      (∀ k : Fin 2, ν.map (AnnotatedSiblingWitness.child k) {0} = 1 / 2 ∧
        ν.map (AnnotatedSiblingWitness.child k) {1} = 1 / 2) ∧
      covariance (AnnotatedSiblingWitness.child 0) (AnnotatedSiblingWitness.child 1) ν =
        9 / 100 ∧
      (9 / 100 : ℝ) = 1 / 2 * (1 - 1 / 2) * (4 / 5 - 1 / 5) ^ 2 ∧
      AnnotatedSiblingWitness.skeleton.siblingMutualInfo ν
          (AnnotatedSiblingWitness.skeleton.preorderSelection 0 AnnotatedSiblingWitness.startProd)
          AnnotatedSiblingWitness.startProd (AnnotatedSiblingWitness.ref 0)
          (AnnotatedSiblingWitness.ref 1) AnnotatedSiblingWitness.childProd
          AnnotatedSiblingWitness.childProd =
        ENNReal.ofReal ((17 * Real.log 17 + 49 * Real.log 2 - 50 * Real.log 5) / 25) ∧
      (17 / 25 : ℝ) * Real.log (34 / 25) + 8 / 25 * Real.log (16 / 25) =
        (17 * Real.log 17 + 49 * Real.log 2 - 50 * Real.log 5) / 25 ∧
      (0.0662 : ℝ) < (17 * Real.log 17 + 49 * Real.log 2 - 50 * Real.log 5) / 25 ∧
      (17 * Real.log 17 + 49 * Real.log 2 - 50 * Real.log 5) / 25 < 0.0663 ∧
      ∀ (Q' : AnnotatedSiblingWitness.skeleton.ProdFun)
        (hQ'p : AnnotatedSiblingWitness.skeleton.IsProperLaw Q'),
        AnnotatedSiblingWitness.skeleton.siblingMutualInfo
          (AnnotatedSiblingWitness.skeleton.derivationMeasure Q' hQ'p 0)
          (AnnotatedSiblingWitness.skeleton.preorderSelection 0 AnnotatedSiblingWitness.startProd)
          AnnotatedSiblingWitness.startProd (AnnotatedSiblingWitness.ref 0)
          (AnnotatedSiblingWitness.ref 1) AnnotatedSiblingWitness.childProd
          AnnotatedSiblingWitness.childProd = 0 := by
  exact MixtureSiblingWitness.mixture_sibling_witness

/-- **The rows of the witness of II.40(c)** on `s → a | a′` (`oneRule 2`, productions `0`,
`1`): the row `(x, 1 − x)`. -/
noncomputable def oneRuleRows (x : ℝ) : (oneRule 2).ProdFun :=
  fun _ p => if ((show Fin 2 from p) = 0) then x else 1 - x

/-- **E-II-40(c), witness** (II.40(c); not every mixture fails). A proper mixture of two
distinct pricing outputs can be a pricing: on `s → a | a′` every strictly positive row is the
pricing output of exactly one share vector at every charge (I.21), and the mixture at `λ = 1/2`
of the rows `(1/5, 4/5)` and `(4/5, 1/5)` is `(1/2, 1/2)`, the equal-share pricing at the unit
charge. Which mixtures of two pricing outputs are the law of a proper assignment is decided, where
every rule is reachable from the start, by `exists_mixtureLaw_singleton_eq_prob_iff`. A witness
grammar.

Reading: the skeleton is `oneRule 2` (one rule, two terminal productions); "strictly positive row"
is a proper, strictly positive assignment (subcritical: no production references a rule), "every
charge" every positive charge; the rows are `oneRuleRows (1/5)`, `oneRuleRows (4/5)`, each the
pricing output of some share vector at the unit charge, and distinct; the mixture is stated on the
rows and on the derivation laws from `s` (the measure `ofReal (1/2) • μ_1 + ofReal (1/2) • μ_2`, a
law named by a formula), the properness of the rows being part of the claim. -/
theorem witness_oneRule_mixture_eq_chart :
    (∀ γ : (oneRule 2).ProdFun, (oneRule 2).IsPositiveCharge γ →
      ∀ Q' : (oneRule 2).ProdFun, (oneRule 2).IsProperLaw Q' →
        (oneRule 2).IsPositiveLaw Q' →
        ∃! m : (oneRule 2).ProdFun,
          (oneRule 2).IsShareVector m ∧ (oneRule 2).chart γ m = Q') ∧
    (∃ m : (oneRule 2).ProdFun, (oneRule 2).IsShareVector m ∧
      (oneRule 2).chart (oneRule 2).unitCharge m = oneRuleRows (1 / 5)) ∧
    (∃ m : (oneRule 2).ProdFun, (oneRule 2).IsShareVector m ∧
      (oneRule 2).chart (oneRule 2).unitCharge m = oneRuleRows (4 / 5)) ∧
    oneRuleRows (1 / 5) ≠ oneRuleRows (4 / 5) ∧
    (fun R p => 1 / 2 * oneRuleRows (1 / 5) R p + 1 / 2 * oneRuleRows (4 / 5) R p) =
      (oneRule 2).chart (oneRule 2).unitCharge (oneRule 2).equalShares ∧
    (oneRule 2).chart (oneRule 2).unitCharge (oneRule 2).equalShares =
      oneRuleRows (1 / 2) ∧
    ∃ (h₁ : (oneRule 2).IsProperLaw (oneRuleRows (1 / 5)))
      (h₂ : (oneRule 2).IsProperLaw (oneRuleRows (4 / 5)))
      (h₃ : (oneRule 2).IsProperLaw (oneRuleRows (1 / 2))),
      ENNReal.ofReal (1 / 2) • (oneRule 2).derivationMeasure _ h₁ () +
          ENNReal.ofReal (1 / 2) • (oneRule 2).derivationMeasure _ h₂ () =
        (oneRule 2).derivationMeasure _ h₃ () := by
  exact MixtureSiblingWitness.mixture_pricing_witness

/-- **E-II-40(d), witness** (II.40(d); not only sibling references). On the one-rule stay
`s → ⟨s⟩ | ε`, where no production has two references and
`exists_siblingMutualInfo_mix_pos_of_isDrawnRows` never applies, the arithmetic mixture `mix_λ(P, Q)
:= λP + (1 − λ)Q` of the derivation laws from `s` of every two distinct strictly positive pricing
outputs `P`, `Q` (any charges, any share vectors, the cut laws of cut pricings included), at every
`λ ∈ (0, 1)`, is the law of no proper assignment on the skeleton — of no share vector at any charge.
A witness grammar.

Reading: the skeleton is the library `RigidSelfLoopWitness.skeleton` (one rule `()`, production
`true` = `⟨s⟩`, `false` = `ε`); "no production has two references" is `Σ_S c_p(S) ≤ 1` at every
production; as in `exists_siblingMutualInfo_mix_pos_of_isDrawnRows`, `P`, `Q` range over
`IsDrawnRows` (strictly positive) with their properness as the typing arguments of the derivation
laws, `mix_λ(P, Q)` is the measure `ofReal λ • G.derivationMeasure P hPp () + ofReal (1 − λ) •
G.derivationMeasure Q hQp ()` — a law named by a formula on whole derivations — and "the law of no
proper assignment" is: at every proper row assignment `Q'`, whether subcritical, critical or
supercritical, some derivation `τ` has a mass under `mix_λ(P, Q)` other than `Q'(τ)`, `τ.prob
Q'`; "distinct" is `P ≠ Q` as assignments. -/
theorem witness_rigidSelfLoop_mixture_not_singleton_eq_prob :
    (∀ p : RigidSelfLoopWitness.skeleton.Production (), ∑ S, RigidSelfLoopWitness.skeleton.mult () p
        S ≤ 1)
        ∧
    ∀ P Q : RigidSelfLoopWitness.skeleton.ProdFun, IsDrawnRows RigidSelfLoopWitness.skeleton P →
      IsDrawnRows RigidSelfLoopWitness.skeleton Q →
      ∀ (hPp : RigidSelfLoopWitness.skeleton.IsProperLaw P)
        (hQp : RigidSelfLoopWitness.skeleton.IsProperLaw Q), P ≠ Q →
      ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ Q' : RigidSelfLoopWitness.skeleton.ProdFun,
        RigidSelfLoopWitness.skeleton.IsProperLaw Q' →
        ¬ ∀ τ : RigidSelfLoopWitness.skeleton.Derivation (),
          (ENNReal.ofReal lam • RigidSelfLoopWitness.skeleton.derivationMeasure P hPp () +
            ENNReal.ofReal (1 - lam) • RigidSelfLoopWitness.skeleton.derivationMeasure Q hQp ())
              {τ} = ENNReal.ofReal (τ.prob Q') := by
  exact RigidSelfLoopWitness.mixture_stay_not_singleton_eq_prob

/-- **E-II-40(e), the criterion** (II.40(e); the arithmetic mixture is a pricing exactly when
(i) and (ii) hold). At every two proper, strictly positive, subcritical laws `P`, `Q` on a skeleton
in which every rule is reachable from `s`, and every `λ ∈ (0, 1)`, the mixture `mix_λ(P, Q)` on
`Der(s)` is the derivation law of a proper assignment if and only if (i) no production has two
references both to rules of `D*` (the rules from which a rule with `P(·|R) ≠ Q(·|R)` is
reachable, a rule reaching itself) and (ii) there is a `κ > 0` on `D*` with `κ(s) = 1` when
`s ∈ D*` and `κ(S) = κ(R) · P(p|R)/Q(p|R)` whenever a production `p` of `R ∈ D*` has a reference
to `S ∈ D*`.

Reading: `mix_λ(P, Q)` is `mixtureLaw P Q hPp hQp s lam`, the measure `ofReal λ • derivationMeasure
P + ofReal (1 − λ) • derivationMeasure Q` on `Der(s)` — a law named by a formula on whole
derivations; "the derivation law of a proper assignment `A`" is read by its masses: the measure
gives every derivation `τ` from `s` the mass `A(τ)`, `τ.prob A`, at every proper `A`, whether
subcritical, critical or supercritical. II.D2's measure `G.derivationMeasure A hA s` has these
masses at a subcritical `A` and is the zero measure at every other; a mixture is not the zero
measure, so the statement read through II.D2 follows; (i) is `NoTwoDiffering P Q` (references
counted with multiplicity, `D*` is `ReachesDiffer`); (ii) is `∃ κ, IsPosteriorFactor P Q s
κ`; "every rule reachable from `s`" is `G.IsPreconditioned s`. -/
theorem exists_mixtureLaw_singleton_eq_prob_iff {V : Type*} [Fintype V]
    [DecidableEq V] {G : Skeleton V} {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hQsub : G.IsSubcriticalLaw Q) {s : V} (hpre : G.IsPreconditioned s) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ A : G.ProdFun, G.IsProperLaw A ∧
        ∀ τ, mixtureLaw P Q hPp hQp s lam {τ} = ENNReal.ofReal (τ.prob A)) ↔
      NoTwoDiffering P Q ∧ ∃ κ : V → ℝ, IsPosteriorFactor P Q s κ := by
  exact Skeleton.exists_mixtureLaw_singleton_eq_prob_iff hPp hPpos hPsub hQp hQpos hQsub hpre hlam

/-- **E-II-40(e), sufficiency with the explicit assignment** (II.40(e); (i) and (ii) give the
assignment). At every two proper, strictly positive, subcritical laws `P`, `Q`, every
`λ ∈ (0, 1)` and a start `s`: if (i) no production has two references both to rules of
`D*` and (ii) `κ > 0` on `D*` with `κ(s) = 1` when `s ∈ D*` and
`κ(S) = κ(R) · P(p|R)/Q(p|R)` along every reference of a production of `R ∈ D*` to `S ∈ D*` is a
posterior factor, then the assignment `A` whose rows are `ϖ_R P(·|R) + (1 − ϖ_R) Q(·|R)` at
`R ∈ D*` and `P(·|R) = Q(·|R)` off `D*`, `ϖ_R = λκ(R)/(λκ(R) + 1 − λ)`, is proper, strictly
positive and subcritical, and its derivation law from `s` is `mix_λ(P, Q)`.

Reading: `A` is the library `mixAssignment P Q lam κ`. The rows clause is two conjuncts: at `R ∈ D*`
(`ReachesDiffer P Q R`) the row is `ϖ_R P(p|R) + (1 − ϖ_R) Q(p|R)` with `ϖ_R = λκ(R)/(λκ(R) + (1 −
λ))`, and at `R ∉ D*` the row is the common row, `A(p|R) = P(p|R)` and `P(p|R) = Q(p|R)`. The law of
`mixAssignment P Q lam κ`, which is subcritical, is II.D2's measure. Uniqueness is the last
conjunct: it is over every proper assignment that gives each derivation `τ` from `s` its mass
`A(τ)`, `τ.prob A`, under the mixture, whether subcritical, critical or supercritical, and uses that
every rule is reachable from `s` (`IsPreconditioned s`); no other conjunct carries this hypothesis,
so the sufficiency holds without it. -/
theorem mixAssignment_spec {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    {P Q : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hQsub : G.IsSubcriticalLaw Q) {s : V} {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (ha : NoTwoDiffering P Q) {κ : V → ℝ} (hb : IsPosteriorFactor P Q s κ) :
    (∃ hA : G.IsProperLaw (mixAssignment P Q lam κ), G.IsPositiveLaw (mixAssignment P Q lam κ) ∧
      G.IsSubcriticalLaw (mixAssignment P Q lam κ) ∧
      mixtureLaw P Q hPp hQp s lam = G.derivationMeasure (mixAssignment P Q lam κ) hA s) ∧
    (∀ (R : V) (p : G.Production R), ReachesDiffer P Q R →
      mixAssignment P Q lam κ R p =
        (lam * κ R / (lam * κ R + (1 - lam))) * P R p +
          (1 - lam * κ R / (lam * κ R + (1 - lam))) * Q R p) ∧
    (∀ (R : V) (p : G.Production R), ¬ ReachesDiffer P Q R →
      mixAssignment P Q lam κ R p = P R p ∧ P R p = Q R p) ∧
    (G.IsPreconditioned s → ∀ A : G.ProdFun, G.IsProperLaw A →
      (∀ τ, mixtureLaw P Q hPp hQp s lam {τ} = ENNReal.ofReal (τ.prob A)) →
        A = mixAssignment P Q lam κ) := by
  exact ⟨Skeleton.mixAssignment_spec hPp hPpos hPsub hQp hQpos hQsub hlam ha hb,
    fun R p hR => (Skeleton.mixAssignment_apply_eq_varpi hlam (hb.1 R hR) p).1 hR,
    fun R p h => Skeleton.mixAssignment_apply_of_not_reachesDiffer h p,
    fun hpre A hA h => Skeleton.eq_mixAssignment_of_mixtureLaw_singleton_eq_prob hPp hPpos hPsub hQp
      hQpos hQsub hpre hlam ha hb hA h⟩

/-- **E-II-40(e), necessity** (II.40(e); if the mixture is the derivation law of a proper
assignment then (i) and (ii) hold). At every two proper, strictly positive, subcritical laws `P`,
`Q` on a skeleton in which every rule is reachable from `s`, and every `λ ∈ (0, 1)`: if
`mix_λ(P, Q)` is the derivation law from `s` of a proper assignment `A`, then no production has two
references both to rules of `D*` and there is a posterior factor `κ` on `D*`.

Reading: as `exists_mixtureLaw_singleton_eq_prob_iff`; `A` is any proper assignment, whether
subcritical, critical or supercritical, that gives every derivation `τ` from `s` its mass `A(τ)`
under the mixture. -/
theorem noTwoDiffering_and_posteriorFactor_of_singleton_eq_prob {V : Type*} [Fintype V]
    [DecidableEq V] {G : Skeleton V} {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hQsub : G.IsSubcriticalLaw Q) {s : V} (hpre : G.IsPreconditioned s) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) {A : G.ProdFun} (hA : G.IsProperLaw A)
    (h : ∀ τ, mixtureLaw P Q hPp hQp s lam {τ} = ENNReal.ofReal (τ.prob A)) :
    NoTwoDiffering P Q ∧ ∃ κ : V → ℝ, IsPosteriorFactor P Q s κ := by
  exact (Skeleton.exists_mixtureLaw_singleton_eq_prob_iff hPp hPpos hPsub hQp hQpos hQsub hpre
    hlam).1 ⟨A, hA, h⟩

/-- **E-II-40(e), uniqueness** (II.40(e); the assignment is unique). At every two proper, strictly
positive, subcritical laws `P`, `Q` on a skeleton in which every rule is reachable from `s`, every
`λ ∈ (0, 1)`, and a posterior factor `κ` with (i) holding: every proper assignment `A` whose
derivation law from `s` is `mix_λ(P, Q)` has the rows `ϖ_R P(·|R) + (1 − ϖ_R) Q(·|R)` at `R ∈ D*`
and `P(·|R) = Q(·|R)` off `D*`, so the assignment is unique.

Reading: as `mixAssignment_spec`: the rows are `mixAssignment P Q lam κ`; two assignments with the
mixture as derivation law both equal it, so they are equal. `A` is any proper assignment, whether
subcritical, critical or supercritical, that gives every derivation `τ` from `s` its mass `A(τ)`
under the mixture. -/
theorem eq_mixAssignment_of_mixtureLaw_singleton_eq_prob {V : Type*} [Fintype V]
    [DecidableEq V] {G : Skeleton V} {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hQsub : G.IsSubcriticalLaw Q) {s : V} (hpre : G.IsPreconditioned s) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (ha : NoTwoDiffering P Q) {κ : V → ℝ}
    (hb : IsPosteriorFactor P Q s κ) {A : G.ProdFun} (hA : G.IsProperLaw A)
    (h : ∀ τ, mixtureLaw P Q hPp hQp s lam {τ} = ENNReal.ofReal (τ.prob A)) :
    A = mixAssignment P Q lam κ := by
  exact Skeleton.eq_mixAssignment_of_mixtureLaw_singleton_eq_prob hPp hPpos hPsub hQp hQpos hQsub
    hpre hlam ha hb hA h

/-- **E-II-40(e), the posterior factor is needed** (II.40(e), witness). On the one-rule grammar
`S → ⟨S⟩ | ε` (`RigidSelfLoopWitness.skeleton`: the production `true` stays, the production `false`
exits) and two proper, strictly positive, subcritical laws `P`, `Q` with `P(stay) ≠ Q(stay)` and
`λ ∈ (0, 1)`: (i) holds (the stay production has one reference), (ii) fails (`κ(S) = 1` and
`κ(S) = κ(S) · P(stay)/Q(stay)` force `P(stay) = Q(stay)`), and so the mixture `mix_λ(P, Q)` from
`S` is the derivation law of no proper assignment.

Reading: criteria (i), (ii) are `NoTwoDiffering P Q` and `∃ κ, IsPosteriorFactor P Q () κ`; "the
derivation law of no proper assignment" is, as in `exists_mixtureLaw_singleton_eq_prob_iff`: no
proper `A`, whether subcritical, critical or supercritical, gives every derivation `τ` its mass
`A(τ)`, `τ.prob A`, under the mixture. -/
theorem mixture_stay_not_posteriorFactor {P Q : RigidSelfLoopWitness.skeleton.ProdFun}
    (hPp : RigidSelfLoopWitness.skeleton.IsProperLaw P)
    (hPpos : RigidSelfLoopWitness.skeleton.IsPositiveLaw P)
    (hPsub : RigidSelfLoopWitness.skeleton.IsSubcriticalLaw P)
    (hQp : RigidSelfLoopWitness.skeleton.IsProperLaw Q)
    (hQpos : RigidSelfLoopWitness.skeleton.IsPositiveLaw Q)
    (hQsub : RigidSelfLoopWitness.skeleton.IsSubcriticalLaw Q) (hne : P () true ≠ Q () true)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    NoTwoDiffering P Q ∧ (¬ ∃ κ : Unit → ℝ, IsPosteriorFactor P Q () κ) ∧
      ¬ ∃ A : RigidSelfLoopWitness.skeleton.ProdFun,
        RigidSelfLoopWitness.skeleton.IsProperLaw A ∧
          ∀ τ, mixtureLaw P Q hPp hQp () lam {τ} = ENNReal.ofReal (τ.prob A) := by
  exact ⟨(RigidSelfLoopWitness.noTwoDiffering_and_no_posteriorFactor hne).1,
    (RigidSelfLoopWitness.noTwoDiffering_and_no_posteriorFactor hne).2,
    RigidSelfLoopWitness.not_exists_mixtureLaw_singleton_eq_prob hPp hPpos hPsub hQp hQpos hQsub hne
      hlam⟩

/-- **E-II-40(f)** (II.40(f), finite expected size makes a proper law subcritical). On every
skeleton, a proper assignment `Q` whose derivation masses `Σ_τ P(τ)` from every rule sum to one and
whose expected number of nodes `Σ_τ |τ|·P(τ)` from every rule is finite is subcritical.

Reading: `P(τ) = Derivation.prob Q τ`, `|τ| = DerivationLaw.nodeCount τ`; both sums are taken in
`[0, ∞]` over `Der(T)`; subcritical is `G.IsSubcriticalLaw Q` (the mean matrix has spectral radius
below one). -/
theorem isSubcriticalLaw_of_forall_tsum_nodeCount_ne_top {V : Type*} [Fintype V]
    [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hmass : ∀ T : V, ∑' τ : G.Derivation T, ENNReal.ofReal (Derivation.prob Q τ) = 1)
    (hsize : ∀ T : V, ∑' τ : G.Derivation T,
      (DerivationLaw.nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (Derivation.prob Q τ) ≠ ⊤) :
    G.IsSubcriticalLaw Q := by
  exact Skeleton.isSubcriticalLaw_of_forall_tsum_nodeCount_ne_top hQ hmass hsize

/-- **E-II-40(g)** (II.40(g), subcritical exactly when the mean series is finite). On every skeleton
with at least one rule, a proper assignment `Q` is subcritical exactly when the series `Σ_k M^k 1`
of the powers of its mean matrix, read in `[0, ∞]`, is finite at every rule.

Reading: subcritical is `G.IsSubcriticalLaw Q`; the mean matrix in `[0, ∞]` is
`DerivationLaw.lawMeanMatrix` of the proper law `DerivationLaw.ofAssignment Q hQ.1 hQ.2` (the rows
`Q` as a law of the branching process; its entries, read as reals, are those of `G.meanMatrix Q`);
`Σ_k M^k 1` at `R` is the expected number of nodes of a derivation from `R`. "At least one rule"
is `[Nonempty V]`. -/
theorem spectralRadius_lt_one_iff_tsum_ne_top {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q) :
    G.IsSubcriticalLaw Q ↔ ∀ R : V, ∑' k : ℕ,
      (DerivationLaw.lawMeanMatrix (DerivationLaw.ofAssignment Q hQ.1 hQ.2) ^ k).mulVec
        (fun _ => (1 : ℝ≥0∞)) R ≠ ⊤ := by
  exact DerivationLaw.spectralRadius_lt_one_iff_tsum_ne_top hQ.1 hQ.2

/-- **E-II-40(h)** (II.40(h), the expected size is the mean series). On every skeleton, for a proper
law `L` of the branching process whose derivation mass from every rule is one, the expected size of
a derivation from `R` under the derivation law of `L` is `Σ_k (M^k 1)(R)`, `M` the mean matrix of
`L` in `[0, ∞]`.

Reading: the proper law is `L : DerivationLaw.ProperLaw G`; "derivation mass one from every rule"
is `DerivationLaw.mass L T = 1`; the derivation law from `R` is the probability mass function
`CriticalSize.derivPMFOfConsistent L hcons R`; the size of a derivation is
`DerivationLaw.derivSize G` (in `[0, ∞]`); `M` is `DerivationLaw.lawMeanMatrix L`. -/
theorem expect_derivSize_of_consistent {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    (L : DerivationLaw.ProperLaw G) (hcons : ∀ T : V, DerivationLaw.mass L T = 1) (R : V) :
    (CriticalSize.derivPMFOfConsistent L hcons R).expect
        (fun w => DerivationLaw.derivSize G w) =
      ∑' k : ℕ, (DerivationLaw.lawMeanMatrix L ^ k).mulVec (fun _ => (1 : ℝ≥0∞)) R := by
  exact CriticalSize.expect_derivSize_of_consistent L hcons R

/-! ### II.41 — pointing is visitation -/

/-- **E-II-41(a)** (II.41(a) with II.D4, II.2, II.1(b); the pointed derivations). At every priced
grammar (and at the cut law of every cut pricing, at its cut
triple) and start `s`: a pointed derivation from `s` is a derivation with one of its nodes marked,
given the mass `P(τ)`. Those whose marked node is labelled `R` have total mass
`Σ_τ P(τ) N_R(τ) = v_s(R)`; those whose marked node applies `p ∈ R` have total mass
`t_s(p) = v_s(R) m_p Γ̄(R)/(n_R Γ̄(p))`; all of them have total mass `𝔼|τ| = Σ_R v_s(R)`, finite,
equal to `Γ̄(s)` at the unit charge (at the cut law of a cut pricing, through the re-chart at the
unit charge: standing clause (ii)). Counting pointed derivations is visitation: one linear solve.

Reading: the law and its triple are `IsDrawnTriple G Q m Γ Γp` (a priced grammar's output with its
shares, solved charges and solved charges through the productions, or a cut pricing's drawn rows
with its cut triple — standing clause (i)); a pointed derivation is a pair (derivation, node), so
the mass of those marked at an `R`-node is `Σ_τ P(τ) N_R(τ)` with `N_R = Derivation.visitCount R`,
of those marked at an application of `p` is `Σ_τ P(τ)·useCount ⟨R, p⟩`, and of all of them
`Σ_τ P(τ)|τ|` with `|τ| = DerivationLaw.nodeCount τ`, each sum over `Der(s)` stated as a
`HasSum` (finite); `v_s = G.treeLawVisitation Q s` (the Neumann solve of `M_Qᵀ` at `𝟙_s`, II.2's one
linear solve; equal to the law reading `expectedVisits` by the library
`treeLawVisitation_eq_expectedVisits`); "`Γ̄(s)` at the unit charge" is `P.solvedCharge s` at every
priced grammar `P` with output `Q` and charge `unitCharge`; the re-chart reading is the from-zero
solves `chargedLfp unitCharge (chartInv unitCharge Q)` at the chart-inverse
shares (I.D12). -/
theorem hasSum_prob_mul_visitCount_eq_treeLawVisitation {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (hprod : G.Productive) (Q m : G.ProdFun) (Γ : V → ℝ) (Γp : G.ProdFun)
    (hQ : IsDrawnTriple G Q m Γ Γp) (s : V) :
    (∀ R : V, HasSum (fun τ : G.Derivation s => τ.prob Q * (τ.visitCount R : ℝ))
      (G.treeLawVisitation Q s R)) ∧
    (∀ (R : V) (p : G.Production R),
      HasSum (fun τ : G.Derivation s => τ.prob Q * (τ.useCount ⟨R, p⟩ : ℝ))
        (G.treeLawVisitation Q s R * (m R p * Γ R / ((G.n R : ℝ) * Γp R p)))) ∧
    HasSum (fun τ : G.Derivation s => τ.prob Q * (DerivationLaw.nodeCount τ : ℝ))
      (∑ R, G.treeLawVisitation Q s R) ∧
    (∀ P : G.PricedGrammar, P.output = Q → P.charge = G.unitCharge →
      ∑ R, G.treeLawVisitation Q s R = P.solvedCharge s) ∧
    ∑ R, G.treeLawVisitation Q s R =
      G.chargedLfp G.unitCharge (G.chartInv G.unitCharge Q) s := by
  have hD := isDrawnRows_of_drawnTriple hQ
  exact ⟨fun R => hasSum_prob_mul_visitCount_of_isDrawnRows hD s R, fun R p =>
      hasSum_prob_mul_useCount_of_drawnTriple hQ s R p,
      hasSum_prob_mul_nodeCount_of_isDrawnRows hD s, fun P hPQ hPc =>
      sum_treeLawVisitation_eq_solvedCharge_of_unitCharge hD s P hPQ hPc,
      sum_treeLawVisitation_eq_chargedLfp_chartInv hprod hD s⟩

/-- **E-II-41(b)** (II.41(b); the pointed law). At every priced
grammar (and every cut law) and start `s`: normalised, the pointed derivations are a law — `τ`
with probability `P(τ)|τ|/𝔼|τ|` and its marked node uniform among its nodes — under which the
marked node is labelled `R` with probability `v_s(R)/Σ_S v_s(S)`: the visitation, normalised.

Reading: `Q` ranges over `IsDrawnRows`; `𝔼|τ| = Σ_S v_s(S)`
(`hasSum_prob_mul_visitCount_eq_treeLawVisitation`); the size-biased weights `P(τ)|τ|/𝔼|τ|` sum to
one over `Der(s)`; given `τ`, a uniform node is labelled `R` with probability `N_R(τ)/|τ|`, so the
label law of the marked node is the sum over `τ` of the product, stated as a `HasSum`; other
readings as `hasSum_prob_mul_visitCount_eq_treeLawVisitation`. -/
theorem pointed_label_law_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (s : V) :
    HasSum (fun τ : G.Derivation s => τ.prob Q * (DerivationLaw.nodeCount τ : ℝ) /
      ∑ S, G.treeLawVisitation Q s S) 1 ∧
    ∀ R : V, HasSum (fun τ : G.Derivation s =>
        τ.prob Q * (DerivationLaw.nodeCount τ : ℝ) / (∑ S, G.treeLawVisitation Q s S) *
          ((τ.visitCount R : ℝ) / (DerivationLaw.nodeCount τ : ℝ)))
      (G.treeLawVisitation Q s R / ∑ S, G.treeLawVisitation Q s S) := by
  exact Skeleton.pointed_label_law
    (Skeleton.isProperLaw_of_isDrawnRows hQ)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) s

/-- **E-II-41(c)** (II.41(c); a node of a drawn derivation is not visitation-weighted). At every
priced grammar (and every cut law) and start `s`: drawing `τ`
from the law itself and a node uniformly among its nodes labels it `R` with probability
`𝔼[N_R(τ)/|τ|]`; this equals `v_s(R)/𝔼|τ|` at every rule when `|τ|` takes one value on `Der(s)`.
That it does not in general is `witness_pointedNodeGrammar_uniform_node_label_ne`.

Reading: `Q` ranges over `IsDrawnRows`; `𝔼[N_R(τ)/|τ|]` is the sum over `Der(s)` of
`P(τ) N_R(τ)/|τ|`, stated as a `HasSum`; "`|τ|` takes one value on `Der(s)`" is: every two
derivations from `s` have the same `nodeCount`; `𝔼|τ| = Σ_S v_s(S)`
(`hasSum_prob_mul_visitCount_eq_treeLawVisitation`); other readings as
`hasSum_prob_mul_visitCount_eq_treeLawVisitation`. -/
theorem uniform_node_label_of_const_size_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (s : V)
    (hsize : ∀ τ τ' : G.Derivation s,
      DerivationLaw.nodeCount τ = DerivationLaw.nodeCount τ') (R : V) :
    HasSum (fun τ : G.Derivation s =>
        τ.prob Q * ((τ.visitCount R : ℝ) / (DerivationLaw.nodeCount τ : ℝ)))
      (G.treeLawVisitation Q s R / ∑ S, G.treeLawVisitation Q s S) := by
  exact Skeleton.uniform_node_label_of_const_size
    (Skeleton.isProperLaw_of_isDrawnRows hQ)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) s hsize R

/-- **W-II.41** (the skeleton of the witness of E-II-41(c)): rules `s = 0`, `A = 1`;
`s → e | ⟨A⟩` (productions `0` the exit, `1` the reference to `A`), `A → a` (production `0`,
terminal). -/
def pointedNodeGrammar : Skeleton (Fin 2) where
  Production R := Fin (![2, 1] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S := if R = 0 ∧ S = 1 ∧ (((show Fin (![2, 1] R) from p) : ℕ) = 1) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **E-II-41(c), witness** (II.41(c); a node of a drawn derivation is not visitation-weighted). On
`s → e | ⟨A⟩`, `A → a` at the unit charge and equal shares: `Γ̄(A) = 1`,
`Γ̄(s) = 4/3`, the row of `s` is `(2/3, 1/3)`, `v_s = (1, 1/3)` on `(s, A)` and `𝔼|τ| = 4/3`; the
pointed law labels the marked node `(3/4, 1/4)`, while a uniform node of a drawn derivation is
labelled `(5/6, 1/6)`. A witness grammar.

Reading: the skeleton is `pointedNodeGrammar`; the priced grammar exists and the values hold at
every priced grammar with the unit charge and equal shares; the row of `s` is listed as
`(exit, ⟨A⟩)`; `v_s = treeLawVisitation`; the pointed and uniform-node label laws are the sums of
`pointed_label_law_of_isDrawnRows` and `uniform_node_label_of_const_size_of_isDrawnRows` at the
output, stated as `HasSum`s. -/
theorem witness_pointedNodeGrammar_uniform_node_label_ne :
    (∃ P : pointedNodeGrammar.PricedGrammar,
      P.charge = pointedNodeGrammar.unitCharge ∧ P.shares = pointedNodeGrammar.equalShares) ∧
    ∀ P : pointedNodeGrammar.PricedGrammar,
      P.charge = pointedNodeGrammar.unitCharge → P.shares = pointedNodeGrammar.equalShares →
      P.solvedCharge 1 = 1 ∧ P.solvedCharge 0 = 4 / 3 ∧
      P.output 0 (0 : Fin 2) = 2 / 3 ∧ P.output 0 (1 : Fin 2) = 1 / 3 ∧
      pointedNodeGrammar.treeLawVisitation P.output 0 0 = 1 ∧
      pointedNodeGrammar.treeLawVisitation P.output 0 1 = 1 / 3 ∧
      HasSum (fun τ : pointedNodeGrammar.Derivation 0 =>
        τ.prob P.output * (DerivationLaw.nodeCount τ : ℝ)) (4 / 3) ∧
      HasSum (fun τ : pointedNodeGrammar.Derivation 0 =>
          τ.prob P.output * (DerivationLaw.nodeCount τ : ℝ) / (4 / 3) *
            ((τ.visitCount 0 : ℝ) / (DerivationLaw.nodeCount τ : ℝ))) (3 / 4) ∧
      HasSum (fun τ : pointedNodeGrammar.Derivation 0 =>
          τ.prob P.output * (DerivationLaw.nodeCount τ : ℝ) / (4 / 3) *
            ((τ.visitCount 1 : ℝ) / (DerivationLaw.nodeCount τ : ℝ))) (1 / 4) ∧
      HasSum (fun τ : pointedNodeGrammar.Derivation 0 =>
          τ.prob P.output * ((τ.visitCount 0 : ℝ) / (DerivationLaw.nodeCount τ : ℝ)))
        (5 / 6) ∧
      HasSum (fun τ : pointedNodeGrammar.Derivation 0 =>
          τ.prob P.output * ((τ.visitCount 1 : ℝ) / (DerivationLaw.nodeCount τ : ℝ)))
        (1 / 6) := by
  exact PointedNodeWitness.pointed_node_witness

/-! ### II.42, II.43 — the one visitation and the additive contract

The additive contract: the mean of a statistic summed along a derivation is the sum over the rules
of the visitation times the row's mean, `𝔼[X^f_s] = Σ_R v_s(R) ⟨f⟩_R`. -/

/-- **E-II-42(b)** (II.42(b), with II.D4). At every proper law `Q`
and every start `s`: if a derivation from `s` finishes with probability one, then
`t^Q_s(p) = v^Q_s(R) Q(p|R)` for every production `p` of every rule `R`, in `[0, ∞]`; no
finiteness is assumed.

Reading: `Q` is any proper law (`G.IsProperLaw Q`: rows nonnegative, summing to one at every rule —
II.D4's "any proper law", a pricing output, a mask's output, an external law or a law at a radius of
convergence among them); `v^Q_s(R)` and `t^Q_s(p)` are the true-valued sums over the complete
derivations from `s`, the library `LawVisitation.visits Q s R` and `LawVisitation.uses Q s p` in
`[0, ∞]` (`⊤` kept); "finishes with probability one" is `LawVisitation.finishProb Q s = 1` (`Σ_τ
Q(τ) = 1` over `Der(s)`), from `s` only. Every skeleton, wider than "admissible": no productivity or
reachability is assumed. Where `q_s = 1` holds is `finishProb_eq_one_of_isSubcriticalLaw`; that
`q_s` is the finishing probability of I.31 is `ofReal_extinctionVector_eq_treeTotal_and_finishProb`.
-/
theorem uses_eq_visits_mul {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (s : V) (hfin : LawVisitation.finishProb Q s = 1) :
    ∀ (R : V) (p : G.Production R),
      LawVisitation.uses Q s p = LawVisitation.visits Q s R * ENNReal.ofReal (Q R p) := by
  exact fun R p => LawVisitation.uses_eq_visits_mul hQ hfin p

/-- **E-II-42(b), when a law finishes** (II.42(b)'s parenthetical, with I.31). A derivation from
`s` finishes with probability one (`q_s = 1`) at every subcritical
law, and at every critical law strictly positive on a productive support.

Reading: `Q` is a proper law (`G.IsProperLaw Q`); `q_s` is `LawVisitation.finishProb Q s` (the
mass of the complete derivations from `s`, I.31's finishing probability by
`ofReal_extinctionVector_eq_treeTotal_and_finishProb`); "subcritical" is `G.IsSubcriticalLaw Q`.
"Critical" is read as spectral radius at most one (`spectralRadius ℂ` of the complexified
`meanMatrix`, as in `IsSubcriticalLaw`), which covers the critical laws and the subcritical ones
again: wider. "Strictly positive on a productive support" is read as: every rule finishes with
positive probability (`0 < finishProb Q R`): a rule of the support derives a finished derivation
through productions of positive probability exactly when its finishing probability is positive, and
the support is read preconditioned (every rule kept), as I.D16 reads an external law. -/
theorem finishProb_eq_one_of_isSubcriticalLaw {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (s : V) :
    (G.IsSubcriticalLaw Q → LawVisitation.finishProb Q s = 1) ∧
    (spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) ≤ 1 →
      (∀ R : V, 0 < LawVisitation.finishProb Q R) → LawVisitation.finishProb Q s = 1) := by
  exact ⟨fun hsub => Skeleton.tsum_ofReal_prob_eq_one hQ hsub s, fun hρ hpos =>
      LawVisitation.finishProb_eq_one_of_spectralRadius_le_one hQ hρ hpos s⟩

/-- **E-II-42(c)** (II.42(c), with II.D4, II.2). At every proper
law `Q` with `ρ(M_Q) < 1` and every start `s`, `v^Q_s` is finite and is the visitation of II.2
read at `Q` (a law with zeros included, read at `Q` itself).

Reading: `v^Q_s(R)` is `LawVisitation.visits Q s R` (as in `uses_eq_visits_mul`); `ρ(M_Q) < 1` is
`G.IsSubcriticalLaw Q`. "The visitation of II.2" is read three ways, all stated: the law reading
of II.2 at `Q`, `G.expectedVisits Q hQ s R` (the expected `R`-node count under the derivation
measure, the object `hasSum_transpose_pow_expectedVisits` identifies with the Neumann solve at a
priced grammar); the Neumann solve of `M_Qᵀ` at `𝟙_s`, `G.treeLawVisitation Q s R` (II.2's one
linear solve, read at the law); and, at every priced grammar `P` whose output is `Q` (I.21(a)),
`P.expectedVisits s R`. A law with zeros is covered by the first two readings at `Q` itself, which
need no priced grammar. The equalities are stated through `ENNReal.toReal` beside
the finiteness conjunct, so no junk value enters. -/
theorem toReal_visits_eq_treeLawVisitation_of_isSubcriticalLaw {V : Type*} [Fintype V] [DecidableEq
    V] (G : Skeleton V)
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (s : V) :
    ∀ R : V, LawVisitation.visits Q s R ≠ ⊤ ∧
      (LawVisitation.visits Q s R).toReal = G.expectedVisits Q hQ s R ∧
      (LawVisitation.visits Q s R).toReal = G.treeLawVisitation Q s R ∧
      ∀ P : G.PricedGrammar, P.output = Q →
        (LawVisitation.visits Q s R).toReal = P.expectedVisits s R := by
  exact fun R => ⟨LawVisitation.visits_ne_top hQ hsub s R,
    LawVisitation.toReal_visits_eq_expectedVisits hQ hsub s R,
    LawVisitation.toReal_visits_eq_treeLawVisitation hQ hsub s R,
    fun P hP => LawVisitation.toReal_visits_eq_priced_expectedVisits_of_output_eq P hP hsub s R⟩

/-- **W-II.42(d), binary** (the skeleton of the first two witnesses of E-II-42(d)): one rule with
the bodies `⟨R⟩⟨R⟩` (production `0`) and a terminal (production `1`; `ε` in the first
witness, `a` in the second). -/
@[reducible] def binaryGrammar : Skeleton Unit where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if (p : ℕ) = 0 then 2 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **W-II.42(d), chain** (the skeleton of the third witness of E-II-42(d)): rules `s = 0`,
`A = 1`; `s → ⟨A⟩ | b` and `A → ⟨A⟩ | a`, production `0` the reference to `A`, production `1`
terminal, at both rules. -/
@[reducible] def chainGrammar : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p S := if (p : ℕ) = 0 ∧ S = 1 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **E-II-42(d), witnesses** (II.42(d)). Three witness grammars.
(i) `S → ⟨S⟩⟨S⟩ | ε` at `Q = (1/2, 1/2)` (critical, `q ≡ 1`): `v^Q_S(S) = ∞`, and (b) reads
`∞ = ∞ · 1/2`.
(ii) `s → ⟨s⟩⟨s⟩ | a` at `Q(stay) = 0.6` (supercritical, `q_s = 2/3`): `v^Q_s(s) = 10/3` and
`t^Q_s(a) = 2 ≠ 4/3 = v^Q_s(s) Q(a|s)`: (b) fails without finishing.
(iii) `s → ⟨A⟩ | b` at `(1/2, 1/2)` with `A → ⟨A⟩ | a` at `(1, 0)` (critical, `q_A = 0`,
`q_s = 1/2`): `t^Q_s(s → ⟨A⟩) = 0 ≠ 1/4 = v^Q_s(s) · 1/2`: a critical law with a zero row need
not finish.

Reading: (i) and (ii) live on `binaryGrammar` (production `0` the pair, `1` the terminal),
(iii) on `chainGrammar` (`s = 0`, `A = 1`); each law is written as its literal rows and
is stated proper (`IsProperLaw`), so each witness lies inside II.42's scope. "Critical" is
spectral radius `= 1` and "supercritical" spectral radius `> 1`, of the mean matrix read as in
`IsSubcriticalLaw` (`spectralRadius ℂ` of the complexified `meanMatrix`); `q` is
`LawVisitation.finishProb`, `v` is `LawVisitation.visits`, `t` is `LawVisitation.uses` (as in
`uses_eq_visits_mul`). In (i), "(b) reads `∞ = ∞ · 1/2`" is: the uses of each production are `∞`, as
is `v^Q_S(S) · 1/2`. The values of (ii) under the conditioned law of I.31(a) are
`witness_binaryGrammar_conditioned_visits`. -/
theorem witness_lawVisitsFinishing_uses_ne_visits_mul :
    (binaryGrammar.IsProperLaw (fun _ _ => 1 / 2) ∧
      spectralRadius ℂ ((binaryGrammar.meanMatrix (fun _ _ => 1 / 2)).map
        Complex.ofReal) = 1 ∧
      LawVisitation.finishProb (G := binaryGrammar) (fun _ _ => 1 / 2) () = 1 ∧
      LawVisitation.visits (G := binaryGrammar) (fun _ _ => 1 / 2) () () = ⊤ ∧
      ∀ p : Fin 2,
        LawVisitation.uses (G := binaryGrammar) (fun _ _ => 1 / 2) () (R := ()) p = ⊤ ∧
        LawVisitation.visits (G := binaryGrammar) (fun _ _ => 1 / 2) () () *
          ENNReal.ofReal (1 / 2) = ⊤) ∧
    (binaryGrammar.IsProperLaw (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5) ∧
      1 < spectralRadius ℂ ((binaryGrammar.meanMatrix
        (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5)).map Complex.ofReal) ∧
      LawVisitation.finishProb (G := binaryGrammar)
        (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5) () = 2 / 3 ∧
      LawVisitation.visits (G := binaryGrammar)
        (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5) () () = 10 / 3 ∧
      LawVisitation.uses (G := binaryGrammar)
        (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5) () (R := ()) (1 : Fin 2) = 2 ∧
      LawVisitation.visits (G := binaryGrammar)
          (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5) () () *
        ENNReal.ofReal (2 / 5) = 4 / 3 ∧
      LawVisitation.uses (G := binaryGrammar)
          (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5) () (R := ()) (1 : Fin 2) ≠
        LawVisitation.visits (G := binaryGrammar)
          (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5) () () * ENNReal.ofReal (2 / 5)) ∧
    (chainGrammar.IsProperLaw
        (fun R p => if R = 0 then 1 / 2 else if (p : ℕ) = 0 then 1 else 0) ∧
      spectralRadius ℂ ((chainGrammar.meanMatrix
        (fun R p => if R = 0 then 1 / 2 else if (p : ℕ) = 0 then 1 else 0)).map
          Complex.ofReal) = 1 ∧
      LawVisitation.finishProb (G := chainGrammar)
        (fun R p => if R = 0 then 1 / 2 else if (p : ℕ) = 0 then 1 else 0) 1 = 0 ∧
      LawVisitation.finishProb (G := chainGrammar)
        (fun R p => if R = 0 then 1 / 2 else if (p : ℕ) = 0 then 1 else 0) 0 = 1 / 2 ∧
      LawVisitation.visits (G := chainGrammar)
        (fun R p => if R = 0 then 1 / 2 else if (p : ℕ) = 0 then 1 else 0) 0 0 = 1 / 2 ∧
      LawVisitation.uses (G := chainGrammar)
        (fun R p => if R = 0 then 1 / 2 else if (p : ℕ) = 0 then 1 else 0) 0
          (R := 0) (0 : Fin 2) = 0 ∧
      LawVisitation.visits (G := chainGrammar)
          (fun R p => if R = 0 then 1 / 2 else if (p : ℕ) = 0 then 1 else 0) 0 0 *
        ENNReal.ofReal (1 / 2) = 1 / 4 ∧
      LawVisitation.uses (G := chainGrammar)
          (fun R p => if R = 0 then 1 / 2 else if (p : ℕ) = 0 then 1 else 0) 0
          (R := 0) (0 : Fin 2) ≠
        LawVisitation.visits (G := chainGrammar)
          (fun R p => if R = 0 then 1 / 2 else if (p : ℕ) = 0 then 1 else 0) 0 0 *
          ENNReal.ofReal (1 / 2)) := by
  exact LawVisitsFinishingWitness.lawVisits_finishing_witness

/-- **E-II-42(d), witness (ii) under the conditioned law** (II.42(d), the parenthesis). On
`s → ⟨s⟩⟨s⟩ | a` at `Q(stay) = 0.6` the finished derivations are `q_s = 2/3` times the conditioned
law `(2/5, 3/5)` of I.31(a), under which the expected node count is `5` and the expected leaf count
`3`.

Reading: `binaryGrammar` and `Q` as in `witness_lawVisitsFinishing_uses_ne_visits_mul`(ii); the
first conjunct is the identity of masses at every derivation; the node count is
`LawVisitation.visits` at the one rule and the leaf count `LawVisitation.uses` of the terminal
production `1`, both at the rows `(2/5, 3/5)`. -/
theorem witness_binaryGrammar_conditioned_visits :
    (∀ τ : binaryGrammar.Derivation (),
      τ.prob (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5) =
        2 / 3 * τ.prob (fun _ p => if (p : ℕ) = 0 then 2 / 5 else 3 / 5)) ∧
    LawVisitation.visits (G := binaryGrammar)
      (fun _ p => if (p : ℕ) = 0 then 2 / 5 else 3 / 5) () () = ENNReal.ofReal 5 ∧
    LawVisitation.uses (G := binaryGrammar)
      (fun _ p => if (p : ℕ) = 0 then 2 / 5 else 3 / 5) () (R := ()) (1 : Fin 2) =
        ENNReal.ofReal 3 := by
  exact ⟨fun τ => LawVisitsFinishingWitness.prob_superRows τ,
    LawVisitsFinishingWitness.condRows_visits, LawVisitsFinishingWitness.condRows_uses_terminal⟩

/-- **E-II-43(a)** (II.43(a), with II.D3, II.D4). At every proper law `Q`, every start `s` and
every statistic `f ≥ 0`: if a derivation from
`s` finishes with probability one under `Q`, then `𝔼_Q[X^f_s] = Σ_R v^Q_s(R) ⟨f⟩^Q_R` in
`[0, ∞]`.

Reading: `X^f_s(τ) = Σ_{u∈τ} f_{p_u}` is `τ.pathStat f`; `𝔼_Q[X^f_s]` is the sum over the complete
derivations from `s` of `Q(τ) X^f_s(τ)`, in `[0, ∞]` (both factors read through
`ENNReal.ofReal`, exact since they are nonnegative); `⟨f⟩^Q_R = Σ_{p∈R} Q(p|R) f_p` is
`G.pricedAvg Q R (f R)`; `v^Q_s` and "finishes with probability one" (from `s` only) as in
`uses_eq_visits_mul`. Every skeleton. -/
theorem lawVisitation_tsum_prob_mul_pathStat {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (s : V) (hfin : LawVisitation.finishProb Q s = 1)
    (f : G.ProdFun) (hf : ∀ T (p : G.Production T), 0 ≤ f T p) :
    ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob Q) * ENNReal.ofReal (τ.pathStat f) =
      ∑ R : V, LawVisitation.visits Q s R * ENNReal.ofReal (G.pricedAvg Q R (f R)) := by
  exact LawVisitation.tsum_prob_mul_pathStat hQ hfin hf

/-- **E-II-43(b)** (II.43(b), with II.D3, II.D4).
At every proper law `Q` with `ρ(M_Q) < 1`, every start `s` and every (signed) statistic `f`:
`X^f_s` is integrable under the law from `s` and `𝔼_Q[X^f_s] = Σ_R v^Q_s(R) ⟨f⟩^Q_R`, finite.

Reading: the law from `s` is `G.derivationMeasure Q hQ s` and `𝔼_Q[X^f_s]` is
`G.statMean Q hQ f s` (its integral; junk-free beside the `Integrable` conjunct); "finite" is the
real type with every `v^Q_s(R)` finite, stated as a conjunct so that the `ENNReal.toReal` reading
of `v^Q_s` carries no junk; other readings as
`toReal_visits_eq_treeLawVisitation_of_isSubcriticalLaw` and `lawVisitation_tsum_prob_mul_pathStat`.
Every skeleton. -/
theorem statMean_eq_sum_visits_pricedAvg {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (s : V)
    (f : G.ProdFun) :
    (∀ R : V, LawVisitation.visits Q s R ≠ ⊤) ∧
    Integrable (fun τ : G.Derivation s => τ.pathStat f) (G.derivationMeasure Q hQ s) ∧
    G.statMean Q hQ f s =
      ∑ R : V, (LawVisitation.visits Q s R).toReal * G.pricedAvg Q R (f R) := by
  exact ⟨fun R => LawVisitation.visits_ne_top hQ hsub s R,
    LawVisitation.statMean_eq_sum_visits hQ hsub s f⟩

/-! ### II.43(c) — the additive contract's instances -/

/-- **E-II-43(c), the solved charge as the expected charge** (II.43(c) at II.1(b), (f)). At every
priced grammar and every start `s`: `v_s` is finite and
`Γ̄(s) = 𝔼[X^γ_s] = Σ_R v_s(R) ⟨γ⟩_R`, where `⟨γ⟩_R = d(R)` is the charge per node of II.1.

Reading: `v_s(R)` is the one visitation `LawVisitation.visits P.output s R` (II.D4, as in
`uses_eq_visits_mul`), read in `ℝ` through `ENNReal.toReal` beside its finiteness conjunct (no
junk); `⟨γ⟩_R = G.pricedAvg P.output R (P.charge R)`, which is `P.chargePerNode R` (II.1(c), (f)'s
`d`); `Γ̄ = P.solvedCharge`. II.1(b)'s `𝔼[X^γ_s] = Γ̄(s)` is `solvedCharge_eq_statMean_charge`; this
statement is the contract's form
of (b) and (f) together, with the visitation read as the one visitation
(`solvedCharge_eq_statMean_charge`'s (f) reads it as `meanTreeLawVisitation`, identified with the
law reading by `hasSum_transpose_pow_expectedVisits` and
`toReal_visits_eq_treeLawVisitation_of_isSubcriticalLaw`). No
productivity is assumed. At the cut law of a cut pricing (b), (f) hold only through the re-chart
(`integral_pathStat_piece_eq_solvedCharge`), whose solved charges are read by
`expectedCharge_eq_sum_visits` at the drawn rows. -/
theorem solvedCharge_eq_sum_visits_chargePerNode {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (P : G.PricedGrammar) (s : V) :
    (∀ R : V, LawVisitation.visits P.output s R ≠ ⊤) ∧
    (∀ R : V, P.chargePerNode R = G.pricedAvg P.output R (P.charge R)) ∧
    P.solvedCharge s =
      ∑ R : V, (LawVisitation.visits P.output s R).toReal *
        G.pricedAvg P.output R (P.charge R) := by
  exact LawVisitation.solvedCharge_eq_sum_visits_chargePerNode P s

/-- **E-II-43(c), every statistic's mean** (II.43(c) at II.1(e)). At every priced grammar and at
the cut law on `G` of every cut pricing,
every start `s` and every (signed) statistic `f`: `v_s` is finite, `X^f_s` is integrable under the
law from `s`, and `𝔼[X^f_s] = Σ_R v_s(R) ⟨f⟩_R`.

Reading: the law ranges over `IsDrawnRows` (a pricing output or the drawn rows of a cut pricing,
the two arms `solvedCharge_eq_statMean_charge` and
`isProbabilityMeasure_derivationMeasure_drawnRows` read); `hQp : G.IsProperLaw Q` is the typing
argument of the derivation measure (convention of this file), so `𝔼[X^f_s]` is `G.statMean Q hQp f
s`, which is `P.statMean f s` at `Q = P.output`; `⟨f⟩_R = G.pricedAvg Q R (f R)`; `v_s(R)` is
`LawVisitation.visits Q s R` read through `ENNReal.toReal` beside its finiteness. -/
theorem drawn_statMean_eq_sum_visits {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V)
    (f : G.ProdFun) :
    (∀ R : V, LawVisitation.visits Q s R ≠ ⊤) ∧
    Integrable (fun τ : G.Derivation s => τ.pathStat f) (G.derivationMeasure Q hQp s) ∧
    G.statMean Q hQp f s =
      ∑ R : V, (LawVisitation.visits Q s R).toReal * G.pricedAvg Q R (f R) := by
  exact LawVisitation.drawn_statMean_eq_sum_visits hQ hQp s f

/-- **E-II-43(c), entropy** (II.43(c) at II.9(b)). At every proper law `Q` and every start `s` from
which a
derivation finishes with probability one: the Shannon entropy of the law from `s` is
`H(s) = Σ_R v^Q_s(R) ⟨code⟩^Q_R` in `[0, ∞]`, where `⟨code⟩^Q_R = Σ_p −Q(p|R) ln Q(p|R)` is the
Shannon entropy of the row; at a subcritical law `H(s)` is moreover finite and is the library
derivation entropy.

Reading: `code = G.codeStat Q` (`code_p = −ln Q(p|R)`, II.D14; `0` at a zero entry, multiplied by
`Q(p|R) = 0`); `H(s)` in `[0, ∞]` is `Σ_τ ofReal(−Q(τ) ln Q(τ))` over the complete derivations from
`s` (each term nonnegative, `Q(τ) ≤ 1`), with no summability assumed — at a law that finishes it
may be `∞`, read at its true value as form (a) states; "finishes with probability one" is
`LawVisitation.finishProb Q s = 1` (from `s` only, as `lawVisitation_tsum_prob_mul_pathStat`);
`v^Q_s` as in `uses_eq_visits_mul`. The row value is `Σ_p Real.negMulLog (Q R p)`, which is
`entropyLedger_eq_derivationEntropy` (a)'s reading of `rowEntropy` at `Q = P.output`. The last
conjunct reads the subcritical case against the library `G.derivationEntropy Q s` (the real
derivation sum, summable there), so at a priced grammar this is II.9(b)'s `H(s) = Σ_R v_s(R) H_R`
and at a cut law `neumannSolve_rowEntropy_eq_derivationEntropy_drawnRows`'s. Wider than II.9(b):
every proper law that finishes from `s`, laws with zeros included. -/
theorem tsum_negMulLog_prob_eq_sum_visits {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (s : V) (hfin : LawVisitation.finishProb Q s = 1) :
    (∀ R : V, G.pricedAvg Q R (G.codeStat Q R) = ∑ p : G.Production R, Real.negMulLog (Q R p)) ∧
    ∑' τ : G.Derivation s, ENNReal.ofReal (Real.negMulLog (τ.prob Q)) =
      ∑ R : V, LawVisitation.visits Q s R * ENNReal.ofReal (G.pricedAvg Q R (G.codeStat Q R)) ∧
    (G.IsSubcriticalLaw Q →
      Summable (fun τ : G.Derivation s => Real.negMulLog (τ.prob Q)) ∧
      ENNReal.ofReal (G.derivationEntropy Q s) =
        ∑' τ : G.Derivation s, ENNReal.ofReal (Real.negMulLog (τ.prob Q))) := by
  exact LawVisitation.tsum_negMulLog_prob_eq_sum_visits hQ hfin

/-- **E-II-43(c), the divergence between two pricings** (II.43(c) at II.28(a)). At every proper
subcritical law `P` (a pricing output, the cut law of a cut pricing, or a mask's pricing with
zeros on the masked productions) and every strictly positive `Q`, at every start `s`: `v^P_s` is
finite, the derivation divergence is summable, `KL_R(P ‖ Q) = ⟨lr⟩^P_R`, and
`KL_s(P ‖ Q) = Σ_R v^P_s(R) KL_R(P ‖ Q)`.

Reading: `lr = G.logRatioStat P Q` (`ln(P(p|R)/Q(p|R))`, `0` at a production `P` does not use,
where it is multiplied by `P(p|R) = 0`: "read on the productions `P` uses"); `KL_R = VisitKL.rowKL
G P Q R` and `KL_s = VisitKL.treeDivergence G s P Q` (the averaged law first, as
`treeDivergence_eq_sum_treeLawVisitation_rowKL`); summability as
`treeDivergence_eq_sum_treeLawVisitation_rowKL` states it; `v^P_s` is `LawVisitation.visits P s`
read through `ENNReal.toReal` beside its finiteness. `treeDivergence_eq_sum_treeLawVisitation_rowKL`
and `treeDivergence_eq_sum_treeLawVisitation_rowKL_of_maskLaw` read `v^P_s` as `treeLawVisitation P
s`, identified with the one visitation by `toReal_visits_eq_treeLawVisitation_of_isSubcriticalLaw`.
Widened: the first law is any proper subcritical law, the second any strictly positive rows. -/
theorem treeDivergence_eq_sum_visits_rowKL {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P Q : G.ProdFun) (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P)
    (hQ : G.IsPositiveLaw Q) (s : V) :
    (∀ R : V, LawVisitation.visits P s R ≠ ⊤) ∧
    Summable (fun τ : G.Derivation s =>
      τ.prob P * (Real.log (τ.prob P) - Real.log (τ.prob Q))) ∧
    (∀ R : V, VisitKL.rowKL G P Q R = G.pricedAvg P R (G.logRatioStat P Q R)) ∧
    VisitKL.treeDivergence G s P Q =
      ∑ R : V, (LawVisitation.visits P s R).toReal * VisitKL.rowKL G P Q R := by
  exact LawVisitation.treeDivergence_eq_sum_visits_rowKL hP hsub hQ s

/-- **E-II-43(c), the cross expected charges** (II.43(c) at II.30(a)). At every proper subcritical
law `Q` (a pricing output at a charge `γ` among them), every production function `γ′` and every
start `s`: `v^Q_s` is finite, `d^{γ′}(R) = ⟨γ′⟩^Q_R`, and `Γ̄^{γ′}_Q(s) = ((I − M_Q)^{-1} d^{γ′})(s)
= Σ_R v^Q_s(R) ⟨γ′⟩^Q_R`.

Reading: `γ′` is `B`; `Γ̄^{γ′}_Q = G.expectedCharge B Q` (the Neumann solve of `M_Q` against
`d^{γ′}`), `d^{γ′} = G.chargePerNode B Q`, as in `cross_reading_output`; `⟨γ′⟩^Q_R = G.pricedAvg Q R
(B R)`; `v^Q_s` as in
`treeDivergence_eq_sum_visits_rowKL`. Widened: `Q` any proper subcritical law (a pricing
output `P.output`, a cut law, a mask's output), `B` any real production function (a positive charge
among them). -/
theorem expectedCharge_eq_sum_visits {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (B : G.ProdFun) (s : V) :
    (∀ R : V, LawVisitation.visits Q s R ≠ ⊤) ∧
    (∀ R : V, G.chargePerNode B Q R = G.pricedAvg Q R (B R)) ∧
    G.expectedCharge B Q s = ∑ R : V,
        (LawVisitation.visits Q s R).toReal * G.pricedAvg Q R (B R) := by
  exact LawVisitation.expectedCharge_eq_sum_visits hQ hsub B s

/-- **E-II-43(c), the exchange rate** (II.43(c) at II.36(a)). At every proper subcritical law `Q`,
every two
production functions `γ`, `γ′` and every start `s`:
`xr_{γ→γ′} = (Σ_R v^Q_s(R) ⟨γ′⟩^Q_R) / (Σ_R v^Q_s(R) ⟨γ⟩^Q_R)`, with `v^Q_s` finite.

Reading: `γ`, `γ′` are `A`, `B`; `xr_{γ→γ′} = G.exchangeRate Q A B s` (the ratio of the cross
expected charges, as in `exchangeRate_eq_div_one_sub_meanMatrix_inv`); other readings as
`expectedCharge_eq_sum_visits`. Division is `ℝ`'s (the clause's charges are positive, where the
denominator is positive, `entropyRatePerCharge_eq_derivationEntropy_div`); the identity holds for
every `A`, `B`, the junk `x / 0 = 0` being read identically on both sides. Widened: `Q`
any proper subcritical law, `A`, `B` any real production functions. -/
theorem exchangeRate_eq_div_sum_visits {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (A B : G.ProdFun)
    (s : V) :
    (∀ R : V, LawVisitation.visits Q s R ≠ ⊤) ∧
    G.exchangeRate Q A B s =
      (∑ R : V, (LawVisitation.visits Q s R).toReal * G.pricedAvg Q R (B R)) /
        ∑ R : V, (LawVisitation.visits Q s R).toReal * G.pricedAvg Q R (A R) := by
  exact LawVisitation.exchangeRate_eq_div_sum_visits hQ hsub A B s

/-- **E-II-43(c), the code length** (II.43(c) at II.36(b)). Stated at the general charge; the
unit-charge instance is the case `γ = unitCharge`
(`codeLengthCharge_eq_codeLengthChargeOn_unitCharge`). At every proper subcritical law `Q`, every
strictly positive `Q′` on the skeleton, every charge `γ` and every start `s`: `v^Q_s` is finite,
the cross expected charge at the code-length charge is
`𝔼_Q[Γ_{γ+γ^code_{Q′}}] = Σ_R v^Q_s(R) ⟨γ + γ^code_{Q′}⟩^Q_R`, and the nats `Q` wastes in `Q′`'s
code are `KL_s(Q ‖ Q′) = Σ_R v^Q_s(R) (⟨γ + γ^code_{Q′}⟩^Q_R − ⟨γ⟩^Q_R − ⟨code⟩^Q_R)`, the
visit-weighted form of `𝔼_Q[Γ_{γ+γ^code_{Q′}}] − 𝔼_Q[Γ_γ] − H(s)`.

Reading: `γ + γ^code_{Q′} = G.codeLengthChargeOn γ Q′`, `code = G.codeStat Q`; the cross
expected charge is `G.expectedCharge (G.codeLengthChargeOn γ Q′) Q s` (as in
`expectedCharge_codeLengthCharge_eq_add_treeDivergence`); `KL_s = VisitKL.treeDivergence G s Q Q′`;
other readings as `expectedCharge_eq_sum_visits`. `γ` is any real production function (as `B` in
`expectedCharge_eq_sum_visits`; a positive charge among them, where
`isPositiveCharge_codeLengthChargeOn` makes the code-length charge positive): wider. `Q′` is only
required strictly positive (the clause's `Q′` is a strictly positive law: wider). -/
theorem treeDivergence_eq_sum_visits_codeLengthChargeOn {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (Q' : G.ProdFun)
    (hQ' : G.IsPositiveLaw Q') (γ : G.ProdFun) (s : V) :
    (∀ R : V, LawVisitation.visits Q s R ≠ ⊤) ∧
    G.expectedCharge (G.codeLengthChargeOn γ Q') Q s =
      ∑ R : V, (LawVisitation.visits Q s R).toReal *
        G.pricedAvg Q R (G.codeLengthChargeOn γ Q' R) ∧
    VisitKL.treeDivergence G s Q Q' =
      ∑ R : V, (LawVisitation.visits Q s R).toReal *
        (G.pricedAvg Q R (G.codeLengthChargeOn γ Q' R) - G.pricedAvg Q R (γ R) -
          G.pricedAvg Q R (G.codeStat Q R)) := by
  exact LawVisitation.treeDivergence_eq_sum_visits_codeLengthChargeOn hQ hsub hQ' γ s

/-- **E-II-43(c), pointing** (II.43(c) at II.41(a)).
At every proper law `Q` on a skeleton and every start `s`: the row expectation of
`𝟙` is `1` at every rule, and the pointed derivations from `s` have total mass
`𝔼_Q|τ| = Σ_τ Q(τ) |τ| = Σ_R v^Q_s(R) ⟨𝟙⟩^Q_R` in `[0, ∞]`.

Reading: `|τ| = DerivationLaw.nodeCount τ` (as `hasSum_prob_mul_visitCount_eq_treeLawVisitation`),
the total mass of the pointed derivations is the derivation sum `Σ_τ Q(τ)|τ|` in `[0, ∞]` (`Q(τ)`
through `ENNReal.ofReal`); `𝟙 = G.unitCharge`; `v^Q_s` as in `uses_eq_visits_mul`.
No finishing hypothesis: at `f ≡ 1` the identity is the sum over `R` of `Σ_τ Q(τ) N_R(τ)`,
which holds at every proper law
(the witnesses of `witness_lawVisitsFinishing_uses_ne_visits_mul` fail production by production, not
summed over a rule's productions): wider than II.43(a). The real reading `Σ_R treeLawVisitation` of
`hasSum_prob_mul_visitCount_eq_treeLawVisitation` follows at a subcritical law through
`toReal_visits_eq_treeLawVisitation_of_isSubcriticalLaw`. -/
theorem tsum_prob_mul_nodeCount_eq_sum_visits {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (s : V) :
    (∀ R : V, G.pricedAvg Q R (G.unitCharge R) = 1) ∧
    ∑' τ : G.Derivation s,
        ENNReal.ofReal (τ.prob Q) * (DerivationLaw.nodeCount τ : ENNReal) =
      ∑ R : V, LawVisitation.visits Q s R * ENNReal.ofReal (G.pricedAvg Q R (G.unitCharge R)) := by
  exact LawVisitation.tsum_prob_mul_nodeCount_eq_sum_visits hQ s

/-! ### II.56 — instances of the multiplicative contract (I.D19, I.D20)

The multiplicative contract: the sum over the derivations of a weight multiplied along the
productions is a tree total, the least solution of a tree system (E-I-33). -/

/-- **E-II-56(a), the powered sums are a tree total** (II.56(a); II.D7 with I.D19; the
multiplicative contract at `w(p) = P(p|R)^k`). For rows `Q ≥ 0`, at every real order `k` and every
rule `R`: `Y_k(R) = Σ_{τ∈Der(R)} Q(τ)^k` is the tree total `Z_w(R)` at the table `w(p) = Q(p|R)^k`.

Reading: `Y_k = G.poweredSum Q k` (as `poweredSum_least_fixedPoint_poweredStep`; at a priced grammar
`P.poweredSum k` unfolds to it at `Q = P.output`); the table is `fun T p => ENNReal.ofReal (Q T p) ^
k` (`ENNReal.rpow`, the conventions of `poweredSum`: `0^0 = 1`, `0^k = ∞` for `k < 0`); `Z_w =
TreeSystem.treeTotal`. The clause's `P` is a pricing output (proper, strictly positive); the
identity reads only `0 ≤ Q`, at every real `k`, on every skeleton: wider. -/
theorem poweredSum_eq_treeTotal {V : Type*} [Fintype V] (G : Skeleton V) (Q : G.ProdFun)
    (hQ : ∀ T (p : G.Production T), 0 ≤ Q T p) :
    ∀ (k : ℝ) (R : V),
      G.poweredSum Q k R = TreeSystem.treeTotal (fun T p => ENNReal.ofReal (Q T p) ^ k) R := by
  exact fun k R => TreeSystem.poweredSum_eq_treeTotal Q hQ k R

/-- **E-II-56(b), the powered system is the tree system** (II.56(b); II.11(a): I.33(a)–(b) at `w(p)
= P(p|R)^k`). For every rows `Q` and every real order `k`: the powered operator is the tree operator
`T_w` at the table `w(p) = Q(p|R)^k`, and the powered iteration from zero is the tree iteration from
zero.

Reading: the powered operator is `G.poweredStep Q k`, its iterates `G.poweredIter Q k t` (as in
`poweredSum_least_fixedPoint_poweredStep`); `T_w = TreeSystem.treeStep`; the table as in
`poweredSum_eq_treeTotal`; with `poweredSum_eq_treeTotal`, II.11(a)'s three claims (`Y_k` solves the
system, is its least solution, is the supremum of the iteration from zero) are `treeStep_treeTotal`,
`treeTotal_eq_iSup_iterate_and_least` read at this table. Wider: every real `k` (the clause reads `k
≥ 0`), any rows (the operator identity reads no sign), every skeleton. -/
theorem poweredStep_eq_treeStep_iterate {V : Type*} [Fintype V] (G : Skeleton V) (Q : G.ProdFun) :
    ∀ k : ℝ,
      (∀ Y : V → ENNReal,
        G.poweredStep Q k Y = TreeSystem.treeStep (fun T p => ENNReal.ofReal (Q T p) ^ k) Y) ∧
      ∀ t : ℕ, G.poweredIter Q k t =
        (TreeSystem.treeStep (fun T p => ENNReal.ofReal (Q T p) ^ k))^[t] 0 := by
  exact fun k => ⟨fun Y => TreeSystem.poweredStep_eq_treeStep Q k Y,
    fun t => TreeSystem.poweredIter_eq_iterate_treeStep Q k t⟩

/-- **E-II-56(c), the two-law powered sums are a tree total** (II.56(c); II.D14 with I.D19; the
multiplicative contract at `w(p) = P(p|R)^α Q(p|R)^{1−α}` on the productions `P` uses, `0`
elsewhere). For rows `P, Q ≥ 0`, at every real order `α` and every rule `R`: `Z^{(α)}(R) =
Σ_{τ∈Der(R)} P(τ)^α Q(τ)^{1−α}` (a derivation `P` does not reach counting `0`) is the tree total at
that table, and the two-law powered operator is the tree operator at it.

Reading: `Z^{(α)} = G.twoLawPoweredSum P Q α` (as
`twoLawPoweredSum_least_fixedPoint_twoLawPoweredStep`), its operator `G.twoLawPoweredStep P Q α`;
the table is `fun T p => if 0 < P T p then ENNReal.ofReal (P T p) ^ α * ENNReal.ofReal (Q T p) ^ (1
− α) else 0`, the library production factor `G.twoLawFactor P Q
α` written out (`twoLawFactor_eq`); "a production `P` uses" is `0 <
P(p|R)`. The mask case of II.D14 (`P` with zeros) is included. The clause's `P`, `Q` are pricing
outputs (`Q` strictly positive); the identity reads only `0 ≤ P` and `0 ≤ Q`, at every real `α`, on
every skeleton: wider. -/
theorem twoLawPoweredSum_eq_treeTotal_treeStep {V : Type*} [Fintype V] (G : Skeleton V) (P Q :
    G.ProdFun)
    (hP : ∀ T (p : G.Production T), 0 ≤ P T p) (hQ : ∀ T (p : G.Production T), 0 ≤ Q T p) :
    ∀ α : ℝ,
      (∀ R : V, G.twoLawPoweredSum P Q α R =
        TreeSystem.treeTotal (fun T p => if 0 < P T p then
          ENNReal.ofReal (P T p) ^ α * ENNReal.ofReal (Q T p) ^ (1 - α) else 0) R) ∧
      ∀ Y : V → ENNReal, G.twoLawPoweredStep P Q α Y =
        TreeSystem.treeStep (fun T p => if 0 < P T p then
          ENNReal.ofReal (P T p) ^ α * ENNReal.ofReal (Q T p) ^ (1 - α) else 0) Y := by
  exact fun α => ⟨fun R => TreeSystem.twoLawPoweredSum_eq_treeTotal P Q hP hQ α R,
    fun Y => TreeSystem.twoLawPoweredStep_eq_treeStep P Q α Y⟩

/-- **E-II-56(d), the charged powered system is a tree system** (II.56(d); II.D19 with I.D19; the
multiplicative contract at `w(p) = P(p|R)^β e^{−z γ′(p)}`). For rows `Q ≥ 0`, every production
function `γ′`, every real order `β`, rate `z` and rule `R`:
`Z^{γ′}_{β,z}(R) = Σ_τ Q(τ)^β e^{−z Γ_{γ′}(τ)}` is the tree total at the table
`w(p) = Q(p|R)^β e^{−z γ′(p)}`, and the charged powered operator is the tree operator at it.

Reading: `γ′` is `B`; `Z^{γ′}_{β,z} = G.chargedPoweredSum Q B β z` (as
`chargedPoweredSum_least_fixedPoint_chargedPoweredStep`), its operator `G.chargedPoweredStep Q B β
z`; the table is `fun T p => ENNReal.ofReal (Q T p) ^ β * ENNReal.ofReal (Real.exp (-(z * B T p)))`.
The clause's `P` is a pricing output and `γ′` a positive charge; the identity reads only `0 ≤ Q`, at
every real `β`, `z` and every real `B`, on every skeleton: wider. -/
theorem chargedPoweredSum_eq_treeTotal_treeStep {V : Type*} [Fintype V] (G : Skeleton V) (Q B :
    G.ProdFun)
    (hQ : ∀ T (p : G.Production T), 0 ≤ Q T p) :
    ∀ β z : ℝ,
      (∀ R : V, G.chargedPoweredSum Q B β z R =
        TreeSystem.treeTotal (fun T p =>
          ENNReal.ofReal (Q T p) ^ β * ENNReal.ofReal (Real.exp (-(z * B T p)))) R) ∧
      ∀ Y : V → ENNReal, G.chargedPoweredStep Q B β z Y =
        TreeSystem.treeStep (fun T p =>
          ENNReal.ofReal (Q T p) ^ β * ENNReal.ofReal (Real.exp (-(z * B T p)))) Y := by
  exact fun β z => ⟨fun R => TreeSystem.chargedPoweredSum_eq_treeTotal Q B hQ β z R,
    fun Y => TreeSystem.chargedPoweredStep_eq_treeStep Q B β z Y⟩

/-- **E-II-56(e), the charge census is a tree total** (II.56(e); II.D20 with I.D19; the
multiplicative contract at `w(p) = e^{−θγ(p)}`, reading no law). For every production function `γ`,
every real `θ` and every rule `R`: `Z^γ_θ(R) = Σ_{τ∈Der(R)} e^{−θ Γ_γ(τ)}` is the tree total at the
table `w(p) = e^{−θγ(p)}`.

Reading: `Z^γ_θ = G.chargeCensus γ θ` (as `maxEntropy_existsUnique`); the table is
`fun T p => ENNReal.ofReal (Real.exp (-(θ * γ T p)))`. The clause's `γ` is a positive charge on
an admissible grammar; the identity holds for every real `γ`, every `θ`, every skeleton: wider. -/
theorem chargeCensus_eq_treeTotal {V : Type*} [Fintype V] (G : Skeleton V) (γ : G.ProdFun) :
    ∀ (θ : ℝ) (R : V),
      G.chargeCensus γ θ R =
        TreeSystem.treeTotal (fun T p => ENNReal.ofReal (Real.exp (-(θ * γ T p)))) R := by
  exact fun θ R => TreeSystem.chargeCensus_eq_treeTotal γ θ R

/-- **E-II-56(f), the tree Jacobian at `𝟙` is the powered matrix** (II.56(f); I.34(a) reads it at
`y = 𝟙 ≤ Y_β`, whose tree Jacobian is `M_β`, I.D20). For rows `Q ≥ 0`: at every real order `β`, the
tree Jacobian of the table `w(p) = Q(p|R)^β` at the unit point is the powered transfer matrix `M_β`;
and at a proper law, at every rule `R` from which a derivation finishes with probability one, `1 ≤
Y_β(R)` for every order `β ≤ 1`.

Reading: the tree Jacobian is `TreeSystem.treeJacobian` (I.D20) at the table of
`poweredSum_eq_treeTotal` and `y = fun _ => 1`; `M_β = G.poweredMatrix Q β` (as
`poweredSum_eq_top_of_one_le_componentRadius_criterion`; `Real.rpow`, whose conventions agree with
the `ENNReal` table read through `toReal` at `Q ≥ 0`); `Y_β = G.poweredSum Q β` (equal to the tree
total by `poweredSum_eq_treeTotal`), so `1 ≤ Y_β` is the hypothesis `ofReal (y S) ≤ Z_w(S)` of
`exists_treeTotal_eq_top_of_one_lt_componentRadius` at `y = 𝟙`; "finishes with probability one" is
`LawVisitation.finishProb Q R = 1` (every rule at a subcritical law,
`finishProb_eq_one_of_isSubcriticalLaw`). Widened from `β ∈ (0, 1)` at a pricing output: every real
`β` for the matrix, every `β ≤ 1` for the bound. -/
theorem treeJacobian_one_rpow_eq_poweredMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) :
    (∀ β : ℝ, TreeSystem.treeJacobian (fun T p => ENNReal.ofReal (Q T p) ^ β) (fun _ => 1) =
      G.poweredMatrix Q β) ∧
    ∀ R : V, LawVisitation.finishProb Q R = 1 → ∀ β : ℝ, β ≤ 1 → 1 ≤ G.poweredSum Q β R := by
  exact ⟨TreeSystem.treeJacobian_one_rpow Q hQ.1, fun _ hR _ hβ =>
      G.one_le_poweredSum_of_finishProb_eq_one hQ hR hβ⟩

/-- **E-II-56(g), the two-law tree Jacobian** (II.56(g); II.33(b): I.34(b) for the two-law powered
system, whose tree Jacobian at a point `≥ 𝟙` dominates `M^{(α)}`). For rows `P` and `Q ≥ 0`, at
every real order `α`, with `w` the table of `twoLawPoweredSum_eq_treeTotal_treeStep`: the tree
Jacobian of `w` at `𝟙` is the two-law mean matrix read with the mask's convention; when `P` is
strictly positive it is `M^{(α)}(R, S) = Σ_p P(p|R)^α Q(p|R)^{1−α} c_p(S)`; and at every point `y ≥
𝟙` the tree Jacobian of `w` at `y` dominates the one at `𝟙` entrywise.

Reading: the tree Jacobian is `TreeSystem.treeJacobian` (I.D20); the mask-convention matrix is the
matrix of `maskTwoLawRadius_criterion`, `G.meanMatrix (fun R p => (G.twoLawFactor P Q α R
p).toReal)`; the strictly positive matrix is that of `twoLawRadius_criterion`, `G.meanMatrix (fun R
p => P R p ^ α * Q R p ^ (1 − α))` (real powers), "strictly positive" being `G.IsPositiveLaw P`; "`y
≥ 𝟙`" is `1 ≤ y S` at every rule (the clause applies it at `y = Z^{(α)}`, finite and `≥ 1` there by
`one_le_twoLawPoweredSum_of_isDrawnRows`). Widened: any rows `P`, any `Q ≥ 0`, every
real `α`, every skeleton. -/
theorem treeJacobian_one_twoLaw_eq_meanMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (P Q : G.ProdFun) (hQ : ∀ T (p : G.Production T), 0 ≤ Q T p) :
    ∀ α : ℝ,
      TreeSystem.treeJacobian (fun T p => if 0 < P T p then
          ENNReal.ofReal (P T p) ^ α * ENNReal.ofReal (Q T p) ^ (1 - α) else 0) (fun _ => 1) =
        G.meanMatrix (fun R p => (G.twoLawFactor P Q α R p).toReal) ∧
      (G.IsPositiveLaw P →
        TreeSystem.treeJacobian (fun T p => if 0 < P T p then
            ENNReal.ofReal (P T p) ^ α * ENNReal.ofReal (Q T p) ^ (1 - α) else 0) (fun _ => 1) =
          G.meanMatrix (fun R p => P R p ^ α * Q R p ^ (1 - α))) ∧
      ∀ y : V → ℝ, (∀ S, 1 ≤ y S) → ∀ R S : V,
        TreeSystem.treeJacobian (fun T p => if 0 < P T p then
            ENNReal.ofReal (P T p) ^ α * ENNReal.ofReal (Q T p) ^ (1 - α) else 0) (fun _ => 1) R S ≤
          TreeSystem.treeJacobian (fun T p => if 0 < P T p then
            ENNReal.ofReal (P T p) ^ α * ENNReal.ofReal (Q T p) ^ (1 - α) else 0) y R S := by
  exact fun _ => ⟨TreeSystem.treeJacobian_one _, fun hP =>
      TreeSystem.treeJacobian_one_twoLaw_of_isPositiveLaw hP hQ _, fun _ hy =>
      TreeSystem.treeJacobian_one_le hy⟩

/-- **E-II-56(h), the Jacobian of the powered system is the tree Jacobian** (II.56(h); II.38(b): the
dressed matrix is similar to the Jacobian of the powered system at its least solution, the tree
Jacobian, I.D20). For rows `Q ≥ 0`, at every real order `β` and every point `y` positive at every
rule: the Jacobian of the powered system that `isSubcriticalLaw_escortRows_of_discoveryExponent_lt`
conjugates (the census Jacobian at the variable `z = 1` of the rows `Q^β`) is the tree Jacobian of
the table `w(p) = Q(p|R)^β` at `y`.

Reading: the census Jacobian is the library `Skeleton.censusJacobian G (fun R p => Q R p ^ β)
1 y` of `isSubcriticalLaw_escortRows_of_discoveryExponent_lt` (entries `Σ_p Q(p|R)^β Π_T
y(T)^{c_p(T)} c_p(S) / y(S)`); the tree Jacobian is `TreeSystem.treeJacobian` at the table of
`poweredSum_eq_treeTotal`; `y > 0` is needed by the clause (the census form divides by `y(S)`), and
the clause reads it at `y = Y_β`, positive and finite above `β*`. Wider: any `Q ≥ 0`, every real
`β`, every positive point, every skeleton. -/
theorem censusJacobian_rpow_eq_treeJacobian {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (Q : G.ProdFun) (hQ : ∀ T (p : G.Production T), 0 ≤ Q T p) :
    ∀ (β : ℝ) (y : V → ℝ), (∀ S, 0 < y S) →
      Skeleton.censusJacobian G (fun R p => Q R p ^ β) 1 y =
        TreeSystem.treeJacobian (fun T p => ENNReal.ofReal (Q T p) ^ β) y := by
  exact fun β _ hy => TreeSystem.censusJacobian_rpow_eq_treeJacobian Q hQ β hy

/-! ### II.44 — the additive contract under a bracket: enclosures that close

Shared readings of this section (each statement's `Reading:` repeats the ones it uses). A bracket
is a
subsolution `Γ̄^lo` and a supersolution `Γ̄^hi` of the charge system (`G.IsSubsolution`,
`G.IsSupersolution` at the priced grammar's charge and shares; I.11); its row bounds are
`P̲ = P.rowLo Γ̄^lo Γ̄^hi` and `P̄ = P.rowHi Γ̄^lo Γ̄^hi` (II.34(c): read from charge, shares and
bracket); `M̲ = G.meanMatrix P̲`, `M̄ = G.meanMatrix P̄`, `M = G.meanMatrix P.output`; the Neumann
solves at `𝟙_s` are `v̲_s = G.treeLawVisitation P̲ s`, `v̄_s = G.treeLawVisitation P̄ s` (junk `0`
off summability, so each is paired with its `HasSum` or read under a hypothesis giving it); the true
visitation `v_s` is the one visitation `LawVisitation.visits P.output s` (II.42), read in `ℝ`
through `ENNReal.toReal` beside its finiteness; a checked vector is `z > 0`, `ρ^hi < 1` with
`M̄ z ≤ ρ^hi z` (the binder `ϑ`); the two ends of a visit-weighted sum are `encloseLo v̲ v̄ φ̲` and
`encloseHi v̲ v̄ φ̄` (`Σ_R min(v̲ φ̲, v̄ φ̲)`, `Σ_R max(v̲ φ̄, v̄ φ̄)`). "Along any brackets" is a
filter `l` on an index type `ι` (sequences are `l = atTop` on `ℕ`; a filter is the general form and
the one the library bracket limits use, `PricedGrammar.tendsto_bracket_rows`). Productivity is not
assumed. The cut-law arm (II.44(f)) is the `visits_bracket_enclosure_drawnRows…` family; (b) is
stated once at the rows of every drawn law (`IsDrawnRows`), which covers both arms. -/

/-- **E-II-44(a)** (II.44(a), with I.11, II.34(c), II.42(c)). At every priced grammar and start
`s`, a subsolution `Γ̄^lo` and a supersolution `Γ̄^hi`
give the row bounds `P̲ ≤ P ≤ P̄` with mean matrices `M̲`, `M̄` and Neumann solves `v̲_s`, `v̄_s` at
`𝟙_s`. The lower solve exists at every bracket, `v_s` is finite and `0 ≤ v̲_s ≤ v_s`;
`ρ(M) ≤ ρ(M̄)`; and if some `z > 0` and `ρ^hi < 1` have `M̄ z ≤ ρ^hi z` (checkable without `Γ̄`),
then `ρ(M̄) ≤ ρ^hi`, the upper solve exists and `v_s ≤ v̄_s`.

Reading: the section's shared readings; `ρ` is `spectralRadius ℂ` of the complexified matrix (as in
`IsSubcriticalLaw`), `ρ^hi` read as `ENNReal.ofReal ϑ`. Only the upper half reads a checked vector:
`v̲_s` exists at every bracket (`M̲ ≤ M`), and the lower half and `ρ(M) ≤ ρ(M̄)` (entrywise `M ≤
M̄`, both nonnegative) are stated without one. -/
theorem visits_bracket_enclosure {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.PricedGrammar) (s : V) (Γlo Γhi : V → ℝ)
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi) :
    (HasSum (fun k : ℕ => ((G.meanMatrix (P.rowLo Γlo Γhi))ᵀ ^ k) *ᵥ (Pi.single s 1 : V → ℝ))
        (G.treeLawVisitation (P.rowLo Γlo Γhi) s) ∧
      ∀ R : V, LawVisitation.visits P.output s R ≠ ⊤ ∧
        0 ≤ G.treeLawVisitation (P.rowLo Γlo Γhi) s R ∧
        G.treeLawVisitation (P.rowLo Γlo Γhi) s R ≤ (LawVisitation.visits P.output s R).toReal) ∧
    spectralRadius ℂ ((G.meanMatrix P.output).map Complex.ofReal) ≤
      spectralRadius ℂ ((G.meanMatrix (P.rowHi Γlo Γhi)).map Complex.ofReal) ∧
    ∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (P.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      spectralRadius ℂ ((G.meanMatrix (P.rowHi Γlo Γhi)).map Complex.ofReal) ≤
          ENNReal.ofReal ϑ ∧
        HasSum
          (fun k : ℕ => ((G.meanMatrix (P.rowHi Γlo Γhi))ᵀ ^ k) *ᵥ (Pi.single s 1 : V → ℝ))
          (G.treeLawVisitation (P.rowHi Γlo Γhi) s) ∧
        ∀ R : V,
          (LawVisitation.visits P.output s R).toReal ≤ G.treeLawVisitation (P.rowHi Γlo Γhi) s R
              := by
  exact PricedGrammar.visits_bracket_enclosure P s Γlo Γhi hlo hhi

/-- **E-II-44(a), the affine checks** (II.44(a), last sentence). At every priced grammar,
start `s` and bracket: `v_s` is finite; any `x ≥ 0` with `𝟙_s + M̄ᵀ x ≤ x` lies above `v_s`, and
any `y ≥ 0` with `y ≤ 𝟙_s + M̲ᵀ y` lies below it.

Reading: the section's shared readings; `𝟙_s = Pi.single s 1`; the inequalities are coordinatewise.
No checked vector is assumed. -/
theorem visits_bracket_affine_checks {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.PricedGrammar) (s : V) (Γlo Γhi : V → ℝ)
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi) :
    (∀ R : V, LawVisitation.visits P.output s R ≠ ⊤) ∧
    (∀ x : V → ℝ, (∀ R, 0 ≤ x R) →
      (∀ R, (Pi.single s 1 : V → ℝ) R + ((G.meanMatrix (P.rowHi Γlo Γhi))ᵀ *ᵥ x) R ≤ x R) →
      ∀ R, (LawVisitation.visits P.output s R).toReal ≤ x R) ∧
    ∀ y : V → ℝ, (∀ R, 0 ≤ y R) →
      (∀ R, y R ≤ (Pi.single s 1 : V → ℝ) R + ((G.meanMatrix (P.rowLo Γlo Γhi))ᵀ *ᵥ y) R) →
      ∀ R, y R ≤ (LawVisitation.visits P.output s R).toReal := by
  exact PricedGrammar.visits_bracket_affine_checks P s Γlo Γhi hlo hhi

/-- **E-II-44(b)** (II.44(b)). At every drawn law (a pricing output, or the drawn rows on `G` of a
cut pricing: II.44(f)) and start `s`, for any numbers per rule `φ̲_R ≤ φ_R ≤ φ̄_R` (either sign) and
any `0 ≤ v̲ ≤ v_s ≤ v̄`: `v_s` is finite and `Σ_R min(v̲(R) φ̲_R, v̄(R) φ̲_R) ≤ Σ_R v_s(R) φ_R ≤ Σ_R
max(v̲(R) φ̄_R, v̄(R) φ̄_R)`.

Reading: `φ : V → ℝ` is any number per rule; the clause's reading of the row at `R`,
`φ_R(P(·|R))`, is the instance `φ R = F R (Q R)` for any `F : ∀ R, (G.Production R → ℝ) → ℝ`, so the
statement is as wide. The ends are `encloseLo v̲ v̄ φ̲`, `encloseHi v̲ v̄ φ̄`; `v_s` is
`LawVisitation.visits Q s` read through `ENNReal.toReal` beside its finiteness; the law ranges
over `IsDrawnRows`. -/
theorem visitWeighted_enclosure_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (s : V)
    (φ φlo φhi vLo vHi : V → ℝ) (hφ : ∀ R, φlo R ≤ φ R ∧ φ R ≤ φhi R)
    (hv : ∀ R, 0 ≤ vLo R ∧ vLo R ≤ (LawVisitation.visits Q s R).toReal ∧
      (LawVisitation.visits Q s R).toReal ≤ vHi R) :
    (∀ R : V, LawVisitation.visits Q s R ≠ ⊤) ∧
    encloseLo vLo vHi φlo ≤ ∑ R, (LawVisitation.visits Q s R).toReal * φ R ∧
    ∑ R, (LawVisitation.visits Q s R).toReal * φ R ≤ encloseHi vLo vHi φhi := by
  exact Skeleton.visitWeighted_enclosure_of_isDrawnRows hQ s φ φlo φhi vLo vHi hφ hv

/-- **E-II-44(c)** (II.44(c)). At every priced grammar and
start `s`, for two brackets with the second narrower (`Γ̄^lo ≤ Γ̄^lo′`, `Γ̄^hi′ ≤ Γ̄^hi`): the
narrower bracket gives narrower row bounds (`P̲ ≤ P̲′`, `P̄′ ≤ P̄`) and a larger lower visitation
bound (`v̲_s ≤ v̲′_s`); and given a checked vector `z`, `ρ^hi` for the wider bracket, it is a
checked vector for the narrower one and `v̄′_s ≤ v̄_s`.

Reading: the section's shared readings at both brackets. The lower visitation bounds need no
checked vector (both exist at every bracket, `visits_bracket_enclosure`): stated without one,
wider. -/
theorem bracket_treeLawVisitation_mono {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.PricedGrammar) (s : V) (Γlo Γhi Γlo' Γhi' : V → ℝ)
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi)
    (hlo' : G.IsSubsolution P.charge P.shares Γlo')
    (hhi' : G.IsSupersolution P.charge P.shares Γhi')
    (hl : ∀ R, Γlo R ≤ Γlo' R) (hh : ∀ R, Γhi' R ≤ Γhi R) :
    (∀ (R : V) (p : G.Production R), P.rowLo Γlo Γhi R p ≤ P.rowLo Γlo' Γhi' R p ∧
      P.rowHi Γlo' Γhi' R p ≤ P.rowHi Γlo Γhi R p) ∧
    (∀ R : V, G.treeLawVisitation (P.rowLo Γlo Γhi) s R ≤ G.treeLawVisitation (P.rowLo Γlo' Γhi') s
        R) ∧
    ∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (P.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      (∀ R, (G.meanMatrix (P.rowHi Γlo' Γhi') *ᵥ z) R ≤ ϑ * z R) ∧
      ∀ R : V,
        G.treeLawVisitation (P.rowHi Γlo' Γhi') s R ≤ G.treeLawVisitation (P.rowHi Γlo Γhi) s R
            := by
  exact PricedGrammar.bracket_treeLawVisitation_mono P s _ _ _ _ hlo hhi hlo' hhi' hl hh

/-- **E-II-44(d)** (II.44(d)). At every priced grammar and start
`s`, along any brackets `(Γ̄^lo_i, Γ̄^hi_i)` with `Γ̄^hi_i − Γ̄^lo_i → 0`, and any row enclosures
`φ̲_i`, `φ̄_i` tending at every rule to the numbers `φ_R`: a checked vector exists eventually; both
ends of (a) tend to the true visitation (`v̲_{s,i} → v_s`, `v̄_{s,i} → v_s`); and both ends of (b)
tend to `Σ_R v_s(R) φ_R`. No checked vector is assumed along the way.

Reading: the section's shared readings at each bracket of the family; "along any brackets" is a
filter `l` on an index type `ι` (wider than sequences, which are `l = atTop`); `φ` is any number
per rule (the true row reading among them, as `visitWeighted_enclosure_of_isDrawnRows`). Off a
checked vector `v̄_{s,i}` may be the junk `0`; the limit reads it eventually, where the checked
vector exists. That (b)'s ends at `i` enclose the sum when `φ̲_i ≤ φ ≤ φ̄_i` is
`visitWeighted_enclosure_of_isDrawnRows`, not repeated. -/
theorem bracket_enclosures_close {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.PricedGrammar) (s : V) {ι : Type*} (l : Filter ι)
    (Γlo Γhi : ι → V → ℝ) (hlo : ∀ i, G.IsSubsolution P.charge P.shares (Γlo i))
    (hhi : ∀ i, G.IsSupersolution P.charge P.shares (Γhi i))
    (hclose : Tendsto (fun i => Γhi i - Γlo i) l (𝓝 0)) (φ : V → ℝ) (φlo φhi : ι → V → ℝ)
    (hφlo : ∀ R, Tendsto (fun i => φlo i R) l (𝓝 (φ R)))
    (hφhi : ∀ R, Tendsto (fun i => φhi i R) l (𝓝 (φ R))) :
    (∀ᶠ i in l, ∃ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) ∧ ϑ < 1 ∧
      ∀ R, (G.meanMatrix (P.rowHi (Γlo i) (Γhi i)) *ᵥ z) R ≤ ϑ * z R) ∧
    (∀ R : V, LawVisitation.visits P.output s R ≠ ⊤) ∧
    (∀ R : V,
      Tendsto (fun i => G.treeLawVisitation (P.rowLo (Γlo i) (Γhi i)) s R) l
        (𝓝 (LawVisitation.visits P.output s R).toReal) ∧
      Tendsto (fun i => G.treeLawVisitation (P.rowHi (Γlo i) (Γhi i)) s R) l
        (𝓝 (LawVisitation.visits P.output s R).toReal)) ∧
    Tendsto (fun i => encloseLo (G.treeLawVisitation (P.rowLo (Γlo i) (Γhi i)) s)
        (G.treeLawVisitation (P.rowHi (Γlo i) (Γhi i)) s) (φlo i)) l
      (𝓝 (∑ R, (LawVisitation.visits P.output s R).toReal * φ R)) ∧
    Tendsto (fun i => encloseHi (G.treeLawVisitation (P.rowLo (Γlo i) (Γhi i)) s)
        (G.treeLawVisitation (P.rowHi (Γlo i) (Γhi i)) s) (φhi i)) l
      (𝓝 (∑ R, (LawVisitation.visits P.output s R).toReal * φ R)) := by
  exact P.bracket_enclosures_close s hlo hhi hclose hφlo hφhi

/-! #### II.44(e) — the instances, each with a row enclosure that closes with the rows

Each instance states, at one bracket: the row enclosure (valid at every rule); the library
quantity between the two ends computed from the bracket (`v̲_s`, `v̄_s` of (a) under a checked
vector, the row enclosure as `φ̲`, `φ̄`); and, along any brackets closing (a filter, as
`bracket_enclosures_close`), the row enclosure's ends tending to the true row value at every rule —
so (d) closes the totals. -/

/-- **E-II-44(e), every statistic's mean** (II.44(e) at II.43(b)). At every priced
grammar, start `s`, (signed) statistic `f` and bracket: per row
`Σ_p (P̲ f⁺ − P̄ f⁻) ≤ ⟨f⟩_R ≤ Σ_p (P̄ f⁺ − P̲ f⁻)`; given a checked vector, `X^f_s` is integrable
and `𝔼[X^f_s]` lies between the two ends built from `v̲_s`, `v̄_s` and these row ends; along any
closing brackets both row ends tend to `⟨f⟩_R`.

Reading: the section's shared readings; `f⁺ = max f 0`, `f⁻ = max (−f) 0`;
`⟨f⟩_R = G.pricedAvg P.output R (f R)`; `𝔼[X^f_s] = P.statMean f s` (junk-free beside the
`Integrable` conjunct); the closing family is `(Γl i, Γh i)` along `l`. -/
theorem statMean_bracket_rows_total {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.PricedGrammar) (s : V) (f : G.ProdFun) (Γlo Γhi : V → ℝ)
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, G.IsSubsolution P.charge P.shares (Γl i))
    (hΓh : ∀ i, G.IsSupersolution P.charge P.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    (∀ R : V,
      ∑ p : G.Production R, (P.rowLo Γlo Γhi R p * max (f R p) 0 -
          P.rowHi Γlo Γhi R p * max (-f R p) 0) ≤ G.pricedAvg P.output R (f R) ∧
      G.pricedAvg P.output R (f R) ≤ ∑ p : G.Production R, (P.rowHi Γlo Γhi R p * max (f R p) 0 -
          P.rowLo Γlo Γhi R p * max (-f R p) 0)) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (P.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      Integrable (fun τ : G.Derivation s => τ.pathStat f) (P.derivationMeasure s) ∧
      encloseLo (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi) s)
          (fun R => ∑ p : G.Production R, (P.rowLo Γlo Γhi R p * max (f R p) 0 -
            P.rowHi Γlo Γhi R p * max (-f R p) 0)) ≤ P.statMean f s ∧
      P.statMean f s ≤
        encloseHi (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi)
            s)
          (fun R => ∑ p : G.Production R, (P.rowHi Γlo Γhi R p * max (f R p) 0 -
            P.rowLo Γlo Γhi R p * max (-f R p) 0))) ∧
    ∀ R : V,
      Tendsto (fun i => ∑ p : G.Production R, (P.rowLo (Γl i) (Γh i) R p * max (f R p) 0 -
          P.rowHi (Γl i) (Γh i) R p * max (-f R p) 0)) l
        (𝓝 (G.pricedAvg P.output R (f R))) ∧
      Tendsto (fun i => ∑ p : G.Production R, (P.rowHi (Γl i) (Γh i) R p * max (f R p) 0 -
          P.rowLo (Γl i) (Γh i) R p * max (-f R p) 0)) l
        (𝓝 (G.pricedAvg P.output R (f R))) := by
  exact PricedGrammar.statMean_bracket_rows_total P s f Γlo Γhi hlo hhi l Γl Γh hΓl hΓh
    hclose

/-- **E-II-44(e), entropy** (II.44(e) at II.9(b)). At every priced grammar, start `s`
and bracket: per row, with `−t ln t` enclosed per entry (lower at an end of `[P̲, P̄]`, upper at the
point nearest `1/e`; no positive lower bound needed),
`Σ_p lo(P̲, P̄) ≤ H_R ≤ Σ_p hi(P̲, P̄)`; given a checked vector, the Shannon entropy `H(s)` of the
law from `s` is finite and lies between the two ends built from `v̲_s`, `v̄_s` and these row ends;
along any closing brackets both row ends tend to `H_R`.

Reading: the section's shared readings; `lo = Real.negMulLogLo`, `hi = Real.negMulLogHi`;
`H_R = Σ_p Real.negMulLog (P.output R p)` (the Shannon entropy of the row,
`entropyLedger_eq_derivationEntropy` (a)'s reading of `rowEntropy`); `H(s) = G.derivationEntropy
P.output s` (junk-free beside its `Summable`). -/
theorem derivationEntropy_bracket_rows_total {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (P : G.PricedGrammar) (s : V) (Γlo Γhi : V → ℝ)
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, G.IsSubsolution P.charge P.shares (Γl i))
    (hΓh : ∀ i, G.IsSupersolution P.charge P.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    (∀ R : V,
      ∑ p : G.Production R, Real.negMulLogLo (P.rowLo Γlo Γhi R p) (P.rowHi Γlo Γhi R p) ≤
        ∑ p : G.Production R, Real.negMulLog (P.output R p) ∧
      ∑ p : G.Production R, Real.negMulLog (P.output R p) ≤
        ∑ p : G.Production R, Real.negMulLogHi (P.rowLo Γlo Γhi R p) (P.rowHi Γlo Γhi R p)) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (P.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      Summable (fun τ : G.Derivation s => Real.negMulLog (τ.prob P.output)) ∧
      encloseLo (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi) s)
          (fun R => ∑ p : G.Production R, Real.negMulLogLo (P.rowLo Γlo Γhi R p) (P.rowHi Γlo Γhi R
              p)) ≤
        G.derivationEntropy P.output s ∧
      G.derivationEntropy P.output s ≤
        encloseHi (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi)
            s)
          (fun R => ∑ p : G.Production R, Real.negMulLogHi (P.rowLo Γlo Γhi R p) (P.rowHi Γlo Γhi R
              p)))
              ∧
    ∀ R : V,
      Tendsto (fun i => ∑ p : G.Production R,
          Real.negMulLogLo (P.rowLo (Γl i) (Γh i) R p) (P.rowHi (Γl i) (Γh i) R p)) l
        (𝓝 (∑ p : G.Production R, Real.negMulLog (P.output R p))) ∧
      Tendsto (fun i => ∑ p : G.Production R,
          Real.negMulLogHi (P.rowLo (Γl i) (Γh i) R p) (P.rowHi (Γl i) (Γh i) R p)) l
        (𝓝 (∑ p : G.Production R, Real.negMulLog (P.output R p))) := by
  exact PricedGrammar.derivationEntropy_bracket_rows_total P s Γlo Γhi hlo hhi l Γl Γh
    hΓl hΓh hclose

/-- **E-II-44(e), the divergence to a second pricing, the bracketed law drawing** (II.44(e) at
II.28(a)). At every priced grammar `P`, every second drawn law `Q` (its rows exact), start `s` and
bracket of `P`: per row, the row term `KL_R(P ‖ Q) = Σ_p (P ln P − P ln Q)` is enclosed, `t ln t`
(convex) upper at an end of `[P̲, P̄]` and lower at the point nearest `1/e`, and `−P ln Q ≥ 0`
between `−P̲ ln Q` and `−P̄ ln Q`; given a checked vector, `KL_s(P ‖ Q)` is finite and lies between
the two ends built from `v̲_s`, `v̄_s` and these row ends; along any closing brackets both row ends
tend to `KL_R(P ‖ Q)`.

Reading: the section's shared readings; `Q` ranges over `IsDrawnRows` (a pricing output at any
charge of any family and any share vector, or the drawn rows of a cut pricing);
`t ln t = −negMulLog t`, so the row ends are `Σ_p (−Real.negMulLogHi(P̲, P̄) − P̲ ln Q)` and
`Σ_p (−Real.negMulLogLo(P̲, P̄) − P̄ ln Q)`; `KL_R = VisitKL.rowKL G P.output Q R`,
`KL_s = VisitKL.treeDivergence G s P.output Q` (drawing law first), finite as the summability of
`treeDivergence_eq_sum_visits_rowKL`. -/
theorem treeDivergence_bracket_rows_total {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.PricedGrammar) (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (s : V)
    (Γlo Γhi : V → ℝ)
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, G.IsSubsolution P.charge P.shares (Γl i))
    (hΓh : ∀ i, G.IsSupersolution P.charge P.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    (∀ R : V,
      ∑ p : G.Production R, (-Real.negMulLogHi (P.rowLo Γlo Γhi R p) (P.rowHi Γlo Γhi R p) -
          P.rowLo Γlo Γhi R p * Real.log (Q R p)) ≤ VisitKL.rowKL G P.output Q R ∧
      VisitKL.rowKL G P.output Q R ≤
        ∑ p : G.Production R, (-Real.negMulLogLo (P.rowLo Γlo Γhi R p) (P.rowHi Γlo Γhi R p) -
          P.rowHi Γlo Γhi R p * Real.log (Q R p))) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (P.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      Summable (fun τ : G.Derivation s =>
        τ.prob P.output * (Real.log (τ.prob P.output) - Real.log (τ.prob Q))) ∧
      encloseLo (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi) s)
          (fun R => ∑ p : G.Production R, (-Real.negMulLogHi (P.rowLo Γlo Γhi R p) (P.rowHi Γlo Γhi
              R p)
              -
            P.rowLo Γlo Γhi R p * Real.log (Q R p))) ≤
        VisitKL.treeDivergence G s P.output Q ∧
      VisitKL.treeDivergence G s P.output Q ≤
        encloseHi (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi)
            s)
          (fun R => ∑ p : G.Production R, (-Real.negMulLogLo (P.rowLo Γlo Γhi R p) (P.rowHi Γlo Γhi
              R p)
              -
            P.rowHi Γlo Γhi R p * Real.log (Q R p)))) ∧
    ∀ R : V,
      Tendsto (fun i => ∑ p : G.Production R,
          (-Real.negMulLogHi (P.rowLo (Γl i) (Γh i) R p) (P.rowHi (Γl i) (Γh i) R p) -
            P.rowLo (Γl i) (Γh i) R p * Real.log (Q R p))) l
        (𝓝 (VisitKL.rowKL G P.output Q R)) ∧
      Tendsto (fun i => ∑ p : G.Production R,
          (-Real.negMulLogLo (P.rowLo (Γl i) (Γh i) R p) (P.rowHi (Γl i) (Γh i) R p) -
            P.rowHi (Γl i) (Γh i) R p * Real.log (Q R p))) l
        (𝓝 (VisitKL.rowKL G P.output Q R)) := by
  exact PricedGrammar.treeDivergence_bracket_rows_total P Q hQ s Γlo Γhi hlo hhi l Γl
    Γh hΓl hΓh hclose

/-- **E-II-44(e), the divergence to a second pricing, the bracketed law as the reference**
(II.44(e) at II.28(a)). At every priced grammar `P`, every second law `Q` (a drawn law, or the
pricing of an admissible mask read from `s`: II.D14's mask case), start `s` and bracket of `P` with
`Γ̄^lo > 0`: per row, `KL_R(Q ‖ P) = Σ_p (Q ln Q − Q ln P)` lies between `Σ_p (Q ln Q − Q ln P̄)`
and `Σ_p (Q ln Q − Q ln P̲)`; `KL_s(Q ‖ P)` is finite and, weighted by the second law's own
visitation (exact: (b) with `v̲ = v̄ = v^Q_s`), lies between the two visit-weighted row ends; along
any closing brackets both row ends tend to `KL_R(Q ‖ P)`.

Reading: the section's shared readings; `Q` ranges over `IsDrawnRows G Q ∨ IsMaskPricingRows G s Q`
(II.D14's mask case); `KL_R = VisitKL.rowKL G Q P.output R`,
`KL_s = VisitKL.treeDivergence G s Q P.output` (drawing law first); `v^Q_s` is
`LawVisitation.visits Q s` through `ENNReal.toReal` beside its finiteness; "needs `Γ̄^lo > 0`" is
`∀ R, 0 < Γ̄^lo R` (then `P̲ > 0` and `ln P̲` is a true logarithm); the closing family needs no
positivity (`ln` is continuous at `P > 0`). -/
theorem treeDivergence_ref_bracket_enclosure_of_drawn_or_mask {V : Type*} [Fintype V] [DecidableEq
    V] (G : Skeleton V)
    (P : G.PricedGrammar) (s : V) (Q : G.ProdFun)
    (hQ : IsDrawnRows G Q ∨ IsMaskPricingRows G s Q) (Γlo Γhi : V → ℝ)
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi)
    (hpos : ∀ R, 0 < Γlo R)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, G.IsSubsolution P.charge P.shares (Γl i))
    (hΓh : ∀ i, G.IsSupersolution P.charge P.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    (∀ R : V,
      ∑ p : G.Production R, (Q R p * Real.log (Q R p) - Q R p * Real.log (P.rowHi Γlo Γhi R p)) ≤
        VisitKL.rowKL G Q P.output R ∧
      VisitKL.rowKL G Q P.output R ≤
        ∑ p : G.Production R, (Q R p * Real.log (Q R p) - Q R p * Real.log (P.rowLo Γlo Γhi R p))) ∧
    (∀ R : V, LawVisitation.visits Q s R ≠ ⊤) ∧
    Summable (fun τ : G.Derivation s =>
      τ.prob Q * (Real.log (τ.prob Q) - Real.log (τ.prob P.output))) ∧
    ∑ R, (LawVisitation.visits Q s R).toReal * ∑ p : G.Production R,
        (Q R p * Real.log (Q R p) - Q R p * Real.log (P.rowHi Γlo Γhi R p)) ≤
      VisitKL.treeDivergence G s Q P.output ∧
    VisitKL.treeDivergence G s Q P.output ≤
      ∑ R, (LawVisitation.visits Q s R).toReal * ∑ p : G.Production R,
        (Q R p * Real.log (Q R p) - Q R p * Real.log (P.rowLo Γlo Γhi R p)) ∧
    ∀ R : V,
      Tendsto (fun i => ∑ p : G.Production R,
          (Q R p * Real.log (Q R p) - Q R p * Real.log (P.rowHi (Γl i) (Γh i) R p))) l
        (𝓝 (VisitKL.rowKL G Q P.output R)) ∧
      Tendsto (fun i => ∑ p : G.Production R,
          (Q R p * Real.log (Q R p) - Q R p * Real.log (P.rowLo (Γl i) (Γh i) R p))) l
        (𝓝 (VisitKL.rowKL G Q P.output R)) := by
  exact P.treeDivergence_ref_bracket_enclosure s
    (hQ.elim Skeleton.isProperLaw_of_isDrawnRows fun h =>
      isProperLaw_of_maskPricingRows h)
    (hQ.elim (Skeleton.isSubcriticalLaw_of_isDrawnRows) fun h =>
      isSubcriticalLaw_of_maskPricingRows h)
    hlo hhi hpos hΓl hΓh hclose

/-- **E-II-44(e), the cross expected charges** (II.44(e) at II.30(a)). At every
priced grammar (its output `Q` at the charge `γ`), every production function `γ′`, start `s` and
bracket: per row `Σ_p (P̲ γ′⁺ − P̄ γ′⁻) ≤ ⟨γ′⟩_R ≤ Σ_p (P̄ γ′⁺ − P̲ γ′⁻)`; given a checked vector,
`Γ̄^{γ′}_P(s)` lies between the two ends built from `v̲_s`, `v̄_s` and these row ends; along any
closing brackets both row ends tend to `⟨γ′⟩_R`.

Reading: the section's shared readings; `Γ̄^{γ′}_P = G.expectedCharge B P.output` (`γ′` is `B`)
(as `cross_reading_output`); `⟨γ′⟩_R = G.pricedAvg P.output R (B R)`; `γ′⁺ = max B 0`, `γ′⁻ = max
(−B) 0`. `B` is
any real production function (the clause's positive charge, where `γ′⁻ = 0`, among them): wider. -/
theorem expectedCharge_bracket_rows_total {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.PricedGrammar) (s : V) (B : G.ProdFun) (Γlo Γhi : V → ℝ)
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, G.IsSubsolution P.charge P.shares (Γl i))
    (hΓh : ∀ i, G.IsSupersolution P.charge P.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    (∀ R : V,
      ∑ p : G.Production R, (P.rowLo Γlo Γhi R p * max (B R p) 0 -
          P.rowHi Γlo Γhi R p * max (-B R p) 0) ≤ G.pricedAvg P.output R (B R) ∧
      G.pricedAvg P.output R (B R) ≤ ∑ p : G.Production R, (P.rowHi Γlo Γhi R p * max (B R p) 0 -
          P.rowLo Γlo Γhi R p * max (-B R p) 0)) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (P.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      encloseLo (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi) s)
          (fun R => ∑ p : G.Production R, (P.rowLo Γlo Γhi R p * max (B R p) 0 -
            P.rowHi Γlo Γhi R p * max (-B R p) 0)) ≤ G.expectedCharge B P.output s ∧
      G.expectedCharge B P.output s ≤
        encloseHi (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi)
            s)
          (fun R => ∑ p : G.Production R, (P.rowHi Γlo Γhi R p * max (B R p) 0 -
            P.rowLo Γlo Γhi R p * max (-B R p) 0))) ∧
    ∀ R : V,
      Tendsto (fun i => ∑ p : G.Production R, (P.rowLo (Γl i) (Γh i) R p * max (B R p) 0 -
          P.rowHi (Γl i) (Γh i) R p * max (-B R p) 0)) l
        (𝓝 (G.pricedAvg P.output R (B R))) ∧
      Tendsto (fun i => ∑ p : G.Production R, (P.rowHi (Γl i) (Γh i) R p * max (B R p) 0 -
          P.rowLo (Γl i) (Γh i) R p * max (-B R p) 0)) l
        (𝓝 (G.pricedAvg P.output R (B R))) := by
  exact PricedGrammar.expectedCharge_bracket_rows_total P s B Γlo Γhi hlo hhi l Γl
    Γh hΓl hΓh hclose

/-- **E-II-44(e), the code length under a bracket** (II.44(e), at II.36). At every priced grammar,
every table `Q'` and start `s`: given a bracket and a checked vector for its upper rows, the
expected charge at the code-length charge `1 − ln Q'(p)`, the expected size plus the code length in
the code of `Q'`, lies between the two ends computed from the bracket.

Reading: the section's shared readings; the ends `chargeEndLo`, `chargeEndHi` are those of
`expectedCharge_bracket_rows_total` at `B` the code-length charge `codeLengthCharge Q'`. The code
length alone is that statement at `B = −ln Q'`. -/
theorem codeLength_mem_ends {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    (P : G.PricedGrammar) (s : V) (Q' : G.ProdFun) {Γlo Γhi : V → ℝ}
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi)
    {z : V → ℝ} {ϑ : ℝ} (hz : ∀ R, 0 < z R) (hϑ : ϑ < 1)
    (hcert : ∀ R, (G.meanMatrix (P.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) :
    chargeEndLo (P.rowLo Γlo Γhi) (P.rowHi Γlo Γhi) s (G.codeLengthCharge Q') ≤
        G.expectedCharge (G.codeLengthCharge Q') P.output s ∧
      G.expectedCharge (G.codeLengthCharge Q') P.output s ≤
        chargeEndHi (P.rowLo Γlo Γhi) (P.rowHi Γlo Γhi) s (G.codeLengthCharge Q') := by
  exact P.codeLength_mem_ends s Q' hlo hhi hz hϑ hcert

/-- **E-II-44(e), the enclosure of an expected charge closes** (II.44(e)). Along any brackets whose
two ends come together, the two ends of the enclosure of the expected `B`-charge tend to it, for
every real production function `B`. -/
theorem tendsto_expectedChargeEnds {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    (P : G.PricedGrammar) (s : V) (B : G.ProdFun) {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, G.IsSubsolution P.charge P.shares (Γl i))
    (hΓh : ∀ i, G.IsSupersolution P.charge P.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    Tendsto (fun i => chargeEndLo (P.rowLo (Γl i) (Γh i)) (P.rowHi (Γl i) (Γh i)) s B) l
        (𝓝 (G.expectedCharge B P.output s)) ∧
      Tendsto (fun i => chargeEndHi (P.rowLo (Γl i) (Γh i)) (P.rowHi (Γl i) (Γh i)) s B) l
        (𝓝 (G.expectedCharge B P.output s)) := by
  exact P.tendsto_expectedChargeEnds s B l Γl Γh hΓl hΓh hclose

/-- **E-II-44(e), the enclosure of the code length closes** (II.44(e)). In the setting of
`tendsto_expectedChargeEnds`, the two ends of `codeLength_mem_ends` tend to that expected charge. -/
theorem tendsto_codeLengthEnds {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    (P : G.PricedGrammar) (s : V) (Q' : G.ProdFun) {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, G.IsSubsolution P.charge P.shares (Γl i))
    (hΓh : ∀ i, G.IsSupersolution P.charge P.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    Tendsto (fun i => chargeEndLo (P.rowLo (Γl i) (Γh i)) (P.rowHi (Γl i) (Γh i)) s
        (G.codeLengthCharge Q')) l (𝓝 (G.expectedCharge (G.codeLengthCharge Q') P.output s)) ∧
      Tendsto (fun i => chargeEndHi (P.rowLo (Γl i) (Γh i)) (P.rowHi (Γl i) (Γh i)) s
        (G.codeLengthCharge Q')) l (𝓝 (G.expectedCharge (G.codeLengthCharge Q') P.output s)) := by
  exact P.tendsto_codeLengthEnds s Q' l Γl Γh hΓl hΓh hclose

/-- **E-II-44(e), the exchange rate under a bracket** (II.44(e), at II.36). At every priced grammar,
start `s` and positive charges `A` and `B`: given a bracket and a checked vector for its upper rows,
the exchange rate `xr_{A→B}` is at least the lower end at `B` over the upper end at `A`. Where the
lower end at `A` is positive, it is at most the upper end at `B` over the lower end at `A`.

Reading: `xr_{A→B}` is `exchangeRate`, the quotient of the two expected charges; the ends as in
`codeLength_mem_ends`. -/
theorem exchangeRate_mem_ends {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    (P : G.PricedGrammar) (s : V) {A B : G.ProdFun} (hA : G.IsPositiveCharge A)
    (hB : G.IsPositiveCharge B) {Γlo Γhi : V → ℝ}
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi)
    {z : V → ℝ} {ϑ : ℝ} (hz : ∀ R, 0 < z R) (hϑ : ϑ < 1)
    (hcert : ∀ R, (G.meanMatrix (P.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) :
    chargeEndLo (P.rowLo Γlo Γhi) (P.rowHi Γlo Γhi) s B /
        chargeEndHi (P.rowLo Γlo Γhi) (P.rowHi Γlo Γhi) s A ≤ G.exchangeRate P.output A B s ∧
      (0 < chargeEndLo (P.rowLo Γlo Γhi) (P.rowHi Γlo Γhi) s A →
        G.exchangeRate P.output A B s ≤ chargeEndHi (P.rowLo Γlo Γhi) (P.rowHi Γlo Γhi) s B /
          chargeEndLo (P.rowLo Γlo Γhi) (P.rowHi Γlo Γhi) s A) := by
  exact P.exchangeRate_mem_ends s hA hB hlo hhi hz hϑ hcert

/-- **E-II-44(e), the enclosure of the exchange rate closes** (II.44(e)). Along any brackets whose
two ends come together, for a positive charge `A` and a real production function `B`: the lower end
at `A` is eventually positive, and both quotients of `exchangeRate_mem_ends` tend to `xr_{A→B}`. How
fast is not stated. -/
theorem tendsto_exchangeRateEnds {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    (P : G.PricedGrammar) (s : V) {A : G.ProdFun} (hA : G.IsPositiveCharge A) (B : G.ProdFun)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, G.IsSubsolution P.charge P.shares (Γl i))
    (hΓh : ∀ i, G.IsSupersolution P.charge P.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    (∀ᶠ i in l, 0 < chargeEndLo (P.rowLo (Γl i) (Γh i)) (P.rowHi (Γl i) (Γh i)) s A) ∧
      Tendsto (fun i => chargeEndLo (P.rowLo (Γl i) (Γh i)) (P.rowHi (Γl i) (Γh i)) s B /
          chargeEndHi (P.rowLo (Γl i) (Γh i)) (P.rowHi (Γl i) (Γh i)) s A) l
        (𝓝 (G.exchangeRate P.output A B s)) ∧
      Tendsto (fun i => chargeEndHi (P.rowLo (Γl i) (Γh i)) (P.rowHi (Γl i) (Γh i)) s B /
          chargeEndLo (P.rowLo (Γl i) (Γh i)) (P.rowHi (Γl i) (Γh i)) s A) l
        (𝓝 (G.exchangeRate P.output A B s)) := by
  exact P.tendsto_exchangeRateEnds s hA B l Γl Γh hΓl hΓh hclose

/-- **E-II-44(e), pointing** (II.44(e) at II.41(a)). At every priced grammar, start `s`
and bracket: the row value `⟨𝟙⟩_R = 1` is exact (its enclosure closes trivially); given a checked
vector, the total mass of the pointed derivations `𝔼|τ| = Σ_τ P(τ)|τ|` is finite and lies between
the two ends built from `v̲_s`, `v̄_s` at the row value `1`.

Reading: the section's shared readings; `𝟙 = G.unitCharge`, `⟨𝟙⟩_R = G.pricedAvg P.output R
(G.unitCharge R)`; `|τ| = DerivationLaw.nodeCount τ` (as
`hasSum_prob_mul_visitCount_eq_treeLawVisitation`), the total mass a `Summable` real sum. The
reading of `𝔼|τ|` as `Γ̄(s)` at the unit charge is
`hasSum_prob_mul_visitCount_eq_treeLawVisitation`, not this.
-/
theorem pointed_nodeCountMass_bracket_enclosure {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (P : G.PricedGrammar) (s : V) (Γlo Γhi : V → ℝ)
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi)
 :
    (∀ R : V, G.pricedAvg P.output R (G.unitCharge R) = 1) ∧
    ∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (P.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
    Summable (fun τ : G.Derivation s =>
      τ.prob P.output * (DerivationLaw.nodeCount τ : ℝ)) ∧
    encloseLo (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi) s)
        (fun _ => 1) ≤
      ∑' τ : G.Derivation s, τ.prob P.output * (DerivationLaw.nodeCount τ : ℝ) ∧
    ∑' τ : G.Derivation s, τ.prob P.output * (DerivationLaw.nodeCount τ : ℝ) ≤
      encloseHi (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi) s)
        (fun _ => 1) := by
  exact ⟨fun R => LawVisitation.pricedAvg_unitCharge P.output_isProperLaw R,
    fun z ϑ hz hϑ hcert =>
      (PricedGrammar.nodeCountMass_bracket_enclosure P s hlo hhi hz hϑ
        hcert).2⟩

/-- **E-II-44(e), the variance** (II.44(e) at II.5). At every priced grammar, start
`s`, (signed) statistic `f` and bracket, given bounds `μ̲ ≤ φ^f ≤ μ̄` on the means at every start
(those of `statMean_bracket_rows_total`, i.e. (b) at every start `S`, among them): the conditional
means `y^f_p = f_p + Σ_S c_p(S) φ^f(S)` lie in `[y̲_p, ȳ_p]` with `y̲ = f + Σ c μ̲`, `ȳ = f + Σ c
μ̄`; the row spread `d_V(R) = Var_R(y^f)` lies between `Σ_p P̲·gap([y̲_p, ȳ_p], [μ̲(R), μ̄(R)])²`
(floored at `0`) and `Σ_p P̄·max((y̲_p − c)², (ȳ_p − c)²)`, `c` the midpoint of `[μ̲(R), μ̄(R)]`;
given a checked vector, `Var(X^f_s)` lies between the two ends built from `v̲_s`, `v̄_s` and these
row ends; along any closing brackets with mean bounds tending to `φ^f`, both row ends tend to
`d_V(R)`.

Reading: the section's shared readings; `φ^f = P.statMean f`; `y̲_p = G.prodCharge f μ̲ p`,
`ȳ_p = G.prodCharge f μ̄ p` (the references counted `c_p(S) ≥ 0`, so these are the value bounds the
mean bounds give); `d_V = G.varSource P.output f (P.statMean f)` (`statistic_moment_system`'s
source; the row mean of `y^f` at `R` is `φ^f(R)`, so `[μ̲(R), μ̄(R)]` is also the row mean's
interval); the row ends are `Real.rowSpreadLo`, `Real.rowSpreadHi` (`BracketRowSpread`); the total
is `variance (pathStat f)` under `P.derivationMeasure s` (`statistic_moment_system`'s object,
`Σ_R v_s(R) d_V(R)`). The mean bounds are hypotheses tied to the true means (any valid bounds: wider
than building them from (b), which is one source); the closing family carries its own mean bounds
`μ̲_i`, `μ̄_i` tending to `φ^f` at every start, and no order between them and `φ^f` is needed for
the limit. -/
theorem variance_bracket_rows_total {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.PricedGrammar) (s : V) (f : G.ProdFun) (Γlo Γhi : V → ℝ)
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi)
    (μlo μhi : V → ℝ) (hμ : ∀ S, μlo S ≤ P.statMean f S ∧ P.statMean f S ≤ μhi S)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, G.IsSubsolution P.charge P.shares (Γl i))
    (hΓh : ∀ i, G.IsSupersolution P.charge P.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) (ml mh : ι → V → ℝ)
    (hml : ∀ S, Tendsto (fun i => ml i S) l (𝓝 (P.statMean f S)))
    (hmh : ∀ S, Tendsto (fun i => mh i S) l (𝓝 (P.statMean f S))) :
    (∀ (R : V) (p : G.Production R), G.prodCharge f μlo p ≤ G.prodCharge f (P.statMean f) p ∧
      G.prodCharge f (P.statMean f) p ≤ G.prodCharge f μhi p) ∧
    (∀ R : V,
      Real.rowSpreadLo (P.rowLo Γlo Γhi R) (fun p => G.prodCharge f μlo p)
          (fun p => G.prodCharge f μhi p) (μlo R) (μhi R) ≤
        G.varSource P.output f (P.statMean f) R ∧
      G.varSource P.output f (P.statMean f) R ≤
        Real.rowSpreadHi (P.rowHi Γlo Γhi R) (fun p => G.prodCharge f μlo p)
          (fun p => G.prodCharge f μhi p) (μlo R) (μhi R)) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (P.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      encloseLo (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi) s)
          (fun R => Real.rowSpreadLo (P.rowLo Γlo Γhi R) (fun p => G.prodCharge f μlo p)
            (fun p => G.prodCharge f μhi p) (μlo R) (μhi R)) ≤
        variance (fun τ : G.Derivation s => τ.pathStat f) (P.derivationMeasure s) ∧
      variance (fun τ : G.Derivation s => τ.pathStat f) (P.derivationMeasure s) ≤
        encloseHi (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi)
            s)
          (fun R => Real.rowSpreadHi (P.rowHi Γlo Γhi R) (fun p => G.prodCharge f μlo p)
            (fun p => G.prodCharge f μhi p) (μlo R) (μhi R))) ∧
    ∀ R : V,
      Tendsto (fun i => Real.rowSpreadLo (P.rowLo (Γl i) (Γh i) R) (fun p => G.prodCharge f (ml i)
          p)
          (fun p => G.prodCharge f (mh i) p) (ml i R) (mh i R)) l
        (𝓝 (G.varSource P.output f (P.statMean f) R)) ∧
      Tendsto (fun i => Real.rowSpreadHi (P.rowHi (Γl i) (Γh i) R) (fun p => G.prodCharge f (ml i)
          p)
          (fun p => G.prodCharge f (mh i) p) (ml i R) (mh i R)) l
        (𝓝 (G.varSource P.output f (P.statMean f) R)) := by
  exact PricedGrammar.variance_bracket_rows_total P s f Γlo Γhi hlo hhi μlo μhi hμ l
    Γl Γh hΓl hΓh hclose ml mh hml hmh

/-- **E-II-44(e), the covariance** (II.44(e) at II.5). At every priced grammar,
start `s`, two (signed) statistics `f`, `f′` and bracket, given bounds `μ̲ ≤ φ^f ≤ μ̄` and
`μ̲′ ≤ φ^{f′} ≤ μ̄′` on the means at every start: the conditional means lie in the value bounds
`[f + Σ c μ̲, f + Σ c μ̄]`, `[f′ + Σ c μ̲′, f′ + Σ c μ̄′]`; the row co-spread
`d_C(R) = Cov_R(y^f, y^{f′})` lies between `Real.rowCoSpreadLo` and `Real.rowCoSpreadHi` of `[P̲,
P̄]`, these
value bounds and the rule's mean intervals; given a checked vector,
`Cov(X^f_s, X^{f′}_s)` lies between the two ends built from `v̲_s`, `v̄_s` and these row ends;
along any closing brackets with mean bounds tending to `φ^f`, `φ^{f′}`, both row ends tend to
`d_C(R)`.

Reading: as `variance_bracket_rows_total`; `d_C = G.covSource P.output f f' (P.statMean f)
(P.statMean f')` (`statistic_moment_system`'s source); the row ends are `Real.rowCoSpreadLo`,
`Real.rowCoSpreadHi` (`BracketRowSpread`; signed, so no floor); the total is `covariance (pathStat
f) (pathStat f')` under `P.derivationMeasure s` (`statistic_moment_system`'s object). -/
theorem covariance_bracket_rows_total {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.PricedGrammar) (s : V) (f f' : G.ProdFun) (Γlo Γhi : V → ℝ)
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi)
    (μlo μhi μlo' μhi' : V → ℝ) (hμ : ∀ S, μlo S ≤ P.statMean f S ∧ P.statMean f S ≤ μhi S)
    (hμ' : ∀ S, μlo' S ≤ P.statMean f' S ∧ P.statMean f' S ≤ μhi' S)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, G.IsSubsolution P.charge P.shares (Γl i))
    (hΓh : ∀ i, G.IsSupersolution P.charge P.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) (ml mh ml' mh' : ι → V → ℝ)
    (hml : ∀ S, Tendsto (fun i => ml i S) l (𝓝 (P.statMean f S)))
    (hmh : ∀ S, Tendsto (fun i => mh i S) l (𝓝 (P.statMean f S)))
    (hml' : ∀ S, Tendsto (fun i => ml' i S) l (𝓝 (P.statMean f' S)))
    (hmh' : ∀ S, Tendsto (fun i => mh' i S) l (𝓝 (P.statMean f' S))) :
    (∀ (R : V) (p : G.Production R), G.prodCharge f μlo p ≤ G.prodCharge f (P.statMean f) p ∧
      G.prodCharge f (P.statMean f) p ≤ G.prodCharge f μhi p ∧
      G.prodCharge f' μlo' p ≤ G.prodCharge f' (P.statMean f') p ∧
      G.prodCharge f' (P.statMean f') p ≤ G.prodCharge f' μhi' p) ∧
    (∀ R : V,
      Real.rowCoSpreadLo (P.rowLo Γlo Γhi R) (P.rowHi Γlo Γhi R) (fun p => G.prodCharge f μlo p)
          (fun p => G.prodCharge f μhi p) (fun p => G.prodCharge f' μlo' p)
          (fun p => G.prodCharge f' μhi' p) (μlo R) (μhi R) (μlo' R) (μhi' R) ≤
        G.covSource P.output f f' (P.statMean f) (P.statMean f') R ∧
      G.covSource P.output f f' (P.statMean f) (P.statMean f') R ≤
        Real.rowCoSpreadHi (P.rowLo Γlo Γhi R) (P.rowHi Γlo Γhi R) (fun p => G.prodCharge f μlo p)
          (fun p => G.prodCharge f μhi p) (fun p => G.prodCharge f' μlo' p)
          (fun p => G.prodCharge f' μhi' p) (μlo R) (μhi R) (μlo' R) (μhi' R)) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (P.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      encloseLo (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi) s)
          (fun R => Real.rowCoSpreadLo (P.rowLo Γlo Γhi R) (P.rowHi Γlo Γhi R)
            (fun p => G.prodCharge f μlo p) (fun p => G.prodCharge f μhi p)
            (fun p => G.prodCharge f' μlo' p) (fun p => G.prodCharge f' μhi' p)
            (μlo R) (μhi R) (μlo' R) (μhi' R)) ≤
        covariance (fun τ : G.Derivation s => τ.pathStat f)
          (fun τ : G.Derivation s => τ.pathStat f') (P.derivationMeasure s) ∧
      covariance (fun τ : G.Derivation s => τ.pathStat f)
          (fun τ : G.Derivation s => τ.pathStat f') (P.derivationMeasure s) ≤
        encloseHi (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi)
            s)
          (fun R => Real.rowCoSpreadHi (P.rowLo Γlo Γhi R) (P.rowHi Γlo Γhi R)
            (fun p => G.prodCharge f μlo p) (fun p => G.prodCharge f μhi p)
            (fun p => G.prodCharge f' μlo' p) (fun p => G.prodCharge f' μhi' p)
            (μlo R) (μhi R) (μlo' R) (μhi' R))) ∧
    ∀ R : V,
      Tendsto (fun i => Real.rowCoSpreadLo (P.rowLo (Γl i) (Γh i) R) (P.rowHi (Γl i) (Γh i) R)
          (fun p => G.prodCharge f (ml i) p) (fun p => G.prodCharge f (mh i) p)
          (fun p => G.prodCharge f' (ml' i) p) (fun p => G.prodCharge f' (mh' i) p)
          (ml i R) (mh i R) (ml' i R) (mh' i R)) l
        (𝓝 (G.covSource P.output f f' (P.statMean f) (P.statMean f') R)) ∧
      Tendsto (fun i => Real.rowCoSpreadHi (P.rowLo (Γl i) (Γh i) R) (P.rowHi (Γl i) (Γh i) R)
          (fun p => G.prodCharge f (ml i) p) (fun p => G.prodCharge f (mh i) p)
          (fun p => G.prodCharge f' (ml' i) p) (fun p => G.prodCharge f' (mh' i) p)
          (ml i R) (mh i R) (ml' i R) (mh' i R)) l
        (𝓝 (G.covSource P.output f f' (P.statMean f) (P.statMean f') R)) := by
  exact PricedGrammar.covariance_bracket_rows_total P s f f' Γlo Γhi hlo hhi μlo μhi
    μlo' μhi' hμ hμ' l Γl Γh hΓl hΓh hclose ml mh ml' mh' hml hmh hml' hmh'

/-! #### II.44(f) — the drawn rows of a cut pricing -/

/-- **E-II-44(f), the visitation** (II.44(f) at (a), with II.34(c) at the cut triple and standing
clause (i)). At every cut pricing, start `s` and bracket `Γ̄^lo ≤ Γ̄^cut ≤ Γ̄^hi` of
the cut solve: the row bounds `P̲ ≤ P^cut ≤ P̄` of `bracket_row_bounds_drawnRows` read on `G`, their
mean matrices `M̲`, `M̄` built with every reference of `G`, and the Neumann solves `v̲_s`, `v̄_s` on
the full skeleton satisfy (a): the lower solve exists, `v_s` is finite and `0 ≤ v̲_s ≤ v_s`;
`ρ(M) ≤ ρ(M̄)`; and under a checked vector `M̄ z ≤ ρ^hi z`, `ρ(M̄) ≤ ρ^hi`, the upper solve exists
and `v_s ≤ v̄_s`.

Reading: as `visits_bracket_enclosure`, with `P̲ = cp.rowLo Γ̄^lo Γ̄^hi`, `P̄ = cp.rowHi Γ̄^lo
Γ̄^hi` (the cut triple: sub- and supersolutions of the cut operator on `Condensation.cutGraph G` at
`(cp.charge, cp.shares)`, solved charges through the productions on the cut skeleton),
`M = G.meanMatrix cp.drawnRows` (`cp.drawnMean`), `M̲`, `M̄` and the Neumann solves
`G.meanMatrix`, `G.treeLawVisitation` on `G`, and `v_s = LawVisitation.visits cp.drawnRows s`. -/
theorem visits_bracket_enclosure_drawnRows {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (cp : G.CutPricing) (s : V) (Γlo Γhi : V → ℝ)
    (hlo : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo)
    (hhi : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi) :
    (HasSum (fun k : ℕ => ((G.meanMatrix (cp.rowLo Γlo Γhi))ᵀ ^ k) *ᵥ (Pi.single s 1 : V → ℝ))
        (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) ∧
      ∀ R : V, LawVisitation.visits cp.drawnRows s R ≠ ⊤ ∧
        0 ≤ G.treeLawVisitation (cp.rowLo Γlo Γhi) s R ∧
        G.treeLawVisitation (cp.rowLo Γlo Γhi) s R ≤ (LawVisitation.visits cp.drawnRows s R).toReal)
            ∧
    spectralRadius ℂ ((G.meanMatrix cp.drawnRows).map Complex.ofReal) ≤
      spectralRadius ℂ ((G.meanMatrix (cp.rowHi Γlo Γhi)).map Complex.ofReal) ∧
    ∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (cp.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      spectralRadius ℂ ((G.meanMatrix (cp.rowHi Γlo Γhi)).map Complex.ofReal) ≤
          ENNReal.ofReal ϑ ∧
        HasSum
          (fun k : ℕ => ((G.meanMatrix (cp.rowHi Γlo Γhi))ᵀ ^ k) *ᵥ (Pi.single s 1 : V → ℝ))
          (G.treeLawVisitation (cp.rowHi Γlo Γhi) s) ∧
        ∀ R : V,
          (LawVisitation.visits cp.drawnRows s R).toReal ≤
            G.treeLawVisitation (cp.rowHi Γlo Γhi) s R := by
  exact CutPricing.visits_bracket_enclosure cp s Γlo Γhi hlo hhi

/-- **E-II-44(f), the affine checks** (II.44(f) at (a), standing clause (i)).
`visits_bracket_affine_checks` at the drawn rows on `G` of every cut pricing, with a bracket of the
cut solve and its row bounds read at the cut triple (`bracket_row_bounds_drawnRows`), the mean
matrices built with every reference of `G` and the visitation read on the full skeleton.

Reading: as `visits_bracket_affine_checks` and `visits_bracket_enclosure_drawnRows`. -/
theorem visits_bracket_affine_checks_drawnRows {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (cp : G.CutPricing) (s : V) (Γlo Γhi : V → ℝ)
    (hlo : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo)
    (hhi : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi) :
    (∀ R : V, LawVisitation.visits cp.drawnRows s R ≠ ⊤) ∧
    (∀ x : V → ℝ, (∀ R, 0 ≤ x R) →
      (∀ R, (Pi.single s 1 : V → ℝ) R + ((G.meanMatrix (cp.rowHi Γlo Γhi))ᵀ *ᵥ x) R ≤ x R) →
      ∀ R, (LawVisitation.visits cp.drawnRows s R).toReal ≤ x R) ∧
    ∀ y : V → ℝ, (∀ R, 0 ≤ y R) →
      (∀ R, y R ≤ (Pi.single s 1 : V → ℝ) R + ((G.meanMatrix (cp.rowLo Γlo Γhi))ᵀ *ᵥ y) R) →
      ∀ R, y R ≤ (LawVisitation.visits cp.drawnRows s R).toReal := by
  exact CutPricing.visits_bracket_affine_checks cp s Γlo Γhi hlo hhi

/-- **E-II-44(f), monotone** (II.44(f) at (c), standing clause (i)).
`bracket_treeLawVisitation_mono` at the drawn rows on `G` of every cut pricing, with a bracket of
the cut solve and its row bounds read at the cut triple (`bracket_row_bounds_drawnRows`), the mean
matrices built with every reference of `G` and the visitation read on the full skeleton.

Reading: as `bracket_treeLawVisitation_mono` and `visits_bracket_enclosure_drawnRows`. -/
theorem bracket_treeLawVisitation_mono_drawnRows {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (cp : G.CutPricing) (s : V) (Γlo Γhi Γlo' Γhi' : V → ℝ)
    (hlo : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo)
    (hhi : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi)
    (hlo' : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo')
    (hhi' : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi')
    (hl : ∀ R, Γlo R ≤ Γlo' R) (hh : ∀ R, Γhi' R ≤ Γhi R) :
    (∀ (R : V) (p : G.Production R), cp.rowLo Γlo Γhi R p ≤ cp.rowLo Γlo' Γhi' R p ∧
      cp.rowHi Γlo' Γhi' R p ≤ cp.rowHi Γlo Γhi R p) ∧
    (∀ R : V, G.treeLawVisitation (cp.rowLo Γlo Γhi) s R ≤ G.treeLawVisitation (cp.rowLo Γlo' Γhi')
        s R) ∧
    ∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (cp.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      (∀ R, (G.meanMatrix (cp.rowHi Γlo' Γhi') *ᵥ z) R ≤ ϑ * z R) ∧
      ∀ R : V,
        G.treeLawVisitation (cp.rowHi Γlo' Γhi') s R ≤ G.treeLawVisitation (cp.rowHi Γlo Γhi) s R
            := by
  exact CutPricing.bracket_treeLawVisitation_mono cp s _ _ _ _ hlo hhi hlo' hhi' hl hh

/-- **E-II-44(f), it closes** (II.44(f) at (d), standing clause (i)). `bracket_enclosures_close` at
the drawn rows on `G` of every cut pricing, with a bracket of the cut solve and its row bounds read
at the cut triple (`bracket_row_bounds_drawnRows`), the mean matrices built with every reference of
`G` and the visitation read on the full skeleton.

Reading: as `bracket_enclosures_close` and `visits_bracket_enclosure_drawnRows`; the family of
brackets is a family of brackets of the cut solve. -/
theorem bracket_enclosures_close_drawnRows {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (cp : G.CutPricing) (s : V) {ι : Type*} (l : Filter ι)
    (Γlo Γhi : ι → V → ℝ)
    (hlo : ∀ i, (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares (Γlo i))
    (hhi : ∀ i, (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares (Γhi i))
    (hclose : Tendsto (fun i => Γhi i - Γlo i) l (𝓝 0)) (φ : V → ℝ) (φlo φhi : ι → V → ℝ)
    (hφlo : ∀ R, Tendsto (fun i => φlo i R) l (𝓝 (φ R)))
    (hφhi : ∀ R, Tendsto (fun i => φhi i R) l (𝓝 (φ R))) :
    (∀ᶠ i in l, ∃ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) ∧ ϑ < 1 ∧
      ∀ R, (G.meanMatrix (cp.rowHi (Γlo i) (Γhi i)) *ᵥ z) R ≤ ϑ * z R) ∧
    (∀ R : V, LawVisitation.visits cp.drawnRows s R ≠ ⊤) ∧
    (∀ R : V,
      Tendsto (fun i => G.treeLawVisitation (cp.rowLo (Γlo i) (Γhi i)) s R) l
        (𝓝 (LawVisitation.visits cp.drawnRows s R).toReal) ∧
      Tendsto (fun i => G.treeLawVisitation (cp.rowHi (Γlo i) (Γhi i)) s R) l
        (𝓝 (LawVisitation.visits cp.drawnRows s R).toReal)) ∧
    Tendsto (fun i => encloseLo (G.treeLawVisitation (cp.rowLo (Γlo i) (Γhi i)) s)
        (G.treeLawVisitation (cp.rowHi (Γlo i) (Γhi i)) s) (φlo i)) l
      (𝓝 (∑ R, (LawVisitation.visits cp.drawnRows s R).toReal * φ R)) ∧
    Tendsto (fun i => encloseHi (G.treeLawVisitation (cp.rowLo (Γlo i) (Γhi i)) s)
        (G.treeLawVisitation (cp.rowHi (Γlo i) (Γhi i)) s) (φhi i)) l
      (𝓝 (∑ R, (LawVisitation.visits cp.drawnRows s R).toReal * φ R)) := by
  exact cp.bracket_enclosures_close s hlo hhi hclose hφlo hφhi

/-- **E-II-44(f), every statistic's mean** (II.44(f) at (e), standing clause (i)).
`statMean_bracket_rows_total` at the drawn rows on `G` of every cut pricing, with a bracket of the
cut solve and its row bounds read at the cut triple (`bracket_row_bounds_drawnRows`), the mean
matrices built with every reference of `G` and the visitation read on the full skeleton.

Reading: as `statMean_bracket_rows_total` and `visits_bracket_enclosure_drawnRows`; `𝔼[X^f_s] =
G.statMean cp.drawnRows cp.output_isProperLaw f s` under `G.derivationMeasure cp.drawnRows
cp.output_isProperLaw s`. -/
theorem statMean_bracket_rows_total_drawnRows {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (cp : G.CutPricing) (s : V) (f : G.ProdFun) (Γlo Γhi : V → ℝ)
    (hlo : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo)
    (hhi : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares (Γl i))
    (hΓh : ∀ i, (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    (∀ R : V,
      ∑ p : G.Production R, (cp.rowLo Γlo Γhi R p * max (f R p) 0 -
          cp.rowHi Γlo Γhi R p * max (-f R p) 0) ≤ G.pricedAvg cp.drawnRows R (f R) ∧
      G.pricedAvg cp.drawnRows R (f R) ≤ ∑ p : G.Production R, (cp.rowHi Γlo Γhi R p * max (f R p) 0
          -
          cp.rowLo Γlo Γhi R p * max (-f R p) 0)) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (cp.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      Integrable (fun τ : G.Derivation s => τ.pathStat f)
        (G.derivationMeasure cp.drawnRows cp.output_isProperLaw s) ∧
      encloseLo (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi)
          s)
          (fun R => ∑ p : G.Production R, (cp.rowLo Γlo Γhi R p * max (f R p) 0 -
            cp.rowHi Γlo Γhi R p * max (-f R p) 0)) ≤
        G.statMean cp.drawnRows cp.output_isProperLaw f s ∧
      G.statMean cp.drawnRows cp.output_isProperLaw f s ≤
        encloseHi (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi)
            s)
          (fun R => ∑ p : G.Production R, (cp.rowHi Γlo Γhi R p * max (f R p) 0 -
            cp.rowLo Γlo Γhi R p * max (-f R p) 0))) ∧
    ∀ R : V,
      Tendsto (fun i => ∑ p : G.Production R, (cp.rowLo (Γl i) (Γh i) R p * max (f R p) 0 -
          cp.rowHi (Γl i) (Γh i) R p * max (-f R p) 0)) l
        (𝓝 (G.pricedAvg cp.drawnRows R (f R))) ∧
      Tendsto (fun i => ∑ p : G.Production R, (cp.rowHi (Γl i) (Γh i) R p * max (f R p) 0 -
          cp.rowLo (Γl i) (Γh i) R p * max (-f R p) 0)) l
        (𝓝 (G.pricedAvg cp.drawnRows R (f R))) := by
  exact CutPricing.statMean_bracket_rows_total cp s f Γlo Γhi hlo hhi l Γl Γh hΓl hΓh
    hclose

/-- **E-II-44(f), entropy** (II.44(f) at (e), standing clause (i)).
`derivationEntropy_bracket_rows_total` at the drawn rows on `G` of every cut pricing, with a bracket
of the cut solve and its row bounds read at the cut triple (`bracket_row_bounds_drawnRows`), the
mean matrices built with every reference of `G` and the visitation read on the full skeleton.

Reading: as `derivationEntropy_bracket_rows_total` and `visits_bracket_enclosure_drawnRows`. -/
theorem derivationEntropy_bracket_rows_total_drawnRows {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (cp : G.CutPricing) (s : V) (Γlo Γhi : V → ℝ)
    (hlo : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo)
    (hhi : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares (Γl i))
    (hΓh : ∀ i, (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    (∀ R : V,
      ∑ p : G.Production R, Real.negMulLogLo (cp.rowLo Γlo Γhi R p) (cp.rowHi Γlo Γhi R p) ≤
        ∑ p : G.Production R, Real.negMulLog (cp.drawnRows R p) ∧
      ∑ p : G.Production R, Real.negMulLog (cp.drawnRows R p) ≤
        ∑ p : G.Production R, Real.negMulLogHi (cp.rowLo Γlo Γhi R p) (cp.rowHi Γlo Γhi R p)) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (cp.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      Summable (fun τ : G.Derivation s => Real.negMulLog (τ.prob cp.drawnRows)) ∧
      encloseLo (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi)
          s)
          (fun R => ∑ p : G.Production R, Real.negMulLogLo (cp.rowLo Γlo Γhi R p) (cp.rowHi Γlo Γhi
              R p))
              ≤
        G.derivationEntropy cp.drawnRows s ∧
      G.derivationEntropy cp.drawnRows s ≤
        encloseHi (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi)
            s)
          (fun R => ∑ p : G.Production R, Real.negMulLogHi (cp.rowLo Γlo Γhi R p) (cp.rowHi Γlo Γhi
              R
              p))) ∧
    ∀ R : V,
      Tendsto (fun i => ∑ p : G.Production R,
          Real.negMulLogLo (cp.rowLo (Γl i) (Γh i) R p) (cp.rowHi (Γl i) (Γh i) R p)) l
        (𝓝 (∑ p : G.Production R, Real.negMulLog (cp.drawnRows R p))) ∧
      Tendsto (fun i => ∑ p : G.Production R,
          Real.negMulLogHi (cp.rowLo (Γl i) (Γh i) R p) (cp.rowHi (Γl i) (Γh i) R p)) l
        (𝓝 (∑ p : G.Production R, Real.negMulLog (cp.drawnRows R p))) := by
  exact CutPricing.derivationEntropy_bracket_rows_total cp s Γlo Γhi hlo hhi l Γl Γh
    hΓl hΓh hclose

/-- **E-II-44(f), the divergence, the bracketed law drawing** (II.44(f) at (e), standing clause
(i)). `treeDivergence_bracket_rows_total` at the drawn rows on `G` of every cut pricing, with a
bracket of the cut solve and its row bounds read at the cut triple (`bracket_row_bounds_drawnRows`),
the mean matrices built with every reference of `G` and the visitation read on the full skeleton.

Reading: as `treeDivergence_bracket_rows_total` and `visits_bracket_enclosure_drawnRows`. -/
theorem treeDivergence_bracket_rows_total_drawnRows {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (cp : G.CutPricing) (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (s : V)
    (Γlo Γhi : V → ℝ)
    (hlo : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo)
    (hhi : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares (Γl i))
    (hΓh : ∀ i, (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    (∀ R : V,
      ∑ p : G.Production R, (-Real.negMulLogHi (cp.rowLo Γlo Γhi R p) (cp.rowHi Γlo Γhi R p) -
          cp.rowLo Γlo Γhi R p * Real.log (Q R p)) ≤ VisitKL.rowKL G cp.drawnRows Q R ∧
      VisitKL.rowKL G cp.drawnRows Q R ≤
        ∑ p : G.Production R, (-Real.negMulLogLo (cp.rowLo Γlo Γhi R p) (cp.rowHi Γlo Γhi R p) -
          cp.rowHi Γlo Γhi R p * Real.log (Q R p))) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (cp.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      Summable (fun τ : G.Derivation s =>
        τ.prob cp.drawnRows * (Real.log (τ.prob cp.drawnRows) - Real.log (τ.prob Q))) ∧
      encloseLo (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi)
          s)
          (fun R => ∑ p : G.Production R, (-Real.negMulLogHi (cp.rowLo Γlo Γhi R p) (cp.rowHi Γlo
              Γhi R
              p) -
            cp.rowLo Γlo Γhi R p * Real.log (Q R p))) ≤
        VisitKL.treeDivergence G s cp.drawnRows Q ∧
      VisitKL.treeDivergence G s cp.drawnRows Q ≤
        encloseHi (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi)
            s)
          (fun R => ∑ p : G.Production R, (-Real.negMulLogLo (cp.rowLo Γlo Γhi R p) (cp.rowHi Γlo
              Γhi R
              p) -
            cp.rowHi Γlo Γhi R p * Real.log (Q R p)))) ∧
    ∀ R : V,
      Tendsto (fun i => ∑ p : G.Production R,
          (-Real.negMulLogHi (cp.rowLo (Γl i) (Γh i) R p) (cp.rowHi (Γl i) (Γh i) R p) -
            cp.rowLo (Γl i) (Γh i) R p * Real.log (Q R p))) l
        (𝓝 (VisitKL.rowKL G cp.drawnRows Q R)) ∧
      Tendsto (fun i => ∑ p : G.Production R,
          (-Real.negMulLogLo (cp.rowLo (Γl i) (Γh i) R p) (cp.rowHi (Γl i) (Γh i) R p) -
            cp.rowHi (Γl i) (Γh i) R p * Real.log (Q R p))) l
        (𝓝 (VisitKL.rowKL G cp.drawnRows Q R)) := by
  exact CutPricing.treeDivergence_bracket_rows_total cp Q hQ s Γlo Γhi hlo hhi l Γl
    Γh hΓl hΓh hclose

/-- **E-II-44(f), the divergence, the bracketed law as the reference** (II.44(f) at (e), standing
clause (i)). `treeDivergence_ref_bracket_enclosure_of_drawn_or_mask` at the drawn rows on `G` of
every cut pricing, with a bracket of the cut solve and its row bounds read at the cut triple
(`bracket_row_bounds_drawnRows`), the mean matrices built with every reference of `G` and the
visitation read on the full skeleton.

Reading: as `treeDivergence_ref_bracket_enclosure_of_drawn_or_mask` and
`visits_bracket_enclosure_drawnRows`; "needs `Γ̄^lo > 0`" is read on the cut bracket. -/
theorem treeDivergence_ref_bracket_enclosure_drawnRows {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (cp : G.CutPricing) (s : V) (Q : G.ProdFun)
    (hQ : IsDrawnRows G Q ∨ IsMaskPricingRows G s Q) (Γlo Γhi : V → ℝ)
    (hlo : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo)
    (hhi : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi)
    (hpos : ∀ R, 0 < Γlo R)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares (Γl i))
    (hΓh : ∀ i, (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    (∀ R : V,
      ∑ p : G.Production R, (Q R p * Real.log (Q R p) - Q R p * Real.log (cp.rowHi Γlo Γhi R p)) ≤
        VisitKL.rowKL G Q cp.drawnRows R ∧
      VisitKL.rowKL G Q cp.drawnRows R ≤
        ∑ p : G.Production R, (Q R p * Real.log (Q R p) - Q R p * Real.log (cp.rowLo Γlo Γhi R p)))
            ∧
    (∀ R : V, LawVisitation.visits Q s R ≠ ⊤) ∧
    Summable (fun τ : G.Derivation s =>
      τ.prob Q * (Real.log (τ.prob Q) - Real.log (τ.prob cp.drawnRows))) ∧
    ∑ R, (LawVisitation.visits Q s R).toReal * ∑ p : G.Production R,
        (Q R p * Real.log (Q R p) - Q R p * Real.log (cp.rowHi Γlo Γhi R p)) ≤
      VisitKL.treeDivergence G s Q cp.drawnRows ∧
    VisitKL.treeDivergence G s Q cp.drawnRows ≤
      ∑ R, (LawVisitation.visits Q s R).toReal * ∑ p : G.Production R,
        (Q R p * Real.log (Q R p) - Q R p * Real.log (cp.rowLo Γlo Γhi R p)) ∧
    ∀ R : V,
      Tendsto (fun i => ∑ p : G.Production R,
          (Q R p * Real.log (Q R p) - Q R p * Real.log (cp.rowHi (Γl i) (Γh i) R p))) l
        (𝓝 (VisitKL.rowKL G Q cp.drawnRows R)) ∧
      Tendsto (fun i => ∑ p : G.Production R,
          (Q R p * Real.log (Q R p) - Q R p * Real.log (cp.rowLo (Γl i) (Γh i) R p))) l
        (𝓝 (VisitKL.rowKL G Q cp.drawnRows R)) := by
  exact cp.treeDivergence_ref_bracket_enclosure s
    (hQ.elim Skeleton.isProperLaw_of_isDrawnRows fun h =>
      isProperLaw_of_maskPricingRows h)
    (hQ.elim (Skeleton.isSubcriticalLaw_of_isDrawnRows) fun h =>
      isSubcriticalLaw_of_maskPricingRows h)
    hlo hhi hpos hΓl hΓh hclose

/-- **E-II-44(f), the cross expected charges** (II.44(f) at (e), standing clause (i)).
`expectedCharge_bracket_rows_total` at the drawn rows on `G` of every cut pricing, with a bracket of
the cut solve and its row bounds read at the cut triple (`bracket_row_bounds_drawnRows`), the mean
matrices built with every reference of `G` and the visitation read on the full skeleton.

Reading: as `expectedCharge_bracket_rows_total` and `visits_bracket_enclosure_drawnRows`; `Γ̄^{γ′}_P
= G.expectedCharge B cp.drawnRows` (`γ′` is `B`), the expected `γ′`-charge of the cut law on `G`
(the re-chart reading of standing
clause (ii) by construction, `integral_pathStat_piece_eq_solvedCharge`(b)). -/
theorem expectedCharge_bracket_rows_total_drawnRows {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (cp : G.CutPricing) (s : V) (B : G.ProdFun) (Γlo Γhi : V → ℝ)
    (hlo : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo)
    (hhi : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares (Γl i))
    (hΓh : ∀ i, (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    (∀ R : V,
      ∑ p : G.Production R, (cp.rowLo Γlo Γhi R p * max (B R p) 0 -
          cp.rowHi Γlo Γhi R p * max (-B R p) 0) ≤ G.pricedAvg cp.drawnRows R (B R) ∧
      G.pricedAvg cp.drawnRows R (B R) ≤ ∑ p : G.Production R, (cp.rowHi Γlo Γhi R p * max (B R p) 0
          -
          cp.rowLo Γlo Γhi R p * max (-B R p) 0)) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (cp.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      encloseLo (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi)
          s)
          (fun R => ∑ p : G.Production R, (cp.rowLo Γlo Γhi R p * max (B R p) 0 -
            cp.rowHi Γlo Γhi R p * max (-B R p) 0)) ≤ G.expectedCharge B cp.drawnRows s ∧
      G.expectedCharge B cp.drawnRows s ≤
        encloseHi (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi)
            s)
          (fun R => ∑ p : G.Production R, (cp.rowHi Γlo Γhi R p * max (B R p) 0 -
            cp.rowLo Γlo Γhi R p * max (-B R p) 0))) ∧
    ∀ R : V,
      Tendsto (fun i => ∑ p : G.Production R, (cp.rowLo (Γl i) (Γh i) R p * max (B R p) 0 -
          cp.rowHi (Γl i) (Γh i) R p * max (-B R p) 0)) l
        (𝓝 (G.pricedAvg cp.drawnRows R (B R))) ∧
      Tendsto (fun i => ∑ p : G.Production R, (cp.rowHi (Γl i) (Γh i) R p * max (B R p) 0 -
          cp.rowLo (Γl i) (Γh i) R p * max (-B R p) 0)) l
        (𝓝 (G.pricedAvg cp.drawnRows R (B R))) := by
  exact CutPricing.expectedCharge_bracket_rows_total cp s B Γlo Γhi hlo hhi l Γl
    Γh hΓl hΓh hclose

/-- **E-II-44(f), the code length under a bracket** (II.44(f), at II.36). At every cut pricing,
every table `Q'` and start `s`: given a bracket and a checked vector for its upper rows, the
expected charge at the code-length charge `1 − ln Q'(p)`, the expected size plus the code length in
the code of `Q'`, lies between the two ends computed from the bracket.

Reading: the drawn rows of the cut pricing on `G`, with a bracket of the cut solve; the ends
`chargeEndLo`, `chargeEndHi` are those of `expectedCharge_bracket_rows_total_drawnRows` at `B` the
code-length charge `codeLengthCharge Q'`. The code length alone is that statement at `B = −ln Q'`.
-/
theorem codeLength_mem_ends_drawnRows {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    (cp : G.CutPricing) (s : V) (Q' : G.ProdFun) {Γlo Γhi : V → ℝ}
    (hlo : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo)
    (hhi : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi)
    {z : V → ℝ} {ϑ : ℝ} (hz : ∀ R, 0 < z R) (hϑ : ϑ < 1)
    (hcert : ∀ R, (G.meanMatrix (cp.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) :
    chargeEndLo (G := G) (cp.rowLo Γlo Γhi) (cp.rowHi Γlo Γhi) s (G.codeLengthCharge Q') ≤
        G.expectedCharge (G.codeLengthCharge Q') cp.drawnRows s ∧
      G.expectedCharge (G.codeLengthCharge Q') cp.drawnRows s ≤
        chargeEndHi (G := G) (cp.rowLo Γlo Γhi) (cp.rowHi Γlo Γhi) s (G.codeLengthCharge Q') := by
  exact cp.codeLength_mem_ends s Q' hlo hhi hz hϑ hcert

/-- **E-II-44(f), the enclosure of an expected charge closes** (II.44(f)). Along any brackets of the
cut solve whose two ends come together, the two ends of the enclosure of the expected `B`-charge
tend to it, for every real production function `B`. -/
theorem tendsto_expectedChargeEnds_drawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} (cp : G.CutPricing) (s : V) (B : G.ProdFun) {ι : Type*} (l : Filter ι)
    (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares (Γl i))
    (hΓh : ∀ i, (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    Tendsto (fun i => chargeEndLo (G := G) (cp.rowLo (Γl i) (Γh i)) (cp.rowHi (Γl i) (Γh i)) s B) l
        (𝓝 (G.expectedCharge B cp.drawnRows s)) ∧
      Tendsto (fun i => chargeEndHi (G := G) (cp.rowLo (Γl i) (Γh i)) (cp.rowHi (Γl i) (Γh i))
        s B) l
        (𝓝 (G.expectedCharge B cp.drawnRows s)) := by
  exact cp.tendsto_expectedChargeEnds s B l Γl Γh hΓl hΓh hclose

/-- **E-II-44(f), the enclosure of the code length closes** (II.44(f)). In the setting of
`tendsto_expectedChargeEnds_drawnRows`, the two ends of `codeLength_mem_ends_drawnRows` tend to that
expected charge. -/
theorem tendsto_codeLengthEnds_drawnRows {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    (cp : G.CutPricing) (s : V) (Q' : G.ProdFun) {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares (Γl i))
    (hΓh : ∀ i, (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    Tendsto (fun i => chargeEndLo (G := G) (cp.rowLo (Γl i) (Γh i)) (cp.rowHi (Γl i) (Γh i)) s
        (G.codeLengthCharge Q')) l (𝓝 (G.expectedCharge (G.codeLengthCharge Q') cp.drawnRows s)) ∧
      Tendsto (fun i => chargeEndHi (G := G) (cp.rowLo (Γl i) (Γh i)) (cp.rowHi (Γl i) (Γh i)) s
        (G.codeLengthCharge Q')) l (𝓝 (G.expectedCharge (G.codeLengthCharge Q') cp.drawnRows
          s)) := by
  exact cp.tendsto_codeLengthEnds s Q' l Γl Γh hΓl hΓh hclose

/-- **E-II-44(f), the exchange rate under a bracket** (II.44(f), at II.36). At every cut pricing,
start `s` and positive charges `A` and `B`: given a bracket and a checked vector for its upper rows,
the exchange rate `xr_{A→B}` is at least the lower end at `B` over the upper end at `A`. Where the
lower end at `A` is positive, it is at most the upper end at `B` over the lower end at `A`.

Reading: `xr_{A→B}` is `exchangeRate`, the quotient of the two expected charges; the ends as in
`codeLength_mem_ends_drawnRows`. -/
theorem exchangeRate_mem_ends_drawnRows {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    (cp : G.CutPricing) (s : V) {A B : G.ProdFun} (hA : G.IsPositiveCharge A)
    (hB : G.IsPositiveCharge B) {Γlo Γhi : V → ℝ}
    (hlo : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo)
    (hhi : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi)
    {z : V → ℝ} {ϑ : ℝ} (hz : ∀ R, 0 < z R) (hϑ : ϑ < 1)
    (hcert : ∀ R, (G.meanMatrix (cp.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) :
    chargeEndLo (G := G) (cp.rowLo Γlo Γhi) (cp.rowHi Γlo Γhi) s B /
        chargeEndHi (G := G) (cp.rowLo Γlo Γhi) (cp.rowHi Γlo Γhi) s A ≤
          G.exchangeRate cp.drawnRows A B s ∧
      (0 < chargeEndLo (G := G) (cp.rowLo Γlo Γhi) (cp.rowHi Γlo Γhi) s A →
        G.exchangeRate cp.drawnRows A B s ≤
          chargeEndHi (G := G) (cp.rowLo Γlo Γhi) (cp.rowHi Γlo Γhi) s B /
          chargeEndLo (G := G) (cp.rowLo Γlo Γhi) (cp.rowHi Γlo Γhi) s A) := by
  exact cp.exchangeRate_mem_ends s hA hB hlo hhi hz hϑ hcert

/-- **E-II-44(f), the enclosure of the exchange rate closes** (II.44(f)). Along any brackets of the
cut solve whose two ends come together, for a positive charge `A` and a real production function
`B`: the lower end at `A` is eventually positive, and both quotients of
`exchangeRate_mem_ends_drawnRows` tend to `xr_{A→B}`. How fast is not stated. -/
theorem tendsto_exchangeRateEnds_drawnRows {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    (cp : G.CutPricing) (s : V) {A : G.ProdFun} (hA : G.IsPositiveCharge A) (B : G.ProdFun)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares (Γl i))
    (hΓh : ∀ i, (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    (∀ᶠ i in l, 0 < chargeEndLo (G := G) (cp.rowLo (Γl i) (Γh i)) (cp.rowHi (Γl i) (Γh i)) s A) ∧
      Tendsto (fun i => chargeEndLo (G := G) (cp.rowLo (Γl i) (Γh i)) (cp.rowHi (Γl i) (Γh i)) s B /
          chargeEndHi (G := G) (cp.rowLo (Γl i) (Γh i)) (cp.rowHi (Γl i) (Γh i)) s A) l
        (𝓝 (G.exchangeRate cp.drawnRows A B s)) ∧
      Tendsto (fun i => chargeEndHi (G := G) (cp.rowLo (Γl i) (Γh i)) (cp.rowHi (Γl i) (Γh i)) s B /
          chargeEndLo (G := G) (cp.rowLo (Γl i) (Γh i)) (cp.rowHi (Γl i) (Γh i)) s A) l
        (𝓝 (G.exchangeRate cp.drawnRows A B s)) := by
  exact cp.tendsto_exchangeRateEnds s hA B l Γl Γh hΓl hΓh hclose

/-- **E-II-44(f), pointing** (II.44(f) at (e), standing clause (i)).
`pointed_nodeCountMass_bracket_enclosure` at the drawn rows on `G` of every cut pricing, with a
bracket of the cut solve and its row bounds read at the cut triple (`bracket_row_bounds_drawnRows`),
the mean matrices built with every reference of `G` and the visitation read on the full skeleton.

Reading: as `pointed_nodeCountMass_bracket_enclosure` and `visits_bracket_enclosure_drawnRows`. -/
theorem pointed_nodeCountMass_bracket_enclosure_drawnRows {V : Type*} [Fintype V] [DecidableEq V] (G
    : Skeleton V)
    (cp : G.CutPricing) (s : V) (Γlo Γhi : V → ℝ)
    (hlo : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo)
    (hhi : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi)
 :
    (∀ R : V, G.pricedAvg cp.drawnRows R (G.unitCharge R) = 1) ∧
    ∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (cp.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
    Summable (fun τ : G.Derivation s =>
      τ.prob cp.drawnRows * (DerivationLaw.nodeCount τ : ℝ)) ∧
    encloseLo (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi) s)
        (fun _ => 1) ≤
      ∑' τ : G.Derivation s, τ.prob cp.drawnRows * (DerivationLaw.nodeCount τ : ℝ) ∧
    ∑' τ : G.Derivation s, τ.prob cp.drawnRows * (DerivationLaw.nodeCount τ : ℝ) ≤
      encloseHi (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi)
          s)
        (fun _ => 1) := by
  exact ⟨fun R => LawVisitation.pricedAvg_unitCharge cp.drawnRows_isProperLaw R,
    fun z ϑ hz hϑ hcert =>
      (CutPricing.nodeCountMass_bracket_enclosure cp s hlo hhi hz hϑ
        hcert).2⟩

/-- **E-II-44(f), the variance** (II.44(f) at (e), standing clause (i)).
`variance_bracket_rows_total` at the drawn rows on `G` of every cut pricing, with a bracket of the
cut solve and its row bounds read at the cut triple (`bracket_row_bounds_drawnRows`), the mean
matrices built with every reference of `G`, the visitation read on the full skeleton, and the means,
conditional means and sources read at the drawn rows on `G` (`drawn_statistic_moment_system`).

Reading: as `variance_bracket_rows_total` and `visits_bracket_enclosure_drawnRows`;
`φ^f = G.statMean cp.drawnRows cp.output_isProperLaw f`, the total under
`G.derivationMeasure cp.drawnRows cp.output_isProperLaw s`. -/
theorem variance_bracket_rows_total_drawnRows {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (cp : G.CutPricing) (s : V) (f : G.ProdFun) (Γlo Γhi : V → ℝ)
    (hlo : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo)
    (hhi : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi)
    (μlo μhi : V → ℝ)
    (hμ : ∀ S, μlo S ≤ G.statMean cp.drawnRows cp.output_isProperLaw f S ∧
      G.statMean cp.drawnRows cp.output_isProperLaw f S ≤ μhi S)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares (Γl i))
    (hΓh : ∀ i, (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) (ml mh : ι → V → ℝ)
    (hml : ∀ S, Tendsto (fun i => ml i S) l
      (𝓝 (G.statMean cp.drawnRows cp.output_isProperLaw f S)))
    (hmh : ∀ S, Tendsto (fun i => mh i S) l
      (𝓝 (G.statMean cp.drawnRows cp.output_isProperLaw f S))) :
    (∀ (R : V) (p : G.Production R),
      G.prodCharge f μlo p ≤ G.prodCharge f (G.statMean cp.drawnRows cp.output_isProperLaw f) p ∧
      G.prodCharge f (G.statMean cp.drawnRows cp.output_isProperLaw f) p ≤ G.prodCharge f μhi p) ∧
    (∀ R : V,
      Real.rowSpreadLo (cp.rowLo Γlo Γhi R) (fun p => G.prodCharge f μlo p)
          (fun p => G.prodCharge f μhi p) (μlo R) (μhi R) ≤
        G.varSource cp.drawnRows f (G.statMean cp.drawnRows cp.output_isProperLaw f) R ∧
      G.varSource cp.drawnRows f (G.statMean cp.drawnRows cp.output_isProperLaw f) R ≤
        Real.rowSpreadHi (cp.rowHi Γlo Γhi R) (fun p => G.prodCharge f μlo p)
          (fun p => G.prodCharge f μhi p) (μlo R) (μhi R)) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (cp.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      encloseLo (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi)
          s)
          (fun R => Real.rowSpreadLo (cp.rowLo Γlo Γhi R) (fun p => G.prodCharge f μlo p)
            (fun p => G.prodCharge f μhi p) (μlo R) (μhi R)) ≤
        variance (fun τ : G.Derivation s => τ.pathStat f)
          (G.derivationMeasure cp.drawnRows cp.output_isProperLaw s) ∧
      variance (fun τ : G.Derivation s => τ.pathStat f)
          (G.derivationMeasure cp.drawnRows cp.output_isProperLaw s) ≤
        encloseHi (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi)
            s)
          (fun R => Real.rowSpreadHi (cp.rowHi Γlo Γhi R) (fun p => G.prodCharge f μlo p)
            (fun p => G.prodCharge f μhi p) (μlo R) (μhi R))) ∧
    ∀ R : V,
      Tendsto (fun i => Real.rowSpreadLo (cp.rowLo (Γl i) (Γh i) R) (fun p => G.prodCharge f (ml i)
          p)
          (fun p => G.prodCharge f (mh i) p) (ml i R) (mh i R)) l
        (𝓝 (G.varSource cp.drawnRows f (G.statMean cp.drawnRows cp.output_isProperLaw f) R)) ∧
      Tendsto (fun i => Real.rowSpreadHi (cp.rowHi (Γl i) (Γh i) R) (fun p => G.prodCharge f (ml i)
          p)
          (fun p => G.prodCharge f (mh i) p) (ml i R) (mh i R)) l
        (𝓝 (G.varSource cp.drawnRows f (G.statMean cp.drawnRows cp.output_isProperLaw f) R)) := by
  exact CutPricing.variance_bracket_rows_total cp s f Γlo Γhi hlo hhi μlo μhi hμ l
    Γl Γh hΓl hΓh hclose ml mh hml hmh

/-- **E-II-44(f), the covariance** (II.44(f) at (e), standing clause (i)).
`covariance_bracket_rows_total` at the drawn rows on `G` of every cut pricing, with a bracket of the
cut solve and its row bounds read at the cut triple (`bracket_row_bounds_drawnRows`), the mean
matrices built with every reference of `G`, the visitation read on the full skeleton, and the means,
conditional means and sources read at the drawn rows on `G` (`drawn_statistic_moment_system`).

Reading: as `covariance_bracket_rows_total` and `visits_bracket_enclosure_drawnRows`;
`φ^f = G.statMean cp.drawnRows cp.output_isProperLaw f` (and at `f′`), the total under
`G.derivationMeasure cp.drawnRows cp.output_isProperLaw s`. -/
theorem covariance_bracket_rows_total_drawnRows {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (cp : G.CutPricing) (s : V) (f f' : G.ProdFun) (Γlo Γhi : V → ℝ)
    (hlo : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo)
    (hhi : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi)
    (μlo μhi μlo' μhi' : V → ℝ)
    (hμ : ∀ S, μlo S ≤ G.statMean cp.drawnRows cp.output_isProperLaw f S ∧
      G.statMean cp.drawnRows cp.output_isProperLaw f S ≤ μhi S)
    (hμ' : ∀ S, μlo' S ≤ G.statMean cp.drawnRows cp.output_isProperLaw f' S ∧
      G.statMean cp.drawnRows cp.output_isProperLaw f' S ≤ μhi' S)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares (Γl i))
    (hΓh : ∀ i, (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) (ml mh ml' mh' : ι → V → ℝ)
    (hml : ∀ S, Tendsto (fun i => ml i S) l
      (𝓝 (G.statMean cp.drawnRows cp.output_isProperLaw f S)))
    (hmh : ∀ S, Tendsto (fun i => mh i S) l
      (𝓝 (G.statMean cp.drawnRows cp.output_isProperLaw f S)))
    (hml' : ∀ S, Tendsto (fun i => ml' i S) l
      (𝓝 (G.statMean cp.drawnRows cp.output_isProperLaw f' S)))
    (hmh' : ∀ S, Tendsto (fun i => mh' i S) l
      (𝓝 (G.statMean cp.drawnRows cp.output_isProperLaw f' S))) :
    (∀ (R : V) (p : G.Production R),
      G.prodCharge f μlo p ≤ G.prodCharge f (G.statMean cp.drawnRows cp.output_isProperLaw f) p ∧
      G.prodCharge f (G.statMean cp.drawnRows cp.output_isProperLaw f) p ≤ G.prodCharge f μhi p ∧
      G.prodCharge f' μlo' p ≤ G.prodCharge f' (G.statMean cp.drawnRows cp.output_isProperLaw f') p
          ∧
      G.prodCharge f' (G.statMean cp.drawnRows cp.output_isProperLaw f') p ≤
        G.prodCharge f' μhi' p) ∧
    (∀ R : V,
      Real.rowCoSpreadLo (cp.rowLo Γlo Γhi R) (cp.rowHi Γlo Γhi R) (fun p => G.prodCharge f μlo p)
          (fun p => G.prodCharge f μhi p) (fun p => G.prodCharge f' μlo' p)
          (fun p => G.prodCharge f' μhi' p) (μlo R) (μhi R) (μlo' R) (μhi' R) ≤
        G.covSource cp.drawnRows f f' (G.statMean cp.drawnRows cp.output_isProperLaw f)
          (G.statMean cp.drawnRows cp.output_isProperLaw f') R ∧
      G.covSource cp.drawnRows f f' (G.statMean cp.drawnRows cp.output_isProperLaw f)
          (G.statMean cp.drawnRows cp.output_isProperLaw f') R ≤
        Real.rowCoSpreadHi (cp.rowLo Γlo Γhi R) (cp.rowHi Γlo Γhi R) (fun p => G.prodCharge f μlo p)
          (fun p => G.prodCharge f μhi p) (fun p => G.prodCharge f' μlo' p)
          (fun p => G.prodCharge f' μhi' p) (μlo R) (μhi R) (μlo' R) (μhi' R)) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (cp.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      encloseLo (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi)
          s)
          (fun R => Real.rowCoSpreadLo (cp.rowLo Γlo Γhi R) (cp.rowHi Γlo Γhi R)
            (fun p => G.prodCharge f μlo p) (fun p => G.prodCharge f μhi p)
            (fun p => G.prodCharge f' μlo' p) (fun p => G.prodCharge f' μhi' p)
            (μlo R) (μhi R) (μlo' R) (μhi' R)) ≤
        covariance (fun τ : G.Derivation s => τ.pathStat f)
          (fun τ : G.Derivation s => τ.pathStat f')
          (G.derivationMeasure cp.drawnRows cp.output_isProperLaw s) ∧
      covariance (fun τ : G.Derivation s => τ.pathStat f)
          (fun τ : G.Derivation s => τ.pathStat f')
          (G.derivationMeasure cp.drawnRows cp.output_isProperLaw s) ≤
        encloseHi (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi)
            s)
          (fun R => Real.rowCoSpreadHi (cp.rowLo Γlo Γhi R) (cp.rowHi Γlo Γhi R)
            (fun p => G.prodCharge f μlo p) (fun p => G.prodCharge f μhi p)
            (fun p => G.prodCharge f' μlo' p) (fun p => G.prodCharge f' μhi' p)
            (μlo R) (μhi R) (μlo' R) (μhi' R))) ∧
    ∀ R : V,
      Tendsto (fun i => Real.rowCoSpreadLo (cp.rowLo (Γl i) (Γh i) R) (cp.rowHi (Γl i) (Γh i) R)
          (fun p => G.prodCharge f (ml i) p) (fun p => G.prodCharge f (mh i) p)
          (fun p => G.prodCharge f' (ml' i) p) (fun p => G.prodCharge f' (mh' i) p)
          (ml i R) (mh i R) (ml' i R) (mh' i R)) l
        (𝓝 (G.covSource cp.drawnRows f f' (G.statMean cp.drawnRows cp.output_isProperLaw f)
          (G.statMean cp.drawnRows cp.output_isProperLaw f') R)) ∧
      Tendsto (fun i => Real.rowCoSpreadHi (cp.rowLo (Γl i) (Γh i) R) (cp.rowHi (Γl i) (Γh i) R)
          (fun p => G.prodCharge f (ml i) p) (fun p => G.prodCharge f (mh i) p)
          (fun p => G.prodCharge f' (ml' i) p) (fun p => G.prodCharge f' (mh' i) p)
          (ml i R) (mh i R) (ml' i R) (mh' i R)) l
        (𝓝 (G.covSource cp.drawnRows f f' (G.statMean cp.drawnRows cp.output_isProperLaw f)
          (G.statMean cp.drawnRows cp.output_isProperLaw f') R)) := by
  exact CutPricing.covariance_bracket_rows_total cp s f f' Γlo Γhi hlo hhi μlo μhi
    μlo' μhi' hμ hμ' l Γl Γh hΓl hΓh hclose ml mh ml' mh' hml hmh hml' hmh'

/-! ### The cross collision system of two laws (II.D22, II.45) -/

/-- **E-II-45(a)** (II.45, the cross collision system: least solution in `[0, 1]`). For two
laws `μ, μ′` of pricings on one skeleton, the cross collision system
`Y(R) = Σ_p μ(p|R) μ′(p|R) Π_S Y(S)^{c_p(S)}` (II.D22) has a least solution, and its value at
every rule lies in `[0, 1]`.

Reading: the system is the tree system at the coefficient `ofReal (μ(p|R) μ′(p|R))`
(`TreeSystem.treeStep`), its least solution in `[0, ∞]^V` is `CrossCollision.crossCollisionSum μ ν`
(least among all solutions in `[0, ∞]`, hence among those in `[0, 1]`); "in `[0, 1]`" is `≤ 1`,
nonnegativity being the type. Widened: the laws are any two proper laws on `G` (`IsProperLaw`:
nonnegative rows summing to one at every rule); subcriticality, which "of pricings" also supplies,
is not used by this clause and is not assumed; no admissibility clause is assumed (the clause holds
at every skeleton). -/
theorem crossCollisionSum_least_le_one {V : Type*} [Fintype V] (G : Skeleton V) (μ ν : G.ProdFun)
    (hμ : G.IsProperLaw μ) (hν : G.IsProperLaw ν) :
    IsLeast {Y : V → ℝ≥0∞ | TreeSystem.treeStep (fun T p => ENNReal.ofReal (μ T p * ν T p)) Y = Y}
      (CrossCollision.crossCollisionSum μ ν) ∧
    ∀ R : V, CrossCollision.crossCollisionSum μ ν R ≤ 1 := by
  exact ⟨CrossCollision.isLeast_crossCollisionSum μ ν,
    CrossCollision.crossCollisionSum_le_one hμ hν⟩

/-- **E-II-45(b)** (II.45, the value of the cross collision system). For two laws `μ, μ′` of
pricings on one skeleton and every start `s`, the least solution of the cross collision system at
`s` is the cross collision mass `⟨μ, μ′⟩ = Σ_τ μ(τ) μ′(τ)` of the two derivation laws from `s`
(at `μ = μ′` this is the collision probability `Y_2`,
`crossCollisionSum_self_eq_poweredSum_two`).

Reading: "laws of pricings" is read as what a pricing supplies to its law: a proper law
(`IsProperLaw`) that is subcritical (`IsSubcriticalLaw`, spectral radius of the mean matrix below
one); every pricing output and every cut law is such (library `PricedGrammar.output_isProperLaw` and
the subcriticality of pricing outputs), so the statement covers every pricing. `⟨μ, μ′⟩` is
`Occupancy.crossCollisionMass` of the two derivation measures `G.derivationMeasure · · s`, in
`[0, ∞]`; a start `s` is any rule (II.D1). -/
theorem crossCollisionMass_derivationMeasure {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (μ ν : G.ProdFun) (hμ : G.IsProperLaw μ) (hμs : G.IsSubcriticalLaw μ)
    (hν : G.IsProperLaw ν) (hνs : G.IsSubcriticalLaw ν) (s : V) :
    Occupancy.crossCollisionMass (G.derivationMeasure μ hμ s) (G.derivationMeasure ν hν s) =
      CrossCollision.crossCollisionSum μ ν s := by
  exact CrossCollision.crossCollisionMass_derivationMeasure hμ hμs hν hνs s

/-- **E-II-45(c)** (II.45, the tangent of the cross collision system). For two proper
subcritical laws `μ, μ′` on one skeleton, the tangent (Jacobian) of the cross collision system at
its least solution has spectral radius strictly below one.

Reading: the tangent at `y` is `TreeSystem.treeJacobian` at the coefficient `ofReal (μ(p|R)
μ′(p|R))`,
its `(R, S)` entry `Σ_p μ(p|R) μ′(p|R) c_p(S) y(S)^{c_p(S) − 1} Π_{S′ ≠ S} y(S′)^{c_p(S′)}`, read at
the least solution `y = (crossCollisionSum μ ν).toReal` (finite, in `[0, 1]` by
`crossCollisionSum_least_le_one`); the spectral radius is that of the whole matrix (`realRadius`),
which bounds every component radius. "Laws of pricings" as in `crossCollisionMass_derivationMeasure`
(proper and subcritical are what a pricing supplies). Widened: the clause asks both laws
subcritical; only `μ` is assumed subcritical (`ν` proper), which covers the clause's case — the
tangent is dominated by the mean matrix of either law, and the cross system is symmetric. -/
theorem realRadius_treeJacobian_crossCollisionSum_lt_one {V : Type*} [Fintype V] [DecidableEq V] (G
    : Skeleton V)
    (μ ν : G.ProdFun) (hμ : G.IsProperLaw μ) (hμs : G.IsSubcriticalLaw μ)
    (hν : G.IsProperLaw ν) :
    realRadius (TreeSystem.treeJacobian (fun T p => ENNReal.ofReal (μ T p * ν T p))
      (fun S => (CrossCollision.crossCollisionSum μ ν S).toReal)) < 1 := by
  exact CrossCollision.realRadius_treeJacobian_crossCollisionSum_lt_one hμ hμs hν

/-- **E-II-45, one law twice** (II.45, "at `μ = μ′` it is `Y_2`"). For a law `μ` on a skeleton, the
least solution of the cross collision system of `μ` with itself is, at every rule, the collision
probability `Y_2(R) = Σ_τ μ(τ)²` of II.D7.

Reading: `Y_2 = G.poweredSum μ 2`. Widened: `μ` is any table of nonnegative rows. -/
theorem crossCollisionSum_self_eq_poweredSum_two {V : Type*} [Fintype V] (G : Skeleton V)
    (μ : G.ProdFun) (hμ : ∀ (T : V) (p : G.Production T), 0 ≤ μ T p) :
    ∀ R : V, CrossCollision.crossCollisionSum μ μ R = G.poweredSum μ 2 R := by
  exact fun R => CrossCollision.crossCollisionSum_self μ hμ R

/-! ## Enumeration (II.D24; II.46–II.49) -/

/-- **E-II-46** (II.46, the size decay rate is bounded by every component radius). At every priced
grammar (every cut law of a cut pricing included) and every `C ∈ cyc(G)` reachable from the
start, the size decay rate `r` (II.D8) satisfies `r ≤ −ln ρ_C`.

Reading: `r = G.sizeDecayRate Q s` in `EReal`, so the bound is an `EReal` inequality against the
coercion of `−ln ρ_C`; `ρ_C` is the component radius of the mean matrix of the rows on `G`; "`C`
reachable from the start" is `Skeleton.ReachesSet G s C`: some rule of `C` is reached from `s`.

Widened: preconditioning at `s` is not read, and `s` is any rule. -/
theorem sizeDecayRate_le_neg_log_componentRadius_of_isPricedRows {V : Type*} [Fintype V]
    [DecidableEq V] (G : Skeleton V) (s : V) (hprod : G.Productive) :
    ∀ Q : G.ProdFun, IsDrawnRows G Q →
      ∀ C ∈ Condensation.cycComponents G, Skeleton.ReachesSet G s C →
        G.sizeDecayRate Q s ≤
          ((-Real.log (componentRadius (G.meanMatrix Q) C) : ℝ) : EReal) := by
  exact fun Q hQ C hC hreach =>
    sizeDecayRate_le_neg_log_componentRadius hprod
      (Skeleton.isProperLaw_of_isDrawnRows hQ)
      (Skeleton.isPositiveLaw_of_isDrawnRows hQ)
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) hC hreach

/-- **E-II-47** (II.47, with II.D8, II.24). At every proper subcritical rows `P` on a skeleton (the
rows of every priced grammar and of every base law among them) and rule `R`, for every `n ≥ 1`:
`|Der_n(R)| = S^R_n(0)` and `p^R_n := P_R(|τ| = n) = S^R_n(1)` (II.D8), both finite, and at every
real order `β`, `0` and `1` among them, `S^R_n(β)` is given by the recursion II.24 from the values
at lengths below `n`; `Σ_n p^R_n = 1` (the law is proper).

Reading: `P` is any proper subcritical rows on `G` (the rows of a base law, that is a proper,
strictly positive, subcritical law, a priced grammar's output and a cut pricing's drawn rows among
them, I.21, I.22); `|Der_n(R)|` is the exact count `DerivationSizeCount.exactCount G R n`;
`S^R_n(β)` is `G.strataSum P R n β`; `P_R` is the derivation measure from `R`; the recursion is
E-II-24's form (the compositions of `n − 1` over the references of a production; every summand reads
lengths `≤ n − 1`); the total mass is summed over all lengths.

Widened: productivity `hG`, preconditioning `hpre` and the base's positivity
`hPpos`
(and
with them the start `s`) are not read. -/
theorem derivationMeasure_nodeCount_eq_strataSum_one {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) :
    (∀ (R : V) (n : ℕ), 1 ≤ n →
      (DerivationSizeCount.exactCount G R n : ℝ≥0∞) = G.strataSum P R n 0 ∧
      G.derivationMeasure P hPp R {τ | DerivationLaw.nodeCount τ = n} =
        G.strataSum P R n 1 ∧
      G.strataSum P R n 0 ≠ ⊤ ∧ G.strataSum P R n 1 ≠ ⊤ ∧
      ∀ β : ℝ,
        G.strataSum P R n β =
          ∑ p : G.Production R, ENNReal.ofReal (P R p) ^ β *
            ∑' f : {f : (Σ T : V, Fin (G.mult R p T)) → ℕ // ∑ i, f i = n - 1},
              ∏ i, G.strataSum P i.1 (f.val i) β) ∧
    ∀ R : V,
      ∑' n : ℕ, G.derivationMeasure P hPp R {τ | DerivationLaw.nodeCount τ = n} = 1 := by
  exact ⟨fun R n hn => ⟨Skeleton.exactCount_eq_strataSum_zero P R n,
      SizeEquipartition.derivationMeasure_nodeCount_eq hPp hPsub R n, strataSum_zero_ne_top P R n,
      strataSum_one_ne_top P R n, fun β => SelfLoopCensus.strataSum_root_split P hPp.1 β hn⟩,
      tsum_derivationMeasure_nodeCount_eq_one hPp hPsub⟩

open scoped Classical in
/-- **E-II-48(a)** (II.48(a), with II.D24, II.47). For every grammar, rule `R`
and
length `n`: `unrank_{R,n}` is a bijection from `{0, …, |Der_n(R)| − 1}` onto `Der_n(R)`
inverse to `rank_{R,n}`, computed from the tables of II.47 at order `0` by the recursion of II.D24
(the root production by the cumulative counts of the productions, then the children's lengths by
the cumulative counts of the compositions, then the children's ranks by mixed radix).

Reading: the order data is any `SizeEnumeration.EnumOrder G` (an order on the productions of every
rule and on the references of every production); `unrank_{R,n}` and `rank_{R,n}` are the library
`SizeEnumeration.unrank o R n` (on `Fin |Der_n(R)|`) and `SizeEnumeration.rank o` (the position in
the canonical list of its own length); "a bijection onto `Der_n(R)` inverse to `rank`" is: every
unrank has length `n` and rank its index, and every derivation of size `n` is an unrank; "computed
... by the recursion" is the position formula of a derivation `node p ch`: the counts of the
productions before `p` (each `Σ` over its length tuples of the product of the children's counts),
plus the counts of the length tuples of `p` before the children's own, plus the children's ranks in
mixed radix along the order of the references, the first child most significant — every count a
table value `|Der_k(S)|` (`exactCount`, II.47's `S^S_k(0)`). The formula determines the recursive
unranking (unrank inverts rank).

Widened: productivity `hG`, preconditioning `hpre` (and with
them
the start `s`) and the premise `1 ≤ n` of the conclusion are not read. -/
theorem unrank_bijection_rank_recursion {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (o : SizeEnumeration.EnumOrder G) :
    (∀ (R : V) (n : ℕ),
      (∀ i : Fin (DerivationSizeCount.exactCount G R n),
        DerivationLaw.nodeCount (SizeEnumeration.unrank o R n i) = n ∧
        SizeEnumeration.rank o (SizeEnumeration.unrank o R n i) = i) ∧
      ∀ τ : G.Derivation R, DerivationLaw.nodeCount τ = n →
        ∃ i : Fin (DerivationSizeCount.exactCount G R n), SizeEnumeration.unrank o R n i = τ) ∧
    ∀ (R : V) (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S),
      SizeEnumeration.rank o (Skeleton.Derivation.node p ch) =
        (((o.prods R).takeWhile fun p' => p' ≠ p).map fun p' =>
            ((SizeEnumeration.sizeTuples o p'
                (∑ c : Σ S, Fin (G.mult R p S), DerivationLaw.nodeCount (ch c.1 c.2))).map
              fun sz => ((o.refs p').map fun c =>
                DerivationSizeCount.exactCount G c.1 (sz c)).prod).sum).sum +
          ((List.takeWhile (fun sz => sz ≠ fun c => DerivationLaw.nodeCount (ch c.1 c.2))
              (SizeEnumeration.sizeTuples o p
                (∑ c : Σ S, Fin (G.mult R p S), DerivationLaw.nodeCount (ch c.1 c.2)))).map
            fun sz => ((o.refs p).map fun c =>
              DerivationSizeCount.exactCount G c.1 (sz c)).prod).sum +
          (o.refs p).foldl (fun acc c => acc * DerivationSizeCount.exactCount G c.1
              (DerivationLaw.nodeCount (ch c.1 c.2)) + SizeEnumeration.rank o (ch c.1 c.2))
            0 := by
  exact ⟨fun R n => SizeEnumeration.unrank_bijection o R n,
    fun R p ch => SizeEnumeration.rank_node o p ch⟩

/-- **E-II-48(b)** (II.48(b), with II.D24). For every productive grammar:
`idx` is a bijection from `Der(s)` onto `{0, …, |Der(s)| − 1}` (onto `ℕ` when a cyclic component is
reachable
from `s`), nondecreasing in size: the derivations at indices `i, …, i + k − 1` are `k` unranks,
and listing is running the index.

Reading: as `unrank_bijection_rank_recursion`; `idx` is the library `SizeEnumeration.globalIndex o`
(the counts of the shorter lengths plus the rank); `|Der(s)|` is `Nat.card (G.Derivation s)` when
`Der(s)` is finite; "nondecreasing in size" is: a shorter derivation has a smaller index; "the
derivation at index `i` is an unrank, and listing is running the index" is: the library
`globalUnrank o s i` (the unrank at the length where the cumulative counts pass `i`, of the
remainder) returns `τ` exactly when `idx(τ) = i`.

Widened: preconditioning `hpre` is not read. -/
theorem globalIndex_bijection_nodeCount_monotone {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (hG : G.Productive)
    (o : SizeEnumeration.EnumOrder G) :
    Function.Injective (SizeEnumeration.globalIndex o : G.Derivation s → ℕ) ∧
    (Finite (G.Derivation s) →
      Set.range (SizeEnumeration.globalIndex o : G.Derivation s → ℕ) =
        Set.Iio (Nat.card (G.Derivation s))) ∧
    (¬ Condensation.IsAcyclicBelow G s →
      Function.Surjective (SizeEnumeration.globalIndex o : G.Derivation s → ℕ)) ∧
    (∀ τ τ' : G.Derivation s,
      DerivationLaw.nodeCount τ < DerivationLaw.nodeCount τ' →
        SizeEnumeration.globalIndex o τ < SizeEnumeration.globalIndex o τ') ∧
    ∀ (i : ℕ) (τ : G.Derivation s),
      SizeEnumeration.globalUnrank o s i = some τ ↔ SizeEnumeration.globalIndex o τ = i := by
  exact ⟨SizeEnumeration.globalIndex_injective o s,
    fun _ => SizeEnumeration.range_globalIndex_eq_Iio o s,
    fun h => SizeEnumeration.surjective_globalIndex_of_not_isAcyclicBelow o hG h,
    fun _ _ h => SizeEnumeration.globalIndex_lt_of_nodeCount_lt o h,
    fun i τ => SizeEnumeration.globalUnrank_eq_some_iff o s i τ⟩

/-- **E-II-48(c)** (II.48(c), with I.29(c)). The exact-length uniform sampler.
For every size `n`, the image of the uniform law on `{0, …, |Der_n(s)| − 1}` under `unrank_{s,n}`
is
the uniform law on `Der_n(s)`, which is the flat law of I.29 given the length `n`, at every
parameter (I.29(c)).

Reading: as `unrank_bijection_rank_recursion`; `n` is any length (the clause's `n ∈ 𝕃`, `𝕃` the
attainable sizes `G.attainableSizes s`, is not needed); the uniform law on
`{0, …, |Der_n(s)| − 1}` is `|Der_n(s)|⁻¹ • Measure.count` on `Fin |Der_n(s)|`, its image
`Measure.map (unrank o s n)`, compared on singletons with the uniform law on `Der_n(s)`
(`|Der_n(s)|⁻¹` on the derivations of size `n`, `0` elsewhere); the flat law of I.29 at
`x ∈ (0, x_G)` is the derivation law of the rows `G.sizeTiltRows G.unitCharge x` (every proof that
they are proper), given the length `n` (`ProbabilityTheory.cond`), read at the derivations of length
`n`, as E-I-29(c) reads it.

Widened: the hypothesis `hn : n ∈ G.attainableSizes s` is not read. -/
theorem map_unrank_uniform_eq_cond_sizeTiltRows {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (hG : G.Productive) (hpre : G.IsPreconditioned s)
    (o : SizeEnumeration.EnumOrder G) (n : ℕ) :
    (∀ τ : G.Derivation s,
      Measure.map (SizeEnumeration.unrank o s n)
          (((DerivationSizeCount.exactCount G s n : ℕ) : ℝ≥0∞)⁻¹ •
            (Measure.count : Measure (Fin (DerivationSizeCount.exactCount G s n)))) {τ} =
        if DerivationLaw.nodeCount τ = n then
          ((DerivationSizeCount.exactCount G s n : ℕ) : ℝ≥0∞)⁻¹ else 0) ∧
    ∀ x : ℝ, 0 < x → ENNReal.ofReal x < G.sizeWall G.unitCharge s →
      ∀ hP : G.IsProperLaw (G.sizeTiltRows G.unitCharge x),
        ∀ τ : G.Derivation s, DerivationLaw.nodeCount τ = n →
          ProbabilityTheory.cond (G.derivationMeasure (G.sizeTiltRows G.unitCharge x) hP s)
              {τ' | DerivationLaw.nodeCount τ' = n} {τ} =
            Measure.map (SizeEnumeration.unrank o s n)
              (((DerivationSizeCount.exactCount G s n : ℕ) : ℝ≥0∞)⁻¹ •
                (Measure.count : Measure (Fin (DerivationSizeCount.exactCount G s n)))) {τ} := by
  exact ⟨fun τ => SizeEnumeration.map_unrank_uniform_singleton o s n τ,
    fun _ hx hxw hP τ hτ =>
      SizeEnumeration.cond_boltzmann_singleton_eq_map_unrank hG hpre o n hx hxw hP τ hτ⟩

/-- **E-II-49(a)** (II.49(a), with II.D24, II.18(a)). For every base law `P`
(proper, strictly positive, subcritical): for every `ε > 0` the set `{τ ∈ Der(s) : P(τ) ≥ ε}` is
finite (`ν(1/ε) < ∞`, II.18(a)); hence the probability order (II.D24) is a bijection from
`{0, …, |Der(s)| − 1}` onto `Der(s)`, and the `k`-th most probable derivation exists for every
`k < |Der(s)|`.

Reading: any grammar `G`; the base is a proper, strictly positive, subcritical law `P` (`hPp`,
`hPpos`, `hPsub`); order data `o` as in `unrank_bijection_rank_recursion` (the probability order
breaks ties by the global index); `P(τ)` is the likelihood `τ.prob P`; the probability order's
position of `τ` is the library `SizeEnumeration.probRank o P τ` (the number of derivations strictly
before it), an honest count because every such set is finite (stated); "a bijection from
`{0, …, |Der(s)| − 1}` onto `Der(s)`" is: the position is injective with range the initial segment
below `|Der(s)|` (all of `ℕ` when `Der(s)` is infinite), so "the `k`-th most probable derivation
exists for every `k < |Der(s)|`" is carried by the range.

Widened: productivity `hG` and preconditioning `hpre` are
not read.
-/
theorem probRank_bijection {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (o : SizeEnumeration.EnumOrder G) :
    (∀ ε : ℝ, 0 < ε → {τ : G.Derivation s | ε ≤ τ.prob P}.Finite) ∧
    (∀ τ : G.Derivation s,
      Finite {τ' : G.Derivation s // SizeEnumeration.ProbBefore o P τ' τ}) ∧
    Function.Injective (SizeEnumeration.probRank o P : G.Derivation s → ℕ) ∧
    (Finite (G.Derivation s) →
      Set.range (SizeEnumeration.probRank o P : G.Derivation s → ℕ) =
        Set.Iio (Nat.card (G.Derivation s))) ∧
    (Infinite (G.Derivation s) →
      Function.Surjective (SizeEnumeration.probRank o P : G.Derivation s → ℕ)) := by
  exact ⟨fun _ hε => SizeEnumeration.finite_setOf_le_prob hPp hPsub s hε,
      SizeEnumeration.finite_probBefore hPp hPpos hPsub o, SizeEnumeration.injective_probRank hPp
      hPpos hPsub o, fun _ => Order.range_natCard_eq_Iio, fun h =>
      SizeEnumeration.surjective_probRank hPp hPpos hPsub o h⟩

/-- **E-II-49(b)** (II.49(b), with II.47). The certificate. If the `k` most
probable derivations among those of length at most `L` all have probability strictly greater than
`P(|τ| > L) = 1 − Σ_{n ≤ L} p_n` (II.47), they are the first `k` of the probability order; and
since `P(|τ| > L) → 0` as `L → ∞`, for every `k ≤ |Der(s)|` some `L` certifies the first `k`: the
search over lengths terminates, and positions `i, …, i + k − 1` are certified at `k' = i + k`; a
certified reading bounds the tail mass from above with outward rounding (it is a difference of
nearly equal numbers).

The clause "positions `i, …, i + k − 1` are certified at `k' = i + k`" is the certificate at `k'`
and is not restated.

Reading: as `probRank_bijection`; "the `k` most probable among the sizes `≤ L`" are the derivations
of length `≤ L` with fewer than `k` of that length range before them (`probRankUpTo o P L`), there
being at least `k` of size `≤ L` (`DerivationSizeCount.sizeCount`); "they are the first `k`" is
set equality with `{τ | probRank τ < k}`; the certificate is stated at every real `T` bounding the
tail mass from above (the exact tail `P(|τ| > L)` read in `ℝ`, or any outward-rounded reading);
`P(|τ| > L) = 1 − Σ_{n ≤ L} p_n` is stated in `[0, ∞]`; "some `L` certifies the first `k`" is: for
every `k ≤ |Der(s)|` (`ENat.card`) some `L` has at least `k` derivations of size `≤ L`, the `k` most
probable of them beating the exact tail.

Widened: productivity `hG` and preconditioning `hpre` are
not read.
-/
theorem setOf_probRank_lt_eq_of_tail_lt {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s
    : V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (o : SizeEnumeration.EnumOrder G) :
    (∀ (L k : ℕ) (T : ℝ),
      (G.derivationMeasure P hPp s {τ | L < DerivationLaw.nodeCount τ}).toReal ≤ T →
      k ≤ DerivationSizeCount.sizeCount G s L →
      (∀ τ : G.Derivation s, DerivationLaw.nodeCount τ ≤ L →
        SizeEnumeration.probRankUpTo o P L τ < k → T < τ.prob P) →
      {τ : G.Derivation s | SizeEnumeration.probRank o P τ < k} =
        {τ | DerivationLaw.nodeCount τ ≤ L ∧ SizeEnumeration.probRankUpTo o P L τ < k}) ∧
    (∀ L : ℕ, G.derivationMeasure P hPp s {τ | L < DerivationLaw.nodeCount τ} =
      1 - ∑ n ∈ Finset.range (L + 1),
        G.derivationMeasure P hPp s {τ | DerivationLaw.nodeCount τ = n}) ∧
    Tendsto (fun L : ℕ => G.derivationMeasure P hPp s {τ | L < DerivationLaw.nodeCount τ})
      atTop (𝓝 0) ∧
    ∀ k : ℕ, (k : ℕ∞) ≤ ENat.card (G.Derivation s) →
      ∃ L : ℕ, k ≤ DerivationSizeCount.sizeCount G s L ∧
        ∀ τ : G.Derivation s, DerivationLaw.nodeCount τ ≤ L →
          SizeEnumeration.probRankUpTo o P L τ < k →
            (G.derivationMeasure P hPp s {τ' | L < DerivationLaw.nodeCount τ'}).toReal <
              τ.prob P := by
  exact ⟨fun _ _ _ hT hk hbeat => SizeEnumeration.setOf_probRank_lt_eq hPp hPpos hPsub o hT hk
      hbeat, SizeEnumeration.derivationMeasure_lt_nodeCount_eq hPp hPsub s,
      SizeEnumeration.tendsto_derivationMeasure_lt_nodeCount hPp hPsub s, fun _ hk =>
      SizeEnumeration.exists_certifying_size hPp hPpos hPsub o s hk⟩


/-! ### II.7′, the witness W-II.7 of II.7; II.39(e) and II.39′, its witness W-II.39 -/

/-- **E-II-7′, witness W-II.7** (II.7′, II.7's witness W-II.7; a witness grammar).
No source past order three is gap-shaped: on II.8(c)'s rule `R → ⟨G⟩ | ⟨N⟩` at charges `(1, 1)`
(row `(1/2, 1/2)`, both solved charges `5/2`), `b_6 = 27/50`, `b_7 = −86373/6250`,
`b_8 = −7347753/125000` (exact), and the source is nonzero at every order from four through
twelve; at this rule every share gap vanishes, so no source of those orders is gap-shaped (in
particular not `b_6`).

Reading: the skeleton, charge and shares are those of `witness_cumulantSource_sign_indefinite`(c)
(`fiveRule`, `fiveRuleFourthCharge`, `equalShares`), the rule `R = 2`; the clause states the
existence of the priced grammar (so it is not vacuous) and the values at every such priced grammar;
`b_k = P.partitionSource P.charge k` (the accumulated charge, as II.7's share-gap forms);
"nonzero through order twelve" is `b_k(R) ≠ 0` at `4 ≤ k ≤ 12`; "gap-shaped" at `P` is written
out as in `witness_fiveRule_fifthSource_not_shareGap`, and its failure is stated at the same orders
(at `k = 4, 5` this repeats `witness_cumulantSource_sign_indefinite`(c) and
`witness_fiveRule_fifthSource_not_shareGap`). -/
theorem witness_fiveRule_highSource_not_shareGap :
    (∃ P : fiveRule.PricedGrammar,
      P.charge = fiveRuleFourthCharge ∧ P.shares = fiveRule.equalShares) ∧
    ∀ P : fiveRule.PricedGrammar, P.charge = fiveRuleFourthCharge →
      P.shares = fiveRule.equalShares →
      P.partitionSource P.charge 6 2 = 27 / 50 ∧
      P.partitionSource P.charge 7 2 = -(86373 / 6250) ∧
      P.partitionSource P.charge 8 2 = -(7347753 / 125000) ∧
      ∀ k : ℕ, 4 ≤ k → k ≤ 12 →
        P.partitionSource P.charge k 2 ≠ 0 ∧
        ¬ ∃ g : fiveRule.ProdFun, ∀ R, P.partitionSource P.charge k R =
          P.solvedCharge R
              * fiveRule.shareGap P.charge P.shares P.solvedCharge R (g R) := by
  exact ⟨CumulantSourceWitness.exists_fourth, CumulantSourceWitness.highSource_values⟩

/-- **E-II-7′, witness W-II.7, the family at every order** (II.7′, II.7's witness W-II.7).
At a rule `R → ⟨G⟩ | ⟨N⟩` with equal solved charges whose children's cumulants first differ at
order `j`, `b_{2j} = ½·C(2j, j)·Var_R(br_j)` and `b_{2j+1} = C(2j+1, j)·Cov_R(br_j, br_{j+1})`
(only the partitions `{j, j}` and `{j, j+1}` survive); `b_{2j} ≠ 0` when `br_j` is not constant.
That a nonzero source exists at every order from four on is `cumulantSource_every_order`.

Reading: "the children's cumulants first differ at order `j`" (`j ≥ 2`; at order one they agree,
the solved charges being equal) is read on the offspring aggregates: `br_i` is constant on the
productions of `R` for `2 ≤ i < j` (at `R → ⟨G⟩ | ⟨N⟩`, `br_i(p)` is the `i`-th cumulant of the
child of `p`). The first conjunct is the universal form, as in
`partitionSource_five_eq_pricedCov_of_const`: at every proper row assignment `Q`, every block
quantity `y` constant on the productions of `R` and every family `U` with `U i` constant on `R` for
`2 ≤ i < j` (`b_k = G.partitionSourceOf Q y U k R`, `br_i = U i`); it covers every signed statistic
at every priced grammar and at the cut law of every cut pricing (`partitionSource_eq`). The second
conjunct is the accumulated-charge reading at a priced grammar ("equal solved charges" is
`P.prodSolvedCharge R` constant on `R`), with "`b_{2j} ≠ 0`" read as: when `br_j` takes two values
on `R`, `b_{2j}(R) ≠ 0`.

Widened: the rule may have any number of productions with any references (the clause's rule has two
productions with one reference each); the vanishing `b_k(R) = 0` at every `2 ≤ k < 2j` (every
partition into at least two blocks then has a block of size below `j`) is stated as well; the first
conjunct assumes nothing of the skeleton.

Kept, though the proof does not read it: `2 ≤ k`. The sources start at order two: a partition into
two blocks or more needs two elements. -/
theorem partitionSource_two_mul_eq_choose_pricedCov {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    :
    (∀ (Q y : G.ProdFun) (U : ℕ → G.ProdFun) (R : V) (j : ℕ), 2 ≤ j → G.IsProperLaw Q →
      (∀ p q : G.Production R, y R p = y R q) →
      (∀ i : ℕ, 2 ≤ i → i < j → ∀ p q : G.Production R, U i R p = U i R q) →
      (∀ k : ℕ, 2 ≤ k → k < 2 * j → G.partitionSourceOf Q y U k R = 0) ∧
      G.partitionSourceOf Q y U (2 * j) R =
        (Nat.choose (2 * j) j : ℝ) / 2 * G.pricedCov Q R (U j R) (U j R) ∧
      G.partitionSourceOf Q y U (2 * j + 1) R =
        (Nat.choose (2 * j + 1) j : ℝ) * G.pricedCov Q R (U j R) (U (j + 1) R)) ∧
    ∀ (P : G.PricedGrammar) (R : V) (j : ℕ), 2 ≤ j →
      (∀ p q : G.Production R, P.prodSolvedCharge R p = P.prodSolvedCharge R q) →
      (∀ i : ℕ, 2 ≤ i → i < j → ∀ p q : G.Production R,
        P.offspringAggregate P.charge i R p = P.offspringAggregate P.charge i R q) →
      P.partitionSource P.charge (2 * j) R = (Nat.choose (2 * j) j : ℝ) / 2 *
          G.pricedCov P.output R (P.offspringAggregate P.charge j R)
            (P.offspringAggregate P.charge j R) ∧
      P.partitionSource P.charge (2 * j + 1) R = (Nat.choose (2 * j + 1) j : ℝ) *
          G.pricedCov P.output R (P.offspringAggregate P.charge j R)
            (P.offspringAggregate P.charge (j + 1) R) ∧
      ((∃ p q : G.Production R, P.offspringAggregate P.charge j R p ≠ P.offspringAggregate P.charge
          j R q) →
        P.partitionSource P.charge (2 * j) R ≠ 0) := by
  exact ⟨fun Q y U R j hj hQ hy hU =>
      partitionSourceOf_of_const_below_of_isProperLaw hQ y U
      R
      hj hy hU, fun P R j hj hw hb => partitionSource_charge_of_const_below G P R hj hw hb⟩

/-- **E-II-7′, witness W-II.7, every order from four on** (II.7′, II.7's witness W-II.7; a witness
grammar). A nonzero source exists at every order from four on, at a rule whose
solved charges through the productions are equal; so no `b_k` with `k ≥ 4` is gap-shaped: the
gap regime stops at order three.

Reading: for every `k ≥ 4` some priced grammar on a productive skeleton with rule set `Fin n` has a
rule `R` with `P.prodSolvedCharge R` constant on `R` and `b_k(R) ≠ 0`
(`b_k = P.partitionSource P.charge k`), and at that priced grammar no production function `g` gives
`b_k = Γ̄ · Gap^m(g)` at every rule (the clause's "gap-shaped" quantifies over every priced grammar;
its failure is one priced grammar with no such `g`, as `witness_fiveRule_fifthSource_not_shareGap`
reads it). -/
theorem cumulantSource_every_order :
    ∀ k : ℕ, 4 ≤ k → ∃ (n : ℕ) (G : Skeleton (Fin n)) (P : G.PricedGrammar) (R : Fin n),
      G.Productive ∧
      (∀ p q : G.Production R, P.prodSolvedCharge R p = P.prodSolvedCharge R q) ∧
      P.partitionSource P.charge k R ≠ 0 ∧
      ¬ ∃ g : G.ProdFun, ∀ R' : Fin n, P.partitionSource P.charge k R' =
        P.solvedCharge R' * G.shareGap P.charge P.shares P.solvedCharge R' (g R') := by
  intro k hk
  exact FirstDifferenceWitness.cumulantSource_every_order k hk

/-- **E-II-39(e)** (II.39(e) with II.D21, II.33, II.38(b), (e); outside `[0, 1]`). At every two
strictly positive pricing outputs `P`, `Q` on one admissible skeleton and
every start `s`, let `I := {α : Z^{(α)}(s) < ∞}`: an interval containing `[0, 1]`. At every order
in the interior of `I` — orders above one and below zero included — (a) and (c) hold and the
mixture is subcritical: `0 < Z^{(α)} < ∞` at every rule; the rows `Q_α` are proper and strictly
positive, the named law of `ω_α`, and they generate `μ_α` from `s`; `Q_α` is
subcritical; at every positive charge exactly one share vector prices to `Q_α` (I.21), and at
every positive charge of the cut skeleton exactly one share vector of the cut does (I.22). At a
finite endpoint of `I` where the sum is finite the mixture is critical — its rows are proper and
strictly positive and their mean matrix has radius one — and the chart refuses it: no share vector
at any positive charge prices to it. The mask case is
`geometricMixtureRows_safe_of_mem_interior_mask`.

Reading: `P`, `Q` range over `IsDrawnRows`; `Z^{(α)} = twoLawPoweredSum P Q α`, `ω_α =
geometricMixtureWeights`, `μ_α = geometricMixtureLaw`, `Q_α = geometricMixtureRows`; "an interval"
is `Set.OrdConnected`; "interior" and "endpoint" are `interior I` and `frontier I` in `ℝ` (so
endpoints are finite); "radius one" is `realRadius` of the mean matrix `meanMatrix Q_α`; "the chart
refuses it" is `chart γ m ≠ Q_α` at every positive charge `γ` and every share vector `m`. "(a)
holds" is read without (a)'s bound `Z^{(α)} ≤ 1`, which can fail outside `[0, 1]` (for `α ≥ 1`,
`Z^{(α)} ≥ 1` by `one_le_twoLawPoweredSum_of_isDrawnRows`): stated as `0 < Z^{(α)} < ∞`. Readings of
(c) as `existsUnique_shareVector_chart_eq_geometricMixtureRows`. What is set in the grammar is the
share vector; the rows only name the law it prices to.

Hypothesis: the start is preconditioned (`G.IsPreconditioned s`, every rule reachable from `s`;
standard preconditioning, as `isSubcriticalLaw_escortRows_of_discoveryExponent_lt`): off the reach
of `s` the two-law sum may be infinite at an order where `Z^{(α)}(s)` is finite, and the rows and
their radius are read on the whole skeleton. -/
theorem geometricMixtureRows_safe_of_mem_interior {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (hprod : G.Productive) (P Q : G.ProdFun) (hP : IsDrawnRows G P)
    (hQ : IsDrawnRows G Q) (s : V) (hpre : G.IsPreconditioned s) :
    Set.Icc (0 : ℝ) 1 ⊆ {α : ℝ | G.twoLawPoweredSum P Q α s ≠ ⊤} ∧
    Set.OrdConnected {α : ℝ | G.twoLawPoweredSum P Q α s ≠ ⊤} ∧
    (∀ α ∈ interior {α : ℝ | G.twoLawPoweredSum P Q α s ≠ ⊤},
      (∀ R, 0 < G.twoLawPoweredSum P Q α R ∧ G.twoLawPoweredSum P Q α R ≠ ⊤) ∧
      G.IsProperLaw (geometricMixtureRows G P Q α) ∧
      G.IsPositiveLaw (geometricMixtureRows G P Q α) ∧
      G.namedRows (geometricMixtureWeights G P Q α) = geometricMixtureRows G P Q α ∧
      HasSum (geometricMixtureLaw G P Q α s) 1 ∧
      (∀ τ : G.Derivation s,
        τ.prob (geometricMixtureRows G P Q α) = geometricMixtureLaw G P Q α s τ) ∧
      G.IsSubcriticalLaw (geometricMixtureRows G P Q α) ∧
      (∀ γ : G.ProdFun, G.IsPositiveCharge γ →
        G.IsShareVector (G.lawShares γ (geometricMixtureRows G P Q α)) ∧
        G.chart γ (G.lawShares γ (geometricMixtureRows G P Q α)) =
          geometricMixtureRows G P Q α ∧
        ∀ m : G.ProdFun, G.IsShareVector m → G.chart γ m = geometricMixtureRows G P Q α →
          m = G.lawShares γ (geometricMixtureRows G P Q α)) ∧
      ∀ γcut : (Condensation.cutGraph G).ProdFun,
        (Condensation.cutGraph G).IsPositiveCharge γcut →
        ∃! m : (Condensation.cutGraph G).ProdFun, (Condensation.cutGraph G).IsShareVector m ∧
          (Condensation.cutGraph G).chart γcut m = geometricMixtureRows G P Q α) ∧
    ∀ α ∈ frontier {α : ℝ | G.twoLawPoweredSum P Q α s ≠ ⊤},
      G.twoLawPoweredSum P Q α s ≠ ⊤ →
      G.IsProperLaw (geometricMixtureRows G P Q α) ∧
      G.IsPositiveLaw (geometricMixtureRows G P Q α) ∧
      realRadius (G.meanMatrix (geometricMixtureRows G P Q α)) = 1 ∧
      ∀ γ : G.ProdFun, G.IsPositiveCharge γ → ∀ m : G.ProdFun, G.IsShareVector m →
        G.chart γ m ≠ geometricMixtureRows G P Q α := by
  exact ⟨Icc_subset_twoLawPoweredSum_ne_top_of_isDrawnRows hP hQ s,
      ordConnected_twoLawPoweredSum_ne_top_of_isDrawnRows hP hQ s, fun α hα =>
      geometricMixtureRows_of_mem_interior hprod hP hQ s hpre hα, fun α hαf hαs =>
      geometricMixtureRows_of_mem_frontier hprod hP hQ s hpre hαf hαs⟩

/-- **E-II-39(e), the mask case** (II.39(e) with II.D14's mask case, II.D21, I.23, I.27(a)). With
`P` the pricing output of an admissible mask read from `s` and `Q` a
strictly positive pricing output, both on one skeleton, let
`I := {α : Z^{(α)}(s) < ∞}`: an interval containing `[0, 1]`. At every interior order of `I`
above one, (a) and (c) hold and the mixture is subcritical: `0 < Z^{(α)} < ∞` at every rule
reachable from `s` through productions `P` uses; the rows `Q_α` are proper there and strictly
positive on the productions `P` uses; they are the named law of `ω_α` and
generate `μ_α` from `s`; on the preconditioned support of `P` they are subcritical and, at every
positive charge, the pricing at exactly one share vector. At a finite endpoint of `I` above one
where the sum is finite the rows `Q_α` are proper on the support reach and strictly positive on
the productions `P` uses, the mixture is critical on the preconditioned support (radius one), and
the chart refuses it there.

Reading: `P` is `IsMaskPricingRows G s P`, `Q` is `IsDrawnRows`; the support and its reach are
read as in `prob_geometricMixtureRows_eq_geometricMixtureLaw_mask`, the preconditioned support is
the restriction along the support of `P` at `s`, `G.restrictToKept (G.supportMask P) s _`, with
row assignments of `G` read on it through `keptProdFun`, as in `geometricMixture_mask_door`;
other readings as
`geometricMixtureRows_safe_of_mem_interior`. "(a) holds" is read without the bound `Z^{(α)} ≤ 1`,
which can fail above one (there `Z^{(α)} ≥ 1`, `twoLawRadius_floor`). The endpoint clause is read at
endpoints above one only: the mixture of a mask pricing is defined at orders `α > 0` (II.D21), and
the lower endpoint of `I` is at most zero. Subcriticality and the chart are read on the
preconditioned support, where the rows live (off it the two-law sum may be infinite).

Kept, though the proof does not read it: `1 < α`, in the clause on an endpoint. The interval
contains `[0, 1]` and the mixture of a mask pricing is defined at orders `α > 0` only, so the
condition says which endpoint is meant: the upper one. -/
theorem geometricMixtureRows_safe_of_mem_interior_mask {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (s : V) (P Q : G.ProdFun)
    (hP : IsMaskPricingRows G s P) (hQ : IsDrawnRows G Q) :
    Set.Icc (0 : ℝ) 1 ⊆ {α : ℝ | G.twoLawPoweredSum P Q α s ≠ ⊤} ∧
    Set.OrdConnected {α : ℝ | G.twoLawPoweredSum P Q α s ≠ ⊤} ∧
    (∀ α ∈ interior {α : ℝ | G.twoLawPoweredSum P Q α s ≠ ⊤}, 1 < α →
      (∀ R ∈ G.keptReachSet (G.supportMask P) s
        (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
          (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s),
        0 < G.twoLawPoweredSum P Q α R ∧ G.twoLawPoweredSum P Q α R ≠ ⊤) ∧
      (∀ R ∈ G.keptReachSet (G.supportMask P) s
        (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
          (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s),
        ∑ p : G.Production R, geometricMixtureRows G P Q α R p = 1 ∧
        ∀ p : G.Production R, 0 < P R p → 0 < geometricMixtureRows G P Q α R p) ∧
      G.namedRows (geometricMixtureWeights G P Q α) = geometricMixtureRows G P Q α ∧
      HasSum (geometricMixtureLaw G P Q α s) 1 ∧
      (∀ τ : G.Derivation s,
        τ.prob (geometricMixtureRows G P Q α) = geometricMixtureLaw G P Q α s τ) ∧
      (G.restrictToKept (G.supportMask P) s
        (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
          (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
          s)).IsSubcriticalLaw
        (G.keptProdFun (G.supportMask P) s
          (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
          (geometricMixtureRows G P Q α)) ∧
      ∀ γ : (G.restrictToKept (G.supportMask P) s
        (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
          (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
          s)).ProdFun,
        (G.restrictToKept (G.supportMask P) s
          (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
            s)).IsPositiveCharge γ →
        (G.restrictToKept (G.supportMask P) s
          (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
            s)).IsShareVector
          ((G.restrictToKept (G.supportMask P) s
            (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
              (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
              s)).lawShares γ
            (G.keptProdFun (G.supportMask P) s
              (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
                (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
              (geometricMixtureRows G P Q α))) ∧
        (G.restrictToKept (G.supportMask P) s
          (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)).chart γ
          ((G.restrictToKept (G.supportMask P) s
            (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
              (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
              s)).lawShares γ
            (G.keptProdFun (G.supportMask P) s
              (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
                (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
              (geometricMixtureRows G P Q α))) =
          G.keptProdFun (G.supportMask P) s
            (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
              (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
            (geometricMixtureRows G P Q α) ∧
        ∀ m : (G.restrictToKept (G.supportMask P) s
          (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
            s)).ProdFun,
          (G.restrictToKept (G.supportMask P) s
            (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
              (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
              s)).IsShareVector m →
          (G.restrictToKept (G.supportMask P) s
            (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
              (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
              s)).chart γ m =
            G.keptProdFun (G.supportMask P) s
              (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
                (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
              (geometricMixtureRows G P Q α) →
          m = (G.restrictToKept (G.supportMask P) s
            (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
              (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
              s)).lawShares γ
            (G.keptProdFun (G.supportMask P) s
              (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
                (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
              (geometricMixtureRows G P Q α))) ∧
    ∀ α ∈ frontier {α : ℝ | G.twoLawPoweredSum P Q α s ≠ ⊤}, 1 < α →
      G.twoLawPoweredSum P Q α s ≠ ⊤ →
      (∀ R ∈ G.keptReachSet (G.supportMask P) s
        (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
          (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s),
        ∑ p : G.Production R, geometricMixtureRows G P Q α R p = 1 ∧
        ∀ p : G.Production R, 0 < P R p → 0 < geometricMixtureRows G P Q α R p) ∧
      realRadius ((G.restrictToKept (G.supportMask P) s
        (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
          (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
          s)).meanMatrix
        (G.keptProdFun (G.supportMask P) s
          (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
          (geometricMixtureRows G P Q α))) = 1 ∧
      ∀ γ : (G.restrictToKept (G.supportMask P) s
        (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
          (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
          s)).ProdFun,
        (G.restrictToKept (G.supportMask P) s
          (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
            s)).IsPositiveCharge γ →
        ∀ m : (G.restrictToKept (G.supportMask P) s
          (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
            s)).ProdFun,
          (G.restrictToKept (G.supportMask P) s
            (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
              (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
              s)).IsShareVector m →
          (G.restrictToKept (G.supportMask P) s
            (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
              (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)
              s)).chart γ m ≠
            G.keptProdFun (G.supportMask P) s
              (NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw
                (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
              (geometricMixtureRows G P Q α) := by
  exact ⟨Icc_subset_twoLawPoweredSum_ne_top_of_maskPricingRows hP hQ,
      ordConnected_twoLawPoweredSum_ne_top_of_maskPricingRows hP hQ, fun α hα h1 =>
      geometricMixtureRows_support_of_mem_interior_of_maskPricingRows hP hQ hα h1,
      fun α hαf _
      hαs => geometricMixtureRows_support_of_mem_frontier_of_maskPricingRows hP hQ hαf hαs⟩

/-- **The shares of `P` in W-II.39**: `(44/25, 6/25)` on `A → ⟨A⟩⟨A⟩ | ε` (the skeleton
`treeGrammar`; `true` the stay, `false` the exit). -/
noncomputable def treeSkeletonSharesP : treeGrammar.ProdFun :=
  fun (_ : Unit) (p : Bool) => if p then 44 / 25 else 6 / 25

/-- **The shares of `Q` in W-II.39**: `(26/25, 24/25)` on `A → ⟨A⟩⟨A⟩ | ε` (the skeleton
`treeGrammar`; `true` the stay, `false` the exit). -/
noncomputable def treeSkeletonSharesQ : treeGrammar.ProdFun :=
  fun (_ : Unit) (p : Bool) => if p then 26 / 25 else 24 / 25

/-- **E-II-39′, witness W-II.39** (II.39′, the witness W-II.39 to II.39(e); a witness grammar: a
finite critical endpoint). On `A → ⟨A⟩⟨A⟩ | ε` at the unit charge, `P` at
shares `(44/25, 6/25)` (stay output `2/5`) and `Q` at `(26/25, 24/25)` (stay output `1/5`):
`Z = w_2 Z² + w_0` with `w_2 = (2/5)^α (1/5)^{1−α}`, `w_0 = (3/5)^α (4/5)^{1−α}`;
`α_c = ln(25/16)/ln(3/2) = 1.1006…`, below II.33's radius bound `ln(5/2)/ln 2`; at `α_c` the
two-law sum is finite (`1.1657…`) and infinite at every larger order, the mixture's stay output is
exactly `1/2` and its mean is one: critical, and the chart refuses it.

Reading: the skeleton is `treeGrammar` (one rule `A`, the stay `true` with two references to
`A`, the exit `false`); `P`, `Q` are the outputs of the priced grammars at `unitCharge` and
`treeSkeletonSharesP`, `treeSkeletonSharesQ`; the clause states their existence and the values
at every such pair; `Z = twoLawPoweredSum`, read in `ℝ≥0∞` (the equation holds at every real
order, `∞` included); `α_c` is `twoLawDivergenceOrder` (`EReal`); "`1.1006…`", "`1.1657…`" are
read as the truncations `1.1006 < α_c < 1.1007` and `1.1657 < Z^{(α_c)} < 1.1658`, with the
exact value `Z^{(α_c)} = 1/(2 w_2(α_c))` stated too; "mean one" is the one entry of the mean
matrix `meanMatrix Q_{α_c}` and its `realRadius`; "the chart refuses it" as
`geometricMixtureRows_safe_of_mem_interior`. -/
theorem witness_treeSkeleton_criticalEndpoint :
    (∃ P : treeGrammar.PricedGrammar,
      P.charge = treeGrammar.unitCharge ∧ P.shares = treeSkeletonSharesP) ∧
    (∃ Q : treeGrammar.PricedGrammar,
      Q.charge = treeGrammar.unitCharge ∧ Q.shares = treeSkeletonSharesQ) ∧
    ∀ P Q : treeGrammar.PricedGrammar,
      P.charge = treeGrammar.unitCharge → P.shares = treeSkeletonSharesP →
      Q.charge = treeGrammar.unitCharge → Q.shares = treeSkeletonSharesQ →
      P.output () true = 2 / 5 ∧ Q.output () true = 1 / 5 ∧
      (∀ α : ℝ, treeGrammar.twoLawPoweredSum P.output Q.output α () =
        ENNReal.ofReal ((2 / 5 : ℝ) ^ α * (1 / 5 : ℝ) ^ (1 - α)) *
            treeGrammar.twoLawPoweredSum P.output Q.output α () ^ 2 +
          ENNReal.ofReal ((3 / 5 : ℝ) ^ α * (4 / 5 : ℝ) ^ (1 - α))) ∧
      treeGrammar.twoLawDivergenceOrder P.output Q.output () =
        ((Real.log (25 / 16) / Real.log (3 / 2) : ℝ) : EReal) ∧
      11006 / 10000 < Real.log (25 / 16) / Real.log (3 / 2) ∧
      Real.log (25 / 16) / Real.log (3 / 2) < 11007 / 10000 ∧
      Real.log (25 / 16) / Real.log (3 / 2) < Real.log (5 / 2) / Real.log 2 ∧
      treeGrammar.twoLawPoweredSum P.output Q.output
          (Real.log (25 / 16) / Real.log (3 / 2)) () =
        ENNReal.ofReal (1 / (2 * ((2 / 5 : ℝ) ^ (Real.log (25 / 16) / Real.log (3 / 2)) *
          (1 / 5 : ℝ) ^ (1 - Real.log (25 / 16) / Real.log (3 / 2))))) ∧
      11657 / 10000 < (treeGrammar.twoLawPoweredSum P.output Q.output
          (Real.log (25 / 16) / Real.log (3 / 2)) ()).toReal ∧
      (treeGrammar.twoLawPoweredSum P.output Q.output
          (Real.log (25 / 16) / Real.log (3 / 2)) ()).toReal < 11658 / 10000 ∧
      (∀ α : ℝ, Real.log (25 / 16) / Real.log (3 / 2) < α →
        treeGrammar.twoLawPoweredSum P.output Q.output α () = ⊤) ∧
      geometricMixtureRows treeGrammar P.output Q.output
          (Real.log (25 / 16) / Real.log (3 / 2)) () true = 1 / 2 ∧
      treeGrammar.meanMatrix (geometricMixtureRows treeGrammar P.output Q.output
          (Real.log (25 / 16) / Real.log (3 / 2))) () () = 1 ∧
      realRadius (treeGrammar.meanMatrix (geometricMixtureRows treeGrammar P.output
          Q.output (Real.log (25 / 16) / Real.log (3 / 2)))) = 1 ∧
      ∀ γ : treeGrammar.ProdFun, treeGrammar.IsPositiveCharge γ →
        ∀ m : treeGrammar.ProdFun, treeGrammar.IsShareVector m →
          treeGrammar.chart γ m ≠ geometricMixtureRows treeGrammar P.output Q.output
            (Real.log (25 / 16) / Real.log (3 / 2)) := by
  exact ⟨CriticalEndpointWitness.exists_pricedGrammarP,
      CriticalEndpointWitness.exists_pricedGrammarQ,
      CriticalEndpointWitness.criticalEndpoint_of_pricings⟩

/-! ## K. Production coverage (II.50)

A finite set of productions `A` is a `Finset (Σ T : V, G.Production T)`; a derivation `τ` uses no
production of `A` when no `q ∈ A` lies in `τ.uses` (the multiset of its applications). The kept
system of `A`'s complement is `Skeleton.keptProb` at the kept family `avoidingKeptSet G A` (at each
rule, the productions outside `A`): the probability rows with `A`'s terms left out, unrenormalised.
-/

/-- **The kept family off a finite set of productions** (an abbreviation of library objects, local
to this file): at a rule `R`, the productions `p` of `R` with `⟨R, p⟩ ∉ A` — the complement of `A`,
in the per-rule form `Skeleton.keptMass` and `Skeleton.keptProb` read. -/
noncomputable abbrev avoidingKeptSet {V : Type*} [Fintype V] (G : Skeleton V)
    (A : Finset (Σ T : V, G.Production T)) (R : V) : Finset (G.Production R) :=
  Skeleton.avoidKept G A R

/-- **E-II-50(a), the avoidance mass** (II.50(a), first clause). At every priced
grammar (and every cut law), every rule `s` and every finite set `A` of productions: the mass of
the derivations from `s` that use no production of `A` is the kept probability of `A`'s
complement at `s` — the tree total of the rows with `A`'s terms left out, unrenormalised.

Reading: the law is `G.derivationMeasure Q hQp s` at drawn rows `Q` (a pricing output, or the
drawn rows on `G` of a cut pricing: II.50 is a statement about the law itself, standing clause
(i)); "uses no production of `A`" is `∀ q ∈ A, q ∉ τ.uses`; the kept system is
`G.keptProb Q (avoidingKeptSet G A)` (the masked weights `Q` off `A`, I.D21's named law restricted
to the survivors, unrenormalised); both sides in `ℝ≥0∞`. -/
theorem derivationMeasure_forall_notMem_uses_eq_keptProb {V : Type*} [Fintype V] [DecidableEq V] (G
    : Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (hQp : G.IsProperLaw Q)
    (A : Finset (Σ T : V, G.Production T)) (s : V) :
    G.derivationMeasure Q hQp s {τ | ∀ q ∈ A, q ∉ τ.uses} =
      G.keptProb Q (avoidingKeptSet G A) s := by
  exact derivationMeasure_forall_notMem_uses hQp
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) A s

open scoped Classical in
/-- **E-II-50(a), the avoidance mass is the least solution** (II.50(a), "the least solution of the
finishing system read off `P` with the terms of `A`'s productions left out").
For every finite set `A` of productions, the kept probabilities of `A`'s complement are the least
solution in `[0, ∞]` of the finishing system of the rows with `A`'s terms left out:
`Y(R) = Σ_{p ∉ A} Q(p|R) Π_S Y(S)^{c_p(S)}` — one
fixed-point solve, its least solution read at every rule (`s` among them).

Reading: the finishing system is `TreeSystem.treeStep` at the masked weights
`if p ∈ avoidingKeptSet G A T then ofReal (Q T p) else 0`; "least solution" is `IsLeast` among all
fixed points in `V → ℝ≥0∞` (it is finite, `≤ 1` at proper rows, so it is also the least
nonnegative real solution).

Widened: stated at every row assignment `Q` (no properness, positivity or
drawn-rows hypothesis)
and on every skeleton: the identity reads only the masked weights. -/
theorem isLeast_keptProb {V : Type*} [Fintype V] (G : Skeleton V) (Q : G.ProdFun)
    (A : Finset (Σ T : V, G.Production T)) :
    IsLeast {Y : V → ℝ≥0∞ | TreeSystem.treeStep
        (fun (T : V) (p : G.Production T) =>
          if p ∈ avoidingKeptSet G A T then ENNReal.ofReal (Q T p) else 0) Y = Y}
      (G.keptProb Q (avoidingKeptSet G A)) := by
  exact Skeleton.isLeast_keptProb Q (avoidingKeptSet G A)

/-- **E-II-50(a), the avoidance mass is below one where `A` is reachable** (II.50(a), "below one at
every rule from which some production of `A` is reachable"). At every priced
grammar (and every cut law) and every finite set `A` of productions, the kept probability of
`A`'s complement is `< 1` at every rule `R` from which the rule of some production of `A` is
reachable.

Reading: reachability is `G.Reach R q.1` (the reflexive closure of `R` under references, so a
production of `R` itself counts); the drawn rows `Q` as in
`derivationMeasure_forall_notMem_uses_eq_keptProb`. Productivity is not carried: at drawn rows on a
skeleton every rule has mass one, so every rule derives. -/
theorem keptProb_avoidingKeptSet_lt_one_of_reach {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q)
    (A : Finset (Σ T : V, G.Production T)) :
    ∀ R : V, (∃ q ∈ A, G.Reach R q.1) → G.keptProb Q (avoidingKeptSet G A) R < 1 := by
  exact fun _ h => keptProb_avoidKept_lt_one (Skeleton.isProperLaw_of_isDrawnRows hQ)
    (Skeleton.isPositiveLaw_of_isDrawnRows hQ)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) h

/-- **E-II-50(a), the chance a draw uses a production** (II.50(a), "the chance that a draw from `s`
uses a given production `p` is one minus the solve at `A = {p}`"). At every priced
grammar (and every cut law), every rule `s` and every production `p` (the binder `q`): the mass of
the derivations from `s` that apply `p` is `1 − q({p})`, where `q({p})` is the avoidance mass of
`{p}`, the kept probability at `s` of its complement.

Reading: "uses `p`" is `q ∈ τ.uses`; the subtraction is in `ℝ≥0∞` (the kept probability is `≤ 1`);
the drawn rows `Q` as in `derivationMeasure_forall_notMem_uses_eq_keptProb`. -/
theorem derivationMeasure_mem_uses_eq_one_sub_keptProb {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (hQp : G.IsProperLaw Q)
    (s : V) (q : Σ T : V, G.Production T) :
    G.derivationMeasure Q hQp s {τ | q ∈ τ.uses} =
      1 - G.keptProb Q (avoidingKeptSet G {q}) s := by
  exact derivationMeasure_mem_uses hQp (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ)
    s q

/-- **E-II-50(a), every production is used with positive chance** (II.50(a), "strictly positive for
every production (every production of an admissible grammar is active)"). At
every priced grammar (and every cut law) and every start `s` from which every rule is reachable:
for every production `p` (the bound `q`), a draw from `s` applies `p` with positive probability, and
the solve at `A = {p}` is below one (so `1 − q({p}) > 0`).

Reading: "every production is active" is preconditioning at the start, `hpre :
G.IsPreconditioned s`; the drawn rows `Q` as in `derivationMeasure_forall_notMem_uses_eq_keptProb`.
Productivity is not carried (as in `keptProb_avoidingKeptSet_lt_one_of_reach`). -/
theorem derivationMeasure_mem_uses_pos_of_isPreconditioned {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (hQp : G.IsProperLaw Q)
    (s : V) (hpre : G.IsPreconditioned s) :
    ∀ q : Σ T : V, G.Production T,
      0 < G.derivationMeasure Q hQp s {τ | q ∈ τ.uses} ∧
        G.keptProb Q (avoidingKeptSet G {q}) s < 1 := by
  exact fun q => ⟨derivationMeasure_mem_uses_pos hQp
      (Skeleton.isPositiveLaw_of_isDrawnRows hQ)
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) (hpre q.1),
    keptProb_avoidKept_singleton_lt_one hQp
      (Skeleton.isPositiveLaw_of_isDrawnRows hQ)
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) (hpre q.1)⟩

/-- **E-II-50(b), the expected covering time** (II.50(b)). At every priced grammar
(and every cut law), every rule `s` and every finite set `A` of productions each reachable from
`s` (active): under independent draws from the law at `s`, the expected number of draws until
every production of `A` has been used is finite and equals the inclusion–exclusion over the
nonempty subsets of `A`, `Σ_{∅ ≠ B ⊆ A} (−1)^{|B|+1} / (1 − q(B))`, `q(B)` the avoidance mass of
`B` from (a).

Reading: the draws are `Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s)` (the
convention of `RejectionSampling.costUntilAccept` and of `lintegral_collisionCount_of_isDrawnRows`);
the waiting time is `RejectionSampling.coverTime A E ω` with the event of `q` the set `{τ | q ∈
τ.uses}` (the encoding of `derivationMeasure_mem_uses_eq_one_sub_keptProb`), counted in draws (the
last missing production first used by draw `k` gives `k + 1`; `0` at `A = ∅`); its expectation is
the lower integral of its cast to `ℝ≥0∞`. "Finite" is the conjunct `≠ ⊤`; the signed sum is read in
`ℝ`, so the identity is stated for the `toReal` of the expectation (faithful given the finiteness
conjunct). `q(B)` is expressed through the kept probability of `B`'s complement, `G.keptProb Q
(avoidingKeptSet G B) s`, which is the avoidance mass of `B` by
`derivationMeasure_forall_notMem_uses_eq_keptProb`; `1 − q(B) > 0` for nonempty `B` by
`keptProb_avoidingKeptSet_lt_one_of_reach`.

Hypothesis as the clause states it: each production of `A` is reachable from `s`
(`hA`), not preconditioning of the whole skeleton; productivity is not carried (implied, as in
`keptProb_avoidingKeptSet_lt_one_of_reach`). -/
theorem lintegral_coverTime_uses_eq_sum_powerset {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (hQp : G.IsProperLaw Q)
    (s : V) (A : Finset (Σ T : V, G.Production T)) (hA : ∀ q ∈ A, G.Reach s q.1) :
    ∫⁻ ω, (RejectionSampling.coverTime A (fun q => {τ : G.Derivation s | q ∈ τ.uses}) ω : ℝ≥0∞)
        ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s) ≠ ⊤ ∧
    (∫⁻ ω, (RejectionSampling.coverTime A (fun q => {τ : G.Derivation s | q ∈ τ.uses}) ω : ℝ≥0∞)
        ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s)).toReal =
      ∑ B ∈ A.powerset with B.Nonempty,
        (-1 : ℝ) ^ (B.card + 1) / (1 - (G.keptProb Q (avoidingKeptSet G B) s).toReal) := by
  exact ⟨lintegral_coverTime_uses_ne_top hQp
      (Skeleton.isPositiveLaw_of_isDrawnRows hQ)
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) hA,
    toReal_lintegral_coverTime_uses hQp (Skeleton.isPositiveLaw_of_isDrawnRows hQ)
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) hA⟩

/-- **E-II-50(b), one production** (II.50(b), "and `1/(1 − q({p}))` for one production"). At every
priced grammar (and every cut law), every rule `s` and every production `p` (the binder `q`): the
expected number of independent draws from `s` until `p` is used is `1/(1 − q({p}))`, in `[0, ∞]`.

Reading: as in `lintegral_coverTime_uses_eq_sum_powerset` at `A = {p}`, stated in `ℝ≥0∞`
(`(1 − q({p}))⁻¹`), so there is no finiteness conjunct; `q({p})` is the kept probability of the
complement of `{p}`.

Widened: no activity hypothesis — when `p` is not reachable from `s` both sides are `∞`
(`q({p}) = 1`). -/
theorem lintegral_coverTime_singleton_uses_eq_inv {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (hQp : G.IsProperLaw Q)
    (s : V) (q : Σ T : V, G.Production T) :
    ∫⁻ ω, (RejectionSampling.coverTime {q} (fun q' => {τ : G.Derivation s | q' ∈ τ.uses}) ω :
        ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s) =
      (1 - G.keptProb Q (avoidingKeptSet G {q}) s)⁻¹ := by
  exact lintegral_coverTime_singleton_uses hQp
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) s q

/-- **E-II-50(b), when the covering time is finite** (II.50(b), "infinite otherwise: a
production `s` cannot reach is never used"). At every priced grammar (and every cut law), every
rule `s` and every finite set `A` of productions: the expected number of independent draws from `s`
until every production of `A` has been used is finite exactly when every production of `A` is
reachable from `s`.

Reading: the draws and the waiting time as in `lintegral_coverTime_uses_eq_sum_powerset`;
"reachable" is `G.Reach s q.1`, the production's rule reached from `s` (`s` itself included). -/
theorem lintegral_coverTime_uses_ne_top_iff_reach {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (hQp : G.IsProperLaw Q)
    (s : V) (A : Finset (Σ T : V, G.Production T)) :
    ∫⁻ ω, (RejectionSampling.coverTime A (fun q => {τ : G.Derivation s | q ∈ τ.uses}) ω : ℝ≥0∞)
        ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s) ≠ ⊤ ↔
      ∀ q ∈ A, G.Reach s q.1 := by
  exact lintegral_coverTime_uses_ne_top_iff hQp (Skeleton.isPositiveLaw_of_isDrawnRows hQ)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ)

/-! ## The spine reading of the chart (II.51)

A *charge-pointed derivation* from `s` is a derivation `τ` from `s` with one node `u` marked (`u :
DerivationNodes.Node τ`), given the mass `P(τ)·γ(p_u)`; `γ(p_u)` is `u.prod.elim 0 (fun e =>
ENNReal.ofReal (P.charge e.1 e.2))` (the charge of the production the node applies). The mass of a
set of charge-pointed derivations is the lower integral over the law from `s` of the sum over the
marked nodes in the set; it measures the derivation law and defines no new law. The spine is the
killed chain on rules with kernel `spineKernel P` and killing `spineKilling P` (abbreviations of
library objects, local to this file); its expected occupation from `s` is the Green function
`Σ_k 𝔎^k(s, ·)`, its stopping law `Σ_k 𝔎^k(s, R)·kill(R)`.

A closed share vector (one with zero entries) is read, as I.D13 and I.24 read it, as a share vector
on the restriction to its support: the statements below at every priced grammar of every skeleton
cover it through the priced grammars of that restriction, where a production of share `0` is absent
(never picked).

Every statement here is at a share vector, as a priced grammar carries one. -/

/-- **The spine kernel on rules** (an abbreviation of library objects, local to this file;
II.51(b)): `𝔎(R, S) = M(R, S)·Γ̄(S)/Γ̄(R)`, the mean matrix of the pricing output transformed by the
solved charges (the Doob transform of `M` by `Γ̄`). -/
noncomputable abbrev spineKernel {V : Type*} [Fintype V] {G : Skeleton V}
    (P : G.PricedGrammar) : Matrix V V ℝ :=
  fun R S => P.meanMat R S * P.solvedCharge S / P.solvedCharge R

/-- **The spine's killing rate** (an abbreviation of library objects, local to this file; II.51(b)):
`d(R)/Γ̄(R)`, the charge per node over the solved charge. -/
noncomputable abbrev spineKilling {V : Type*} [Fintype V] {G : Skeleton V}
    (P : G.PricedGrammar) : V → ℝ := Skeleton.PricedGrammar.spineKilling P

/-- **E-II-51(a), the total charge-pointed mass** (II.51(a), "the total mass is `Γ̄(s)`"). At every
priced grammar (any positive charge, any share vector) and every start `s`: the
charge-pointed derivations from `s` — a derivation with one node `u` marked, of mass
`P(τ)·γ(p_u)` — have total mass `Γ̄(s)`.

Reading: the mass is `∫⁻ τ, Σ_u γ(p_u) ∂P_s` in `[0, ∞]` (`u` ranging over the nodes
`DerivationNodes.Node τ`, `γ(p_u)` the charge of `u.prod`); `Γ̄(s) = P.solvedCharge s`.

Widened: productivity of `G` is not read. -/
theorem lintegral_tsum_node_charge {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.PricedGrammar) (s : V) :
    ∫⁻ τ : G.Derivation s, ∑' u : DerivationNodes.Node τ,
        u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) ∂P.derivationMeasure s =
      ENNReal.ofReal (P.solvedCharge s) := by
  exact Skeleton.PricedGrammar.lintegral_tsum_node_charge P s

open scoped Classical in
/-- **E-II-51(a), the marked node's production and rule** (II.51(a), "the charge-pointed
derivations whose marked node applies `p` have mass `t_s(p)·γ(p)`, those whose marked node is
labelled `R` have mass `v_s(R)·d(R)`"). At every priced grammar and every start `s`: the
charge-pointed derivations whose marked node applies `p ∈ R` have mass `t_s(p)·γ(p)`; those
whose marked node is labelled `R` have mass `v_s(R)·d(R)`, `d(R) = ⟨γ⟩_R`. Normalised by
`Γ̄(s)` (`lintegral_tsum_node_charge`) these are the spine's stopping law (`spine_stopping`).

Reading: masses as in `lintegral_tsum_node_charge`; "the marked node applies `p`" is
`u.prod = some ⟨R, p⟩`, "is labelled `R`" is `u.rule = R`; `t_s(p) = P.expectedUses s p`,
`v_s(R) = P.expectedVisits s R` (identified with the tree-law visitation in
`hasSum_transpose_pow_expectedVisits`), `d(R) = P.chargePerNode R`.

Widened: productivity of `G` is not read. -/
theorem lintegral_tsum_node_charge_eq_expectedUses_mul {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (P : G.PricedGrammar) (s : V) :
    (∀ (R : V) (p : G.Production R),
      ∫⁻ τ : G.Derivation s, ∑' u : DerivationNodes.Node τ,
          (if u.prod = some ⟨R, p⟩ then ENNReal.ofReal (P.charge R p) else 0)
          ∂P.derivationMeasure s =
        ENNReal.ofReal (P.expectedUses s p * P.charge R p)) ∧
    ∀ R : V,
      ∫⁻ τ : G.Derivation s, ∑' u : DerivationNodes.Node τ,
          (if u.rule = R then u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) else 0)
          ∂P.derivationMeasure s =
        ENNReal.ofReal (P.expectedVisits s R * P.chargePerNode R) := by
  exact ⟨fun R p => Skeleton.PricedGrammar.lintegral_tsum_node_ite_prod P s R p,
    fun R => Skeleton.PricedGrammar.lintegral_tsum_node_ite_rule_charge P s R⟩

/-- **E-II-51(a), the root choice of a unit of charge** (II.51(a), "those whose root applies `p`
have mass `P(p|s)·Γ̄(p) = m_p·Γ̄(s)/n_s` (II.1(d)). Normalised: the root of a charge-pointed
derivation applies `p` with probability `m_p/n_s`"). At every priced grammar, every start `s` and
every production `p` of `s`: the charge-pointed derivations whose root applies `p` have mass
`P(p|s)·Γ̄(p)`, which is `m_p·Γ̄(s)/n_s`; divided by the total mass, the root applies `p` with
probability `m_p/n_s` — the share vector is the root choice of a unit of charge drawn at random from
the derivation's accumulated charge.

Reading: "the root applies `p`" is the event `{σ | ∃ ch, σ = Derivation.node p ch}` of
`RootConditioning`; the mass is the lower integral over that event of `Σ_u γ(p_u)`; the total
mass is that of `lintegral_tsum_node_charge`; `P(p|s) = P.output s p`, `Γ̄(p) = P.prodSolvedCharge s
p`, `m_p = P.shares s p`, `n_s = G.n s`; the quotient is in `[0, ∞]`. This is the law-level
statement of which II.1(d) (`solvedCharge_eq_statMean_charge`, the real identity `P(p|R)Γ̄(p) =
m_pΓ̄(R)/n_R`) is the arithmetic.

Widened: productivity of `G` is not read. -/
theorem rootApplies_chargePointed {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.PricedGrammar) (s : V) (p : G.Production s) :
    ∫⁻ τ in {σ : G.Derivation s | ∃ ch, σ = Derivation.node p ch},
        ∑' u : DerivationNodes.Node τ, u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2))
        ∂P.derivationMeasure s =
      ENNReal.ofReal (P.output s p * P.prodSolvedCharge s p) ∧
    ∫⁻ τ in {σ : G.Derivation s | ∃ ch, σ = Derivation.node p ch},
        ∑' u : DerivationNodes.Node τ, u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2))
        ∂P.derivationMeasure s =
      ENNReal.ofReal (P.shares s p * P.solvedCharge s / (G.n s : ℝ)) ∧
    (∫⁻ τ in {σ : G.Derivation s | ∃ ch, σ = Derivation.node p ch},
        ∑' u : DerivationNodes.Node τ, u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2))
        ∂P.derivationMeasure s) /
      (∫⁻ τ : G.Derivation s, ∑' u : DerivationNodes.Node τ,
        u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) ∂P.derivationMeasure s) =
      ENNReal.ofReal (P.shares s p / (G.n s : ℝ)) := by
  exact Skeleton.PricedGrammar.rootApplies_chargePointed P s p

-- The chain of II.51(b) ("the path from the root to the marked node, read production by
-- production under the normalised mass, is a killed Markov chain") is stated below through its
-- kernel, occupation and stopping identities.

/-- **E-II-51(b), the spine kernel** (II.51(b), the kernel, its rows and its killing).
At every priced grammar: on productions the spine at a node of rule `R` applies `p` with
probability `m_p/n_R` (these sum to one), then stops with probability `γ(p)/Γ̄(p)` or moves to a
reference to `S` with probability `Γ̄(S)/Γ̄(p)` per reference (stop and moves sum to one). On
rules this is the chain `𝔎(R, S) = M(R, S)·Γ̄(S)/Γ̄(R)`, nonnegative, killed at rate
`d(R)/Γ̄(R)`, each row of `𝔎` plus the killing summing to one; the killing is at least
`γ_min / max_R Γ̄(R) > 0`, so the probability that the spine survives `k` steps is at most
`(1 − γ_min / max_R Γ̄(R))^k` (a geometric tail).

Reading: `𝔎 = spineKernel P`, the killing is `spineKilling P`; "per reference" is the multiplicity
`c_p(S) = G.mult R p S` of the references to `S`; `Γ̄(p) = P.prodSolvedCharge R p`; the
production-level kernel marginalised to rules is `𝔎` and the killing (third and fourth conjuncts);
`γ_min = G.leastCharge P.charge` (the instance argument is a typing argument: `G.leastCharge` needs
a production to exist, which holds on a skeleton with a rule),
`max_R Γ̄(R) = ⨆ T, P.solvedCharge T`; the probability of surviving `k` steps from `R` is the row
sum of `𝔎^k`.

Widened: productivity of `G` is not read. -/
theorem spineKernel_spec {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    [Nonempty ((R : V) × G.Production R)] (P : G.PricedGrammar) :
    (∀ R : V, ∑ p : G.Production R, P.shares R p / (G.n R : ℝ) = 1) ∧
    (∀ (R : V) (p : G.Production R),
      P.charge R p / P.prodSolvedCharge R p +
        ∑ S, (G.mult R p S : ℝ) * (P.solvedCharge S / P.prodSolvedCharge R p) = 1) ∧
    (∀ R S : V, spineKernel P R S = ∑ p : G.Production R, P.shares R p / (G.n R : ℝ) *
        ((G.mult R p S : ℝ) * (P.solvedCharge S / P.prodSolvedCharge R p))) ∧
    (∀ R : V, spineKilling P R = ∑ p : G.Production R, P.shares R p / (G.n R : ℝ) *
        (P.charge R p / P.prodSolvedCharge R p)) ∧
    (∀ R S : V, 0 ≤ spineKernel P R S) ∧
    (∀ R : V, ∑ S, spineKernel P R S + spineKilling P R = 1) ∧
    0 < G.leastCharge P.charge / (⨆ T, P.solvedCharge T) ∧
    (∀ R : V, G.leastCharge P.charge / (⨆ T, P.solvedCharge T) ≤ spineKilling P R) ∧
    ∀ (k : ℕ) (R : V), ∑ S, (spineKernel P ^ k) R S ≤
      (1 - G.leastCharge P.charge / ⨆ T, P.solvedCharge T) ^ k := by
  exact Skeleton.PricedGrammar.spineKernel_spec P

/-- **E-II-51(b), the spine's occupation** (II.51(b), "its expected occupation of `R` is
`v_s(R)·Γ̄(R)/Γ̄(s)`"). At every priced grammar and every start `s`: the Green function of
the spine kernel from `s` is `Σ_k 𝔎^k(s, R) = v_s(R)·Γ̄(R)/Γ̄(s)` (II.2's Neumann series,
transformed by `Γ̄`); and, read on the charge-pointed derivations, the nodes labelled `R` on the
path from the root to the marked node (both ends included) have total charge-pointed mass
`v_s(R)·Γ̄(R)` — the occupation, unnormalised (divide by the total mass `Γ̄(s)`).

Reading: `𝔎 = spineKernel P`; the series is a `HasSum` (finite); the path-count form is stated on
the nodes themselves: the count of `R` among the parents' rules along `u.path`
(`DerivationNodes.Node.path`, each step recording the parent's rule `z.1.1`) plus one when `u` is
labelled `R`, weighted by `γ(p_u)` and summed over the marked nodes; `v_s(R)`, `Γ̄` as in
`lintegral_tsum_node_charge_eq_expectedUses_mul`.

Widened: productivity of `G` is not read. -/
theorem spine_occupation {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.PricedGrammar) (s : V) :
    (∀ R : V, HasSum (fun k : ℕ => (spineKernel P ^ k) s R)
      (P.expectedVisits s R * P.solvedCharge R / P.solvedCharge s)) ∧
    ∀ R : V,
      ∫⁻ τ : G.Derivation s, ∑' u : DerivationNodes.Node τ,
          u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) *
            (((u.path.map fun z => z.1.1).count R + if u.rule = R then 1 else 0 : ℕ) : ℝ≥0∞)
          ∂P.derivationMeasure s =
        ENNReal.ofReal (P.expectedVisits s R * P.solvedCharge R) := by
  exact Skeleton.PricedGrammar.spine_occupation P s

/-- **E-II-51(b), the spine's stopping law** (II.51(b), "its stopping law is `t_s(p)·γ(p)/Γ̄(s)` on
productions and `v_s(R)·d(R)/Γ̄(s)` on rules (II.1(f)); at the unit charge the stopping law is the
pointed law of II.41(b)"). At every priced grammar and every
start `s`: the spine from `s` stops at a node of rule `R` with probability
`Σ_k 𝔎^k(s, R)·d(R)/Γ̄(R) = v_s(R)·d(R)/Γ̄(s)` and stops having applied `p ∈ R` with probability
`Σ_k 𝔎^k(s, R)·(m_p/n_R)·γ(p)/Γ̄(p) = t_s(p)·γ(p)/Γ̄(s)`; the stopping law on rules sums to one
(II.1(f)); at the unit charge it is `v_s(R)/Σ_S v_s(S)`, the pointed law of II.41(b). These are
the masses of `lintegral_tsum_node_charge_eq_expectedUses_mul` normalised by `Γ̄(s)`.

Reading: `𝔎 = spineKernel P`, the killing `spineKilling P`; the series are `HasSum`s; `t_s`, `v_s`,
`d` as in `lintegral_tsum_node_charge_eq_expectedUses_mul`; the unit charge is
`P.charge = G.unitCharge`.

Widened: productivity of `G` is not read. -/
theorem spine_stopping {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.PricedGrammar) (s : V) :
    (∀ R : V, HasSum (fun k : ℕ => (spineKernel P ^ k) s R * spineKilling P R)
      (P.expectedVisits s R * P.chargePerNode R / P.solvedCharge s)) ∧
    (∀ (R : V) (p : G.Production R), HasSum (fun k : ℕ => (spineKernel P ^ k) s R *
        (P.shares R p / (G.n R : ℝ) * (P.charge R p / P.prodSolvedCharge R p)))
      (P.expectedUses s p * P.charge R p / P.solvedCharge s)) ∧
    ∑ R, P.expectedVisits s R * P.chargePerNode R / P.solvedCharge s = 1 ∧
    (P.charge = G.unitCharge → ∀ R : V,
      P.expectedVisits s R * P.chargePerNode R / P.solvedCharge s =
        P.expectedVisits s R / ∑ S, P.expectedVisits s S) := by
  exact Skeleton.PricedGrammar.spine_stopping P s

/-- **E-II-51(b), witness** (II.51(b), "Occupation and stopping law differ: witness II.41(c)'s
grammar"). On `s → e | ⟨A⟩`, `A → a` at the unit charge and equal shares, the
spine occupies `s` with expectation `1` and `A` with `1/4`, but stops at `s` with probability
`3/4` and at `A` with `1/4`. A witness grammar.

Reading: the skeleton is `pointedNodeGrammar` (rules `s = 0`, `A = 1`); the priced grammar exists
and the values hold at every priced grammar with the unit charge and equal shares; occupation and
stopping law are the Green-function sums of `spine_occupation` and `spine_stopping`,
stated as `HasSum`s. -/
theorem witness_pointedNodeGrammar_spine_occupation_ne_stopping :
    (∃ P : pointedNodeGrammar.PricedGrammar,
      P.charge = pointedNodeGrammar.unitCharge ∧ P.shares = pointedNodeGrammar.equalShares) ∧
    ∀ P : pointedNodeGrammar.PricedGrammar,
      P.charge = pointedNodeGrammar.unitCharge → P.shares = pointedNodeGrammar.equalShares →
      HasSum (fun k : ℕ => (spineKernel P ^ k) 0 0) 1 ∧
      HasSum (fun k : ℕ => (spineKernel P ^ k) 0 1) (1 / 4) ∧
      HasSum (fun k : ℕ => (spineKernel P ^ k) 0 0 * spineKilling P 0) (3 / 4) ∧
      HasSum (fun k : ℕ => (spineKernel P ^ k) 0 1 * spineKilling P 1) (1 / 4) := by
  exact PointedNodeWitness.spine_witness

/-- **E-II-51(c), many-to-one at the marked node** (II.51(c)). At every priced
grammar, every start `s` and every nonnegative statistic `F` of the complete derivation below a
node: `𝔼[Σ_u γ(p_u)·F(τ_u)] = Σ_p t_s(p)·γ(p)·𝔼[F(τ) | the root applies p]`, the derivation law
from the rule of `p` conditioned on its root applying `p`; equivalently
`= Γ̄(s)·Σ_p stop_s(p)·𝔼[F(τ) | the root applies p]` with `stop_s(p)` the spine's stopping law on
productions (`spine_stopping`), a convergent series — that is `Γ̄(s)·𝔼_spine[F(p_U, τ_U)]`: given
the production `p` applied at the spine's stopping node `U`, the subtree `τ_U` has the law of the
rule of `p` conditioned on its root applying `p` (II.4, II.32).

Reading: `F : ∀ T, G.Derivation T → [0, ∞]` reads the complete derivation `τ_u` below the marked
node (`u.subtree`, of rule `u.rule`); that derivation carries the production `p_u` at its root,
so a statistic of `(p_u, τ_u)` is a statistic of `τ_u` (no narrowing); the conditional law is
`ProbabilityTheory.cond` of the law from `R` at the event `{σ | ∃ ch, σ = Derivation.node p ch}`
(positive mass `P(p|R)`); `stop_s(p)` is the sum of the series of `spine_stopping`, written
as a `tsum` of the kernel's powers, which reads `0` on a divergent family, so its summability is
stated beside the equality that reads it; both sides in `[0, ∞]`.

Widened: productivity of `G` is not read. -/
theorem chargePointed_manyToOne_and_summable {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (P : G.PricedGrammar) (s : V)
    (F : ∀ T : V, G.Derivation T → ℝ≥0∞) :
    ∫⁻ τ : G.Derivation s, ∑' u : DerivationNodes.Node τ,
        u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) * F u.rule u.subtree
        ∂P.derivationMeasure s =
      ∑ R, ∑ p : G.Production R, ENNReal.ofReal (P.expectedUses s p * P.charge R p) *
        ∫⁻ σ, F R σ
          ∂(P.derivationMeasure R)[|{σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch}] ∧
    (∀ (R : V) (p : G.Production R),
      Summable fun k : ℕ => (spineKernel P ^ k) s R *
        (P.shares R p / (G.n R : ℝ) * (P.charge R p / P.prodSolvedCharge R p))) ∧
    ∫⁻ τ : G.Derivation s, ∑' u : DerivationNodes.Node τ,
        u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) * F u.rule u.subtree
        ∂P.derivationMeasure s =
      ENNReal.ofReal (P.solvedCharge s) *
        ∑ R, ∑ p : G.Production R,
          ENNReal.ofReal (∑' k : ℕ, (spineKernel P ^ k) s R *
            (P.shares R p / (G.n R : ℝ) * (P.charge R p / P.prodSolvedCharge R p))) *
          ∫⁻ σ, F R σ
            ∂(P.derivationMeasure R)[|{σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch}] := by
  exact Skeleton.PricedGrammar.chargePointed_manyToOne_and_summable P s F

/-- **E-II-51(d), equal shares** (II.51(d)). At every priced grammar: the shares are
the equal shares exactly when, at every rule `R`, each production of `R` holds an equal share
`Γ̄(R)/n_R` of the charge-pointed mass from `R` by the root's choice (`rootApplies_chargePointed`);
and at the equal shares the spine applies every production of a rule with probability `1/n_R` and
the solved charge of each rule is the harmonic mean `n_R / Σ_p Γ̄(p)⁻¹` of the solved
charges through its productions — the harmonic mean is the solved charge at which each production
holds an equal share of the charge-pointed mass. At any share vector the root choice is `m_p/n_R`
(`rootApplies_chargePointed`, the chart's read-off I.21(a)).

Reading: the mass "by the root's choice" is the mass of `rootApplies_chargePointed` (the
charge-pointed derivations from `R` whose root applies `p`); the spine's production choice is
`m_p/n_R` (`spineKernel_spec`); `P.shares = G.equalShares` is `m ≡ 1`.

Widened: productivity of `G` is not read. -/
theorem equalShares_iff_rootApplies {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.PricedGrammar) :
    (P.shares = G.equalShares ↔ ∀ (R : V) (p : G.Production R),
      ∫⁻ τ in {σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch},
          ∑' u : DerivationNodes.Node τ, u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2))
          ∂P.derivationMeasure R =
        ENNReal.ofReal (P.solvedCharge R / (G.n R : ℝ))) ∧
    (P.shares = G.equalShares → ∀ R : V,
      (∀ p : G.Production R, P.shares R p / (G.n R : ℝ) = 1 / (G.n R : ℝ)) ∧
      P.solvedCharge R = (G.n R : ℝ) / ∑ p : G.Production R, (P.prodSolvedCharge R p)⁻¹) := by
  exact Skeleton.PricedGrammar.equalShares_iff_rootApplies P

/-! ## M. The spinal decomposition (II.52)

A *marked derivation* from `s` is `Skeleton.MarkedDerivation`: a derivation `τ` from `s` with one
node `u` marked. The *charge-pointed law* `P.chargePointedLaw s` gives `(τ, u)` the mass
`P(τ)·γ(p_u)/Γ̄(s)`: the charge-pointed measure of II.51(a) normalised by its total mass. It is read
off the derivation law and the charge of the priced grammar. The *split*
`Skeleton.markedSplitMeasurableEquiv s` cuts a marked derivation along the path from the root to the
mark into a `Skeleton.SpineSplit s`: per step of the path the production applied, the reference
taken and the complete derivations at the other references (`SpineSplit.step`), and at the mark the
derivation hanging there (`SpineSplit.stop`). The law of the decomposition is the pushforward of
the charge-pointed law under the split. The spine kernel and killing are the library
`P.spineKernel` (`𝔎(R, S) = M(R, S)·Γ̄(S)/Γ̄(R)`, equal entry by entry to this file's
`spineKernel P`) and `P.spineKilling` (`d(R)/Γ̄(R)`).

That the root applies `p` with probability `m_p/n_s`, the first step of the chain, is stated in
`rootApplies_chargePointed`. -/

/-- **E-II-52(a), the charge-pointed law** (II.52(a)). At every priced grammar (any
positive charge, any share vector) and every start `s`: the charge-pointed law on the marked
derivations from `s` is a probability measure, and it gives the derivation `τ` marked at `u` the
mass `P(τ)·γ(p_u)/Γ̄(s)` — the charge-pointed derivations of II.51(a) normalised by their total
mass `Γ̄(s)` (`lintegral_tsum_node_charge`).

Reading: `γ(p_u)` is `MarkedDerivation.markCharge P.charge x` (the charge of the production at
the mark); `P(τ) = x.tree.prob P.output`; the
quotient is in `[0, ∞]`.

Widened: productivity of `G` is not read. -/
theorem chargePointedLaw_singleton_eq_div_solvedCharge {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (P : G.PricedGrammar) (s : V) :
    IsProbabilityMeasure (P.chargePointedLaw s) ∧
    ∀ x : G.MarkedDerivation s, P.chargePointedLaw s {x} =
      ENNReal.ofReal (x.tree.prob P.output) * MarkedDerivation.markCharge P.charge x /
        ENNReal.ofReal (P.solvedCharge s) := by
  exact ⟨P.isProbabilityMeasure_chargePointedLaw s, P.chargePointedLaw_singleton s⟩

/-- **E-II-52(b), the path is the spine** (II.52(b), "the path from the root to `u`, read
production by production, is the spine of II.51(b): a killed Markov chain from `s` that at a node
of rule `R` applies `p` with probability `m_p/n_R`, stops with probability `γ(p)/Γ̄(p)` and
otherwise moves to a reference of rule `S` in the body of `p` with probability `Γ̄(S)/Γ̄(p)` per
reference";
"the marked node is the chain's stopping node"). At every priced grammar and every start `s`:
under the charge-pointed law, the probability that the path to the mark is a given path — a list
of steps, each a rule `R`, a production `p` of `R` and a reference `(S, i)` of `p` — and that the
mark applies a given production `q` of a rule `T` is the probability of that run of the chain: the
product over the steps of `(m_p/n_R)·(Γ̄(S)/Γ̄(p))`, times the probability
`(m_q/n_T)·(γ(q)/Γ̄(q))` of applying `q` and stopping.

Reading: the event is read on the split (`Skeleton.SpineSplit.path`, the steps of the path, equal
to `DerivationNodes.Node.path` by `Node.path_spineSplit`; `Skeleton.SpineSplit.markProd`, the
production at the mark, equal to the node's production by `Node.markProd_spineSplit`); the path and
mark production are those of an arbitrary split datum `y`, so every path a marked derivation can
have is covered (and only those: a list of steps that does not chain from `s` is no path); a step
`z` is `⟨⟨R, p⟩, ⟨S, i⟩⟩`, so `z.1.1 = R`, `z.1.2 = p`, `z.2.1 = S`; "per reference" is per `i`.

Widened: productivity of `G` is not read. -/
theorem map_chargePointedLaw_path {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.PricedGrammar) (s : V) (y : G.SpineSplit s) :
    Measure.map (markedSplitMeasurableEquiv s) (P.chargePointedLaw s)
        {y' | y'.path = y.path ∧ y'.markProd = y.markProd} =
      ENNReal.ofReal ((y.path.map fun z => P.shares z.1.1 z.1.2 / (G.n z.1.1 : ℝ) *
          (P.solvedCharge z.2.1 / P.prodSolvedCharge z.1.1 z.1.2)).prod *
        y.markProd.elim 0 fun e => P.shares e.1 e.2 / (G.n e.1 : ℝ) *
          (P.charge e.1 e.2 / P.prodSolvedCharge e.1 e.2)) := by
  exact P.map_chargePointedLaw_path s y

/-- **E-II-52(b), the decomposition: one step of the path** (II.52(b), the chain's step and "given
the path, the complete derivations at every other reference of every production on it — the
off-path references of the productions above `u` … — are independent, each with the pricing
output's law from the rule referenced there (II.32, II.4)"). At every priced grammar and every
rule `R`: under the law of the split from `R`, the split that leaves `R` through the production `p`
and its reference `c` to `S`, with the derivations `off` at the other references of `p` and the
split `rest` from `S`, has probability `(m_p/n_R)·(Γ̄(S)/Γ̄(p))` (the chain applies `p` and moves to
`c`) times `Π_{c' ≠ c} P(off c')` (the other references hold independent derivations from their
rules under the pricing output) times the probability of `rest` under the law of the split from `S`
(the rest of the path with its marked derivation has the charge-pointed law from the rule of the
reference taken, independently of `p`, `c` and `off`: the Markov property). With
`map_chargePointedLaw_stop` this determines the law of the split from every rule, by induction on
the split: it is the spine's path law times independent derivations at all the references off the
path and below the mark.

Reading: the law of the split from `R` is the pushforward of `P.chargePointedLaw R` under
`Skeleton.markedSplitMeasurableEquiv R`; on the countable split type (discrete σ-algebra) a law is
its point masses, so the factorisation of the point masses is the independence and the laws stated
in the clause (the product over the references `c' ≠ c` is the product law of the off-path family,
each factor `Derivation.prob P.output` being the mass of the derivation law from the referenced
rule, `RootConditioning.derivationMeasure_singleton`); `c = ⟨S, i⟩`,
`Γ̄(S) = P.solvedCharge c.1`, `Γ̄(p) = P.prodSolvedCharge R p`.

Widened: productivity of `G` is not read. -/
theorem map_chargePointedLaw_step {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.PricedGrammar) (R : V) (p : G.Production R)
    (c : Σ S : V, Fin (G.mult R p S))
    (off : ∀ c' : Σ S : V, Fin (G.mult R p S), c' ≠ c → G.Derivation c'.1)
    (rest : G.SpineSplit c.1) :
    Measure.map (markedSplitMeasurableEquiv R) (P.chargePointedLaw R)
        {SpineSplit.step p c off rest} =
      ENNReal.ofReal (P.shares R p / (G.n R : ℝ) *
          (P.solvedCharge c.1 / P.prodSolvedCharge R p) *
          ∏ c' : {c' : Σ S : V, Fin (G.mult R p S) // c' ≠ c}, (off c'.1 c'.2).prob P.output) *
        Measure.map (markedSplitMeasurableEquiv c.1) (P.chargePointedLaw c.1) {rest} := by
  exact P.map_chargePointedLaw_step R p c off rest

/-- **E-II-52(b), the decomposition: the mark** (II.52(b), the chain's stop and "given the path,
the complete derivations … at all the references of `p_u` at `u` — are independent, each with the
pricing output's law from the rule referenced there"). At every priced grammar and every rule `R`:
under the law of the split from `R`, the split that marks the root of the derivation
`node p ch` (`p` a production of `R`) has probability `(m_p/n_R)·(γ(p)/Γ̄(p))` (the chain applies
`p` and stops) times `Π_c P(ch c)` (the references of `p` hold independent derivations from their
rules under the pricing output).

Reading: as in `map_chargePointedLaw_step`; `ch` indexes the references of `p` as `(S, i)`; on a
skeleton every derivation from `R` is a `node p ch`, so every `stop` datum is covered.

Widened: productivity of `G` is not read. -/
theorem map_chargePointedLaw_stop {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.PricedGrammar) (R : V) (p : G.Production R)
    (ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S) :
    Measure.map (markedSplitMeasurableEquiv R) (P.chargePointedLaw R)
        {SpineSplit.stop (Derivation.node p ch)} =
      ENNReal.ofReal (P.shares R p / (G.n R : ℝ) * (P.charge R p / P.prodSolvedCharge R p) *
        ∏ c : Σ S : V, Fin (G.mult R p S), (ch c.1 c.2).prob P.output) := by
  exact P.map_chargePointedLaw_stop R p ch

/-- **E-II-52(b), the stopping law of the mark** (II.52(b), "the marked node is the chain's
stopping node; its label and production have the stopping law of II.51(b)"). At every
priced grammar and every start `s`, under the charge-pointed law: the series
`Σ_k 𝔎^k(s, R)·(m_p/n_R)·(γ(p)/Γ̄(p))` converges and the mark applies the production `p` of `R`
with probability its sum — the chain's probability of stopping at a node of rule `R` having
applied `p` — which is `t_s(p)·γ(p)/Γ̄(s)`; and the series `Σ_k 𝔎^k(s, R)·kill(R)` converges and
the mark is labelled `R` with probability its sum, which is `v_s(R)·d(R)/Γ̄(s)`.

Reading: `𝔎 = P.spineKernel`, `kill = P.spineKilling`; the series are real `tsum`s, read `0` on a
divergent family, so each is stated summable beside its value (the convergence is that of the
spine's stopping law, `spine_stopping`); `t_s(p) = P.expectedUses s p`,
`v_s(R) = P.expectedVisits s R`, `d(R) = P.chargePerNode R`; "the mark applies `p`" is
`x.mark.prod = some ⟨R, p⟩`, "is labelled `R`" is `x.mark.rule = R`.

Widened: productivity of `G` is not read. -/
theorem chargePointedLaw_markStopping_and_summable {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (P : G.PricedGrammar) (s : V) :
    (∀ (R : V) (p : G.Production R),
      (Summable fun k : ℕ => (P.spineKernel ^ k) s R *
        (P.shares R p / (G.n R : ℝ) * (P.charge R p / P.prodSolvedCharge R p))) ∧
      P.chargePointedLaw s {x | x.mark.prod = some ⟨R, p⟩} =
        ENNReal.ofReal (∑' k : ℕ, (P.spineKernel ^ k) s R *
          (P.shares R p / (G.n R : ℝ) * (P.charge R p / P.prodSolvedCharge R p))) ∧
      P.chargePointedLaw s {x | x.mark.prod = some ⟨R, p⟩} =
        ENNReal.ofReal (P.expectedUses s p * P.charge R p / P.solvedCharge s)) ∧
    ∀ R : V,
      (Summable fun k : ℕ => (P.spineKernel ^ k) s R * P.spineKilling R) ∧
      P.chargePointedLaw s {x | x.mark.rule = R} =
        ENNReal.ofReal (∑' k : ℕ, (P.spineKernel ^ k) s R * P.spineKilling R) ∧
      P.chargePointedLaw s {x | x.mark.rule = R} =
        ENNReal.ofReal (P.expectedVisits s R * P.chargePerNode R / P.solvedCharge s) := by
  exact P.chargePointedLaw_markStopping_and_summable s

/-- **E-II-52(c), many-to-one on the path** (II.52(c)). At every priced grammar and
every start `s`, for every nonnegative statistic `F` of a marked derivation:
`𝔼[Σ_{u ∈ τ} γ(p_u)·F(τ, u)] = Γ̄(s)·𝔼[F]`, the left mean over the derivation law from `s`, the
right one under the charge-pointed law. Through the split (`map_chargePointedLaw_step`,
`map_chargePointedLaw_stop`) the right side is the spine's path law times independent derivations at
its references. II.51(c) (`chargePointed_manyToOne_and_summable`) is the case of an `F` reading the
marked node's rule and subtree only.

Reading: `F : G.MarkedDerivation s → ℝ≥0∞`, every such function measurable (discrete σ-algebra);
both sides in `[0, ∞]`.

Widened: productivity of `G` is not read. -/
theorem manyToOne_chargePointedLaw {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.PricedGrammar) (s : V) (F : G.MarkedDerivation s → ℝ≥0∞) :
    ∫⁻ τ : G.Derivation s, ∑' u : DerivationNodes.Node τ,
        u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) * F ⟨τ, u⟩
        ∂P.derivationMeasure s =
      ENNReal.ofReal (P.solvedCharge s) * ∫⁻ x, F x ∂P.chargePointedLaw s := by
  exact P.manyToOne_chargePointedLaw s F

/-- **E-II-52(d), the depth of a unit of charge** (II.52(d), "the depth of the marked node is the
chain's lifetime: for every `k ≥ 0`, `P(depth ≥ k) = Σ_R (𝔎^k)(s, R)`"). At every
priced grammar, every start `s` and every `k`: under the charge-pointed law the mark lies at depth
at least `k` with probability `Σ_R 𝔎^k(s, R)`, the probability that the spine survives `k` steps.

Reading: the depth is `DerivationNodes.Node.depth` of the mark (the number of steps from the
root); `𝔎 = P.spineKernel`.

Widened: productivity of `G` is not read. -/
theorem chargePointedLaw_depth {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.PricedGrammar) (s : V) (k : ℕ) :
    P.chargePointedLaw s {x | k ≤ x.mark.depth} =
      ENNReal.ofReal (∑ R, (P.spineKernel ^ k) s R) := by
  exact P.chargePointedLaw_depth s k

/-- **E-II-52(d), the mean depth** (II.52(d), "its mean is `Σ_R v_s(R)·Γ̄(R)/Γ̄(s) − 1`, the total
expected occupation of II.51(b) less the root"). At every priced grammar and every start
`s`: under the charge-pointed law the mean depth of the mark is `Σ_R v_s(R)·Γ̄(R)/Γ̄(s) − 1`.

Reading: the mean is the lower integral of the depth in `[0, ∞]`; `v_s(R) = P.expectedVisits s R`;
the real number inside is at least `0` (the occupation at `s` is at least `1`), so the right side
is that real number.

Widened: productivity of `G` is not read. -/
theorem lintegral_depth_chargePointedLaw {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.PricedGrammar) (s : V) :
    ∫⁻ x, (x.mark.depth : ℝ≥0∞) ∂P.chargePointedLaw s =
      ENNReal.ofReal
        (∑ R, P.expectedVisits s R * P.solvedCharge R / P.solvedCharge s - 1) := by
  exact P.lintegral_depth_chargePointedLaw s

/-- **E-II-52(d), the rules along the path** (II.52(d), "the sequence of rules along the path to
the mark is the chain's trajectory"). At every priced grammar and every start `s`:
under the charge-pointed law, the rules along the path from the root to the mark, the mark's rule
last, are `s, R₁, …, R_k` with probability `𝔎(s, R₁)·𝔎(R₁, R₂)⋯𝔎(R_{k−1}, R_k)·kill(R_k)`: the
probability that the killed chain on rules from `s` runs through `R₁, …, R_k` and is killed at
`R_k`.

Reading: the rules along the path are the parents' rules of the steps of `Node.path` (`z.1.1`)
followed by `Node.rule` of the mark; they always start with `s`, so `s :: rs` ranges over every
possible sequence; the product is over the consecutive pairs of `s :: rs` (`List.zipWith`);
`𝔎 = P.spineKernel`, `kill = P.spineKilling`.

Widened: productivity of `G` is not read. -/
theorem chargePointedLaw_trajectory {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.PricedGrammar) (s : V) (rs : List V) :
    P.chargePointedLaw s {x | x.mark.path.map (fun z => z.1.1) ++ [x.mark.rule] = s :: rs} =
      ENNReal.ofReal ((List.zipWith (fun a b => P.spineKernel a b) (s :: rs) rs).prod *
        P.spineKilling ((s :: rs).getLast (List.cons_ne_nil s rs))) := by
  exact P.chargePointedLaw_trajectory s rs

/-! ## N. The natural domain (II.53)

A *log-weight table* is `θ : G.ProdFun` (a real value at every production; its weight table is
`NaturalDomain.expTable θ = e^θ`, I.D21). Its *tree total* from `s` is
`NaturalDomain.treeTotal θ s = Σ_{τ ∈ Der(s)} e^{⟨θ, N(τ)⟩}` in `[0, ∞]` (`⟨θ, N(τ)⟩` is
`τ.pathStat θ`; the tree total of `e^θ`, I.33); the *natural domain* is
`NaturalDomain.natDomain s = {θ | Z_s(θ) ≠ ⊤}`; the *named law* of `θ` from `s` is
`NaturalDomain.logLinearLaw θ s` (`τ ↦ e^{⟨θ, N(τ)⟩}/Z_s(θ)`, I.35), and its rows are the
named rows `G.namedRows (expTable θ)`. A rule potential `c` acts by
`NaturalDomain.potentialShift c`, and `NaturalDomain.DifferByPotential θ θ'` is the gauge relation.
The log-weight table of a strictly positive law `Q` is `G.shareLogits Q` (`log Q`, entry by
entry). Convexity, interior,
frontier and openness are read in `G.ProdFun = ℝ^{productions}` with its product topology. A *safe
law* is `IsSafeLaw G Q` (proper, strictly positive, subcritical: the chart's image at every
charge, I.21(a)); a *strictly positive critical law* is `IsCriticalPositiveLaw G Q` (proper,
strictly positive, `realRadius (G.meanMatrix Q) = 1`).

Every statement here is about named laws (I.D21).

Hypotheses. The grammar of II.53 is productive with start `s`. A statement that reads rows at every
rule carries `hprod : G.Productive` and `hpre : G.IsPreconditioned s` (the tree total may be
infinite at a rule the start does not reach, and the gauge's "only if" fails there); (a) and the
quotient's dimension carry less, as do the face clause `naturalDomain_faceTable_limit` and the size
line `natDomain_sizeTilt` (no grammar hypothesis; the size line at every strictly positive table).
No charge is read, except by the chart conjunct of `interior_natDomain_eq_safe` (every positive
charge) and by the maximum-entropy instance (the admissible charge it tilts by).

The tilt by which RECAST, described in Chapter I's file, brings a table to a target size is the size
line of `natDomain_sizeTilt`. -/

/-- **A safe law on `G`** (an abbreviation of library objects, local to this file; I.21(a)): proper,
strictly positive and subcritical rows. -/
abbrev IsSafeLaw {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (Q : G.ProdFun) :
    Prop := Skeleton.IsSafeLaw G Q

/-- **A strictly positive critical law on `G`** (an abbreviation of library objects, local to this
file): proper, strictly positive rows whose mean matrix has spectral radius exactly one. -/
abbrev IsCriticalPositiveLaw {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (Q : G.ProdFun) : Prop :=
  G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ realRadius (G.meanMatrix Q) = 1

section NaturalDomain

open NaturalDomain

/-- **E-II-53(a), the domain is convex** (II.53(a)). The log-weight tables
with a finite tree total from `s`, `D_s = {θ : Z_s(θ) < ∞}`, form a convex subset of
`ℝ^{productions}`.

Widened: no hypothesis on the skeleton (the clause states it at a productive one).
-/
theorem convex_natDomain {V : Type*} [Fintype V] (G : Skeleton V) (s : V) :
    Convex ℝ (natDomain (G := G) s) := by
  exact PricedGrammars.NaturalDomain.convex_natDomain s

/-- **E-II-53(a), the log tree total is convex** (II.53(a)). `log Z_s` is a
convex function on the natural domain `D_s`.

Reading: `log Z_s(θ)` is `NaturalDomain.logTreeTotal θ s`, finite on `D_s`.
Widened: no hypothesis on the skeleton (on a rule with no derivation `Z_s ≡ 0`
and the
log reads `0`). -/
theorem convexOn_logTreeTotal {V : Type*} [Fintype V] (G : Skeleton V) (s : V) :
    ConvexOn ℝ (natDomain (G := G) s) fun θ => logTreeTotal θ s := by
  exact PricedGrammars.NaturalDomain.convexOn_logTreeTotal s

/-- **E-II-53(b), the gauge** (II.53(b)). Two log-weight tables in the
natural domain name one law from `s` iff they differ by a rule potential,
`θ′(p) = θ(p) + c(R_p) − Σ_{refs of p} c(S)`.

Reading: "name one law from `s`" is equality of the named laws `logLinearLaw · s` on `Der(s)`; both
tables lie in `D_s` (off it the named law is the junk `0`). Preconditioning is carried
because the "only if" reads every production: a production of a rule the start does not reach can
be changed freely without changing the law from `s`. -/
theorem logLinearLaw_eq_iff_differByPotential {V : Type*} [Fintype V] (G : Skeleton V) (hprod :
    G.Productive)
    (s : V) (hpre : G.IsPreconditioned s) {θ θ' : G.ProdFun} (hθ : θ ∈ natDomain s)
    (hθ' : θ' ∈ natDomain s) :
    logLinearLaw θ' s = logLinearLaw θ s ↔ DifferByPotential θ θ' := by
  exact PricedGrammars.NaturalDomain.logLinearLaw_eq_iff_differByPotential G hprod s hpre hθ
    hθ'

/-- **E-II-53(b), the quotient's dimension** (II.53(b)). The natural domain
is a union of gauge orbits; the gauge relation is "the difference lies in the space of rule
potentials" (the shifts `potentialShift c 0`, `c` a rule potential); the quotient of the
log-weight tables by that space has dimension `Σ_R (n_R − 1)`, the dimension of the share simplices
(I.21); and `D_s` has nonempty interior, so its image in the quotient has that dimension too.

Reading: the space of rule potentials is the `Submodule.span` of the shifts (already a subspace);
`n_R − 1` is natural subtraction; the
quotient is `G.ProdFun ⧸ W` and its dimension `Module.finrank`. The dimension claim says the
potentials act freely: on a productive skeleton `c ↦ potentialShift c 0` is injective.
Widened: preconditioning is not read; the cylinder and interior
clauses need no productivity. -/
theorem natDomain_gauge_dim {V : Type*} [Fintype V] (G : Skeleton V) (hprod : G.Productive) (s : V)
    :
    (∀ (c : V → ℝ) (θ : G.ProdFun), (potentialShift c θ ∈ natDomain s ↔ θ ∈ natDomain s)) ∧
    (∀ θ θ' : G.ProdFun, DifferByPotential θ θ' ↔
      θ' - θ ∈ Submodule.span ℝ {η : G.ProdFun | ∃ c : V → ℝ,
        η = potentialShift c 0}) ∧
    Module.finrank ℝ (G.ProdFun ⧸ Submodule.span ℝ {η : G.ProdFun | ∃ c : V → ℝ,
        η = potentialShift c 0}) = ∑ R, (G.n R - 1) ∧
    (interior (natDomain (G := G) s)).Nonempty := by
  exact PricedGrammars.NaturalDomain.natDomain_gauge_dim G hprod s

/-- **E-II-53(c), the interior is the safe laws** (II.53(c)). On a
productive skeleton preconditioned at `s`: every table of the natural domain names, from `s`, the
law of proper, strictly positive rows (its named rows); a table of `D_s` lies in the
interior of `D_s` exactly when those rows are subcritical; every safe law `Q` is named by an
interior table, `log Q`, whose rows are `Q` itself; and the rows named by an interior table are, at
every positive charge, the pricing output of exactly one share vector (I.21(a)). With
`logLinearLaw_eq_iff_differByPotential`: modulo the gauge, the interior of `D_s` is exactly the safe
laws.

Reading: the rows named by `θ` are `G.namedRows (expTable θ)`; "names the law" is
`logLinearLaw θ s τ = τ.prob (rows)` at every derivation from `s`; the chart is `G.chart γ m`. -/
theorem interior_natDomain_eq_safe {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hprod : G.Productive) (s : V) (hpre : G.IsPreconditioned s) :
    (∀ θ ∈ natDomain (G := G) s, G.IsProperLaw (G.namedRows (expTable θ)) ∧
      G.IsPositiveLaw (G.namedRows (expTable θ)) ∧
      ∀ τ : G.Derivation s, logLinearLaw θ s τ = τ.prob (G.namedRows (expTable θ))) ∧
    (∀ θ ∈ natDomain (G := G) s, θ ∈ interior (natDomain s) ↔
      G.IsSubcriticalLaw (G.namedRows (expTable θ))) ∧
    (∀ Q : G.ProdFun, IsSafeLaw G Q → G.shareLogits Q ∈ interior (natDomain s) ∧
      G.namedRows (expTable (G.shareLogits Q)) = Q) ∧
    ∀ θ ∈ interior (natDomain (G := G) s), ∀ γ : G.ProdFun, G.IsPositiveCharge γ →
      ∃! m : G.ProdFun, G.IsShareVector m ∧ G.chart γ m = G.namedRows (expTable θ) := by
  exact PricedGrammars.NaturalDomain.interior_natDomain_eq_safe G hprod s hpre

/-- **E-II-53(c), the rest of the domain is the critical laws** (II.53(c)).
On a productive skeleton preconditioned at `s`: a table of `D_s` outside its interior
names a strictly positive critical law (`ρ = 1`, `Z_s < ∞`: a law with a finite tree total that is
not safe is critical); every strictly positive critical law `Q` is named by `log Q`, a table of
`D_s` outside its interior, whose rows are `Q` itself; and when no component reachable from `s` is
branching (a linear grammar), `D_s` is open: its boundary contains no point of `D_s`. (That the
boundary meets `D_s` on some branching grammar is `witness_branchOrHalt_boundary_in_natDomain`.)

Reading: "critical" is `IsCriticalPositiveLaw` of the named rows; "linear" is: no rule of the
down-closure of `s` lies in a branching component (`Condensation.IsBranchingComponent`); "the
boundary belongs to no linear `D_s`" is `IsOpen (natDomain s)`. -/
theorem natDomain_diff_interior_eq_critical {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hprod : G.Productive) (s : V) (hpre : G.IsPreconditioned s) :
    (∀ θ ∈ natDomain (G := G) s \ interior (natDomain s),
      IsCriticalPositiveLaw G (G.namedRows (expTable θ))) ∧
    (∀ Q : G.ProdFun, IsCriticalPositiveLaw G Q →
      G.shareLogits Q ∈ natDomain s \ interior (natDomain s) ∧
      G.namedRows (expTable (G.shareLogits Q)) = Q) ∧
    ((∀ R ∈ Condensation.downClosure G s, ¬ Condensation.IsBranchingComponent G R) →
      IsOpen (natDomain (G := G) s)) := by
  exact PricedGrammars.NaturalDomain.natDomain_diff_interior_eq_critical G hprod s hpre

/-- **E-II-53(c), a supercritical table** (II.53(c), with I.31(a)). On a
productive skeleton preconditioned at `s`, for a proper, strictly positive,
supercritical law `P` (`ρ > 1`): the table `θ = log P` lies in the natural domain, its tree total
is the finishing probability `q_s < 1`, and it names `P` conditioned on finishing (I.31(a)'s
rows `P(p|R)·Π_S q_S^{c_p(S)}/q_R`), not `P`.

Reading: "supercritical" is `1 < realRadius (G.meanMatrix P)`; `q = G.extinctionVector P`; the
conditioned law is `G.extinctionDualRows P`; "names" as in `interior_natDomain_eq_safe`. By
`interior_natDomain_eq_safe`, `log P` lies in the interior exactly when the conditioned law is
subcritical; `shareLogits_mem_interior_natDomain_iff` reads this on the components of `P`. -/
theorem naturalDomain_shareLogits_of_one_lt_realRadius {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (hprod : G.Productive) (s : V) (hpre : G.IsPreconditioned s)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hsup : 1 < realRadius (G.meanMatrix P)) :
    G.shareLogits P ∈ natDomain s ∧
    treeTotal (G.shareLogits P) s = ENNReal.ofReal (G.extinctionVector P s) ∧
    G.extinctionVector P s < 1 ∧
    G.namedRows (expTable (G.shareLogits P)) = G.extinctionDualRows P ∧
    (∀ τ : G.Derivation s,
      logLinearLaw (G.shareLogits P) s τ = τ.prob (G.extinctionDualRows P)) ∧
    G.namedRows (expTable (G.shareLogits P)) ≠ P := by
  exact PricedGrammars.NaturalDomain.shareLogits_of_one_lt_realRadius G hprod s hpre P
    hPp hPpos hsup

/-- **E-II-53(c), when `log P` is interior** (II.53(c), the law a supercritical table names, with
I.31(a), I.50(b)). On a productive skeleton preconditioned at `s`, at a proper, strictly positive
law `P`: `log P` lies in the interior of `D_s` — it names a safe law — exactly when every component
whose rules finish with probability one is subcritical under `P`. So the law a supercritical `P`
names is on the boundary exactly when some component of `P` finishes with probability one and is not
subcritical, and on a one-rule grammar it is always in the interior.

Reading: the finishing probability is `G.extinctionVector P`, a component is
`Condensation.component G R` and its radius `componentRadius (G.meanMatrix P)` of it (`0` at a rule
on no cycle); "one-rule" is `Subsingleton V`, and "supercritical" is
`1 < realRadius (G.meanMatrix P)`. -/
theorem shareLogits_mem_interior_natDomain_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (hprod : G.Productive) (s : V) (hpre : G.IsPreconditioned s)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) :
    (G.shareLogits P ∈ interior (natDomain s) ↔
      ∀ R : V, (∀ T ∈ Condensation.component G R, G.extinctionVector P T = 1) →
        componentRadius (G.meanMatrix P) (Condensation.component G R) < 1) ∧
    (Subsingleton V → 1 < realRadius (G.meanMatrix P) →
      G.shareLogits P ∈ interior (natDomain s)) := by
  exact ⟨PricedGrammars.NaturalDomain.shareLogits_mem_interior_iff hprod hpre hPp hPpos,
    fun _ hsup => PricedGrammars.NaturalDomain.shareLogits_mem_interior_of_subsingleton hprod s hPp
      hPpos hsup⟩

/-- **E-II-53(c), a closed share vector is a face at `−∞`** (II.53(c), with I.24). On a
productive skeleton preconditioned at `s`, let `P` be the pricing
output of an admissible mask read from `s` (a closed share vector, read on its support skeleton).
Put `θ_t := log P` on the productions `P` uses and `t` on the masked ones. As `t → −∞`, `θ_t`
lies eventually in the interior of `D_s`, and the law it names from `s` tends to `P`, derivation
by derivation: the closed share vector is the limit of the domain at `θ = −∞` on the masked
productions.

Reading: `P` is `IsMaskPricingRows G s P` (proper and subcritical on `G`, the mask's pricing output
on the rules the start reaches in the support, zero on the masked productions there); "the
productions `P` uses" is `0 < P R p`; `θ_t` is written out as a function; the limit is pointwise
on `Der(s)` along `atBot`.
Widened: no productivity or preconditioning hypothesis — the statement holds at every skeleton for
proper subcritical rows, and `IsMaskPricingRows` carries those; on a skeleton where no such rows
exist the statement is empty, never false. -/
theorem naturalDomain_faceTable_limit {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (P : G.ProdFun) (hP : IsMaskPricingRows G s P) :
    (∀ᶠ t in atBot, (fun R p => if 0 < P R p then Real.log (P R p) else t : G.ProdFun) ∈
      interior (natDomain s)) ∧
    ∀ τ : G.Derivation s, Tendsto
      (fun t : ℝ => logLinearLaw (G := G) (fun R p => if 0 < P R p then Real.log (P R p) else t)
        s τ) atBot (𝓝 (τ.prob P)) := by
  exact PricedGrammars.NaturalDomain.faceTable_limit G s P
    (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP)

/-- **E-II-53(d), the line theorem** (II.53(d)). On a productive
skeleton preconditioned at `s`, let the line `θ₀ + t·v` meet the interior of `D_s` at `t = 0`.
The parameters `t` at which it lies in the interior form an open interval containing `0` — the
interior of the set of `t` at which it lies in `D_s` — at each of which it names a safe law; at an
end of that interval the line has left the domain (`Z_s = ∞`) or reached its boundary inside
`D_s`, where the named law is strictly positive and critical. (A line that never meets the
interior may lie wholly on the boundary: `witness_branchOrHalt_boundary_line`.)

Reading: "an open interval" is `IsOpen` and `Set.OrdConnected`; "an end" is a point of the
frontier of the parameter set (only finite ends exist as points); the named law as in
`interior_natDomain_eq_safe`. -/
theorem natDomain_line {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hprod : G.Productive) (s : V) (hpre : G.IsPreconditioned s)
    (θ₀ v : G.ProdFun) (h₀ : θ₀ ∈ interior (natDomain s)) :
    {t : ℝ | θ₀ + t • v ∈ interior (natDomain s)} =
        interior {t : ℝ | θ₀ + t • v ∈ natDomain s} ∧
    IsOpen {t : ℝ | θ₀ + t • v ∈ interior (natDomain s)} ∧
    Set.OrdConnected {t : ℝ | θ₀ + t • v ∈ interior (natDomain s)} ∧
    (0 : ℝ) ∈ {t : ℝ | θ₀ + t • v ∈ interior (natDomain s)} ∧
    (∀ t : ℝ, θ₀ + t • v ∈ interior (natDomain s) →
      IsSafeLaw G (G.namedRows (expTable (θ₀ + t • v)))) ∧
    ∀ t ∈ frontier {t : ℝ | θ₀ + t • v ∈ interior (natDomain s)},
      treeTotal (θ₀ + t • v) s = ⊤ ∨
      (θ₀ + t • v ∈ natDomain s ∧
        IsCriticalPositiveLaw G (G.namedRows (expTable (θ₀ + t • v)))) := by
  exact PricedGrammars.NaturalDomain.natDomain_line G hprod s hpre θ₀ v h₀

/-- **E-II-53(d), the slice form** (II.53(d)). On a productive
skeleton preconditioned at `s`, for a safe law `P` and a tree-additive vector statistic
`f(τ) = Σ_u f(p_u)` with `k` components: the tilt `exp⟨λ, f(τ)⟩·P(τ)` normalised is the law named
by the table `log P + ⟨λ, f⟩`; the `λ` at which that table lies in the interior of `D_s` form an
open convex set containing `0`, on which the tilt is safe; at a frontier point of that set the
total diverges or the named law is strictly positive and critical.

Reading: the statistic is `f : Fin k → G.ProdFun`, `f_i(τ) = τ.pathStat (f i)`; `⟨λ, f⟩` is
`Σ_i λ_i • f i`; the normalised tilt is written with its `tsum` (on the domain, where it is
finite); "an open interval of `λ`" is read, for vector `λ`, as an open convex set (on each line
through `0` an open interval).

Kept, though the proof does not read it: that the parameter lies in `D_s`, in the clause on the
named law. A log-linear law is a law on the natural domain only. -/
theorem natDomain_slice {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hprod : G.Productive) (s : V) (hpre : G.IsPreconditioned s)
    (P : G.ProdFun) (hP : IsSafeLaw G P) (k : ℕ) (f : Fin k → G.ProdFun) :
    IsOpen {l : Fin k → ℝ | G.shareLogits P + ∑ i, l i • f i ∈ interior (natDomain s)} ∧
    Convex ℝ {l : Fin k → ℝ | G.shareLogits P + ∑ i, l i • f i ∈ interior (natDomain s)} ∧
    (0 : Fin k → ℝ) ∈
      {l : Fin k → ℝ | G.shareLogits P + ∑ i, l i • f i ∈ interior (natDomain s)} ∧
    (∀ l : Fin k → ℝ, G.shareLogits P + ∑ i, l i • f i ∈ natDomain s →
      ∀ τ : G.Derivation s, logLinearLaw (G.shareLogits P + ∑ i, l i • f i) s τ =
        Real.exp (∑ i, l i * τ.pathStat (f i)) * τ.prob P /
          ∑' τ' : G.Derivation s, Real.exp (∑ i, l i * τ'.pathStat (f i)) * τ'.prob P) ∧
    (∀ l : Fin k → ℝ, G.shareLogits P + ∑ i, l i • f i ∈ interior (natDomain s) →
      IsSafeLaw G (G.namedRows (expTable (G.shareLogits P + ∑ i, l i • f i)))) ∧
    ∀ l ∈ frontier
        {l : Fin k → ℝ | G.shareLogits P + ∑ i, l i • f i ∈ interior (natDomain s)},
      treeTotal (G.shareLogits P + ∑ i, l i • f i) s = ⊤ ∨
      (G.shareLogits P + ∑ i, l i • f i ∈ natDomain s ∧
        IsCriticalPositiveLaw G
          (G.namedRows (expTable (G.shareLogits P + ∑ i, l i • f i)))) := by
  exact PricedGrammars.NaturalDomain.natDomain_slice G hprod s hpre P hP k f

/-- **E-II-53(d), instance: the geometric mixture** (II.53(d) with II.39).
On a productive skeleton preconditioned at `s`, for two safe laws `P`, `Q`: the geometric
mixture of order `α` is the line `α·log P + (1 − α)·log Q` — its two-law sum `Z^{(α)}` is the tree
total there, its law `μ_α` and its rows `Q_α` are the named law and the named rows there, at every
real `α` — and the segment `[0, 1]` (the one Hölder gives) lies in the interior of `D_s`.

Reading: `Z^{(α)} = G.twoLawPoweredSum P Q α`, `μ_α = geometricMixtureLaw G P Q α s`,
`Q_α = geometricMixtureRows G P Q α`; the library order weighs `P` by `α`, so the clause's
`θ_P + λ(θ_Q − θ_P)` is `α = 1 − λ`. At an `α` with `Z^{(α)}(s) = ∞` the table lies outside `D_s`
and names no law: both sides of the second identity read `0` there, as do both rows at every rule
whose sum is infinite. -/
theorem natDomain_geometricMixture {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hprod : G.Productive) (s : V) (hpre : G.IsPreconditioned s)
    (P Q : G.ProdFun) (hP : IsSafeLaw G P) (hQ : IsSafeLaw G Q) :
    (∀ α : ℝ, G.twoLawPoweredSum P Q α s =
      treeTotal (α • G.shareLogits P + (1 - α) • G.shareLogits Q) s) ∧
    (∀ α : ℝ, geometricMixtureLaw G P Q α s =
      logLinearLaw (α • G.shareLogits P + (1 - α) • G.shareLogits Q) s) ∧
    (∀ α : ℝ, geometricMixtureRows G P Q α =
      G.namedRows (expTable (α • G.shareLogits P + (1 - α) • G.shareLogits Q))) ∧
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      α • G.shareLogits P + (1 - α) • G.shareLogits Q ∈ interior (natDomain s) := by
  exact PricedGrammars.NaturalDomain.natDomain_geometricMixture G hprod s hpre P Q hP hQ

/-- **E-II-53(d), instance: the escort** (II.53(d) with II.38). On a
productive skeleton preconditioned at `s`, for a safe law `P`: the escort of order `β`
is the line `β·log P` through the origin — its powered sum `Y_β(s)` is the tree total there and its
rows `Q_β` are the named rows there, at every real `β`. When `Der(s)` is infinite the line lies in
the interior of `D_s` exactly beyond the critical order `β*` (II.38's discovery exponent), where
it leaves the interior; when `Der(s)` is finite every real order, negative included, lies in the
interior and its escort is safe (wider than II.38, which reads `β ≥ 0`).

Reading: `Y_β = G.poweredSum P β`, `Q_β = escortRows G P β`, `β* = G.discoveryExponent P s`;
"infinite" is `Infinite (G.Derivation s)`. At a rule whose powered sum is infinite both rows read
`0`: the identity of the rows has content where the sum is finite. -/
theorem natDomain_escort {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hprod : G.Productive) (s : V) (hpre : G.IsPreconditioned s)
    (P : G.ProdFun) (hP : IsSafeLaw G P) :
    (∀ β : ℝ, G.poweredSum P β s = treeTotal (β • G.shareLogits P) s) ∧
    (∀ β : ℝ, escortRows G P β = G.namedRows (expTable (β • G.shareLogits P))) ∧
    (Infinite (G.Derivation s) → ∀ β : ℝ,
      β • G.shareLogits P ∈ interior (natDomain s) ↔ G.discoveryExponent P s < β) ∧
    (Finite (G.Derivation s) → ∀ β : ℝ,
      β • G.shareLogits P ∈ interior (natDomain s) ∧ IsSafeLaw G (escortRows G P β)) := by
  exact PricedGrammars.NaturalDomain.natDomain_escort G hprod s hpre P hP

/-- **E-II-53(d), instance: the size tilt** (II.53(d) with I.29, I.30, I.38).
On every skeleton, for a strictly positive table `P` (a safe law among them; RECAST, described in
Chapter I's file, takes any such table) and `x > 0`: the size tilt at `x` is the line
`log P + (log x)·𝟙` — its size transform is the tree total there and its rows are the named rows
there — and the line lies in the interior of `D_s` exactly below the radius of convergence `x_P`:
`x_P` is the exit point.

Reading: the size transform is `BranchingGap.sizeTransform G P x s`, the size-tilt rows
`G.sizeTiltRows P x`, `x_P = G.sizeWall P s` (in `[0, ∞]`); `𝟙` is `(1 : G.ProdFun)`. At a rule
whose size transform is infinite both rows read `0`: the identity of the rows has content where the
transform is finite.
Widened: no productivity or preconditioning hypothesis, and `IsPositiveLaw`
in place of a safe law — the line identity and the exit point hold at every strictly positive table,
as RECAST needs them. -/
theorem natDomain_sizeTilt {V : Type*} [Fintype V] (G : Skeleton V)
    (s : V) (P : G.ProdFun) (hP : G.IsPositiveLaw P) :
    (∀ x : ℝ, 0 < x → BranchingGap.sizeTransform G P x s =
      treeTotal (G.shareLogits P + Real.log x • (1 : G.ProdFun)) s) ∧
    (∀ x : ℝ, 0 < x → G.sizeTiltRows P x =
      G.namedRows (expTable (G.shareLogits P + Real.log x • (1 : G.ProdFun)))) ∧
    ∀ x : ℝ, 0 < x →
      (G.shareLogits P + Real.log x • (1 : G.ProdFun) ∈ interior (natDomain s) ↔
        ENNReal.ofReal x < G.sizeWall P s) := by
  exact PricedGrammars.NaturalDomain.natDomain_sizeTilt G s P hP

/-- **E-II-53(d), instance: the maximum-entropy law** (II.53(d) with II.37).
At every admissible grammar, start `s` and positive charge `γ`: the maximum-entropy law at `θ` is
the line of tables `−θ·γ` through the counting table `0` — its census `Z^γ_θ(s)` is the tree total
there and its rows are the named rows there — and the line lies in the interior of `D_s` exactly
beyond the abscissa of convergence `θ_γ`: `θ_γ` is the exit point.

Reading: `Z^γ_θ = G.chargeCensus γ θ`, `Q_θ = G.maxEntropyRows γ θ`,
`θ_γ = G.chargeCensusWall γ s` (`EReal`). The clause writes the instance as `θ_P + λ·γ`; the library
law (II.37, II.D20) is the named law of `e^{−θγ}`, the line through the counting table in the
direction `−γ`, which is stated here; the tilt of a law `P` along `γ` is the slice form
`natDomain_slice` at `f = γ`. At a rule whose census is infinite both rows read `0`: the identity of
the rows has content where the census is finite. -/
theorem natDomain_maxEntropy {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) :
    (∀ θ : ℝ, G.chargeCensus γ θ s = treeTotal ((-θ) • γ) s) ∧
    (∀ θ : ℝ, G.maxEntropyRows γ θ = G.namedRows (expTable ((-θ) • γ))) ∧
    ∀ θ : ℝ, (-θ) • γ ∈ interior (natDomain s) ↔ G.chargeCensusWall γ s < (θ : EReal) := by
  exact PricedGrammars.NaturalDomain.natDomain_maxEntropy G s γ hadm

end NaturalDomain

/-- **W-II.53(e)** (the skeleton of the witness of E-II-53(e)): rules `true = A`, `false = B`,
`A → ⟨B⟩⟨B⟩⟨B⟩ | a`, `B → ⟨A⟩⟨A⟩⟨A⟩ | b` (production `true` the three references to the other
rule, `false` the terminal one). -/
def tripleSwap : Skeleton Bool where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p = true ∧ S = !R then 3 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The rows of W-II.53(e)**: `(a, 1 − a)` at `A` and `(b, 1 − b)` at `B`, listed as
(references, terminal). -/
noncomputable def tripleSwapRows (a b : ℝ) : tripleSwap.ProdFun :=
  fun (R : Bool) (p : Bool) =>
    if R = true then (if p = true then a else 1 - a) else (if p = true then b else 1 - b)

/-- **The rows `(a, 1 − a)` on "branch or halt"** (witness data of E-II-53; the library
`CriticalPair.branchOrHalt`, `S → ⟨S⟩⟨S⟩ | ε`, production `0` the branching one). -/
noncomputable def branchOrHaltRows (a : ℝ) : CriticalPair.branchOrHalt.ProdFun :=
  fun _ p => if (p : ℕ) = 0 then a else 1 - a

/-- **The gauge direction `(−1, +1)` on "branch or halt"** (witness data of E-II-53): `−1` on the
branching production, `+1` on the halting one. -/
noncomputable def branchOrHaltGaugeDirection : CriticalPair.branchOrHalt.ProdFun :=
  fun _ p => if (p : ℕ) = 0 then -1 else 1

section NaturalDomainWitnesses

open NaturalDomain

/-- **E-II-53(e), not convex row-wise** (II.53(e); a witness grammar). On `A → ⟨B⟩⟨B⟩⟨B⟩ |
a`, `B → ⟨A⟩⟨A⟩⟨A⟩ | b`, the rows `(0.9, 0.1)/(0.1, 0.9)`
and `(0.1, 0.9)/(0.9, 0.1)` are safe with radius `0.9`, while their row midpoint
`(0.5, 0.5)/(0.5, 0.5)` has radius `1.5`: the safe laws are not convex in probability coordinates.

Reading: the skeleton is `tripleSwap`, the rows `tripleSwapRows a b` (`a` at `A`, `b`
at `B`); "the row midpoint" is the pointwise average of the two row assignments; "radius" is
`realRadius` of the mean matrix. -/
theorem witness_tripleSwap_not_convex_rows :
    IsSafeLaw tripleSwap (tripleSwapRows (9 / 10) (1 / 10)) ∧
    realRadius (tripleSwap.meanMatrix (tripleSwapRows (9 / 10) (1 / 10))) = 9 / 10 ∧
    IsSafeLaw tripleSwap (tripleSwapRows (1 / 10) (9 / 10)) ∧
    realRadius (tripleSwap.meanMatrix (tripleSwapRows (1 / 10) (9 / 10))) = 9 / 10 ∧
    (1 / 2 : ℝ) • tripleSwapRows (9 / 10) (1 / 10) +
        (1 / 2 : ℝ) • tripleSwapRows (1 / 10) (9 / 10) =
      tripleSwapRows (1 / 2) (1 / 2) ∧
    realRadius (tripleSwap.meanMatrix (tripleSwapRows (1 / 2) (1 / 2))) = 3 / 2 ∧
    ¬ Convex ℝ {Q : tripleSwap.ProdFun | IsSafeLaw tripleSwap Q} := by
  exact PricedGrammars.NaturalDomainWitness.not_convex_rows_witness

/-- **E-II-53(e), a point of a segment is read through its named rows** (II.53(e) with II.39(d),
II.40; a witness grammar). On `s → ⟨s⟩ | e` with `P(stay) = 1/5` and
`Q(stay) = 4/5`, the midpoint `½ log P + ½ log Q` of the segment lies in the interior of `D_s`
and names the stay output `2/5`, while the row-wise mixture `(P + Q)/2` and the row-wise
renormalised table `e^θ(stay)/Σ_q e^θ(q)` both give `1/2`. And on this grammar the arithmetic
mixture `λP + (1 − λ)Q` of the derivation laws of two distinct safe laws, `0 < λ < 1`, is the law
named by no table of `D_s` (II.40(d)): the points of a segment in `θ` are named
laws, never row-wise or law-wise mixtures.

Reading: the skeleton is `stayGrammar` (the stay `true`, the exit `false`), the laws
`stayGrammarLaw (1/5)`, `stayGrammarLaw (4/5)` (the same pair as
`witness_stayGrammar_geometricMixture_ne_rowwise`); "names the law of no table" is: some derivation
tells the mixture and the named law apart.

Kept, though the proof does not read it: that `θ` lies in the natural domain. A log-linear law is a
law on the natural domain only. -/
theorem witness_stayGrammar_segment_namedRows :
    (1 / 2 : ℝ) • stayGrammar.shareLogits (stayGrammarLaw (1 / 5)) +
        (1 / 2 : ℝ) • stayGrammar.shareLogits (stayGrammarLaw (4 / 5)) ∈
      interior (natDomain (G := stayGrammar) ()) ∧
    stayGrammar.namedRows (expTable
        ((1 / 2 : ℝ) • stayGrammar.shareLogits (stayGrammarLaw (1 / 5)) +
          (1 / 2 : ℝ) • stayGrammar.shareLogits (stayGrammarLaw (4 / 5)))) () true = 2 / 5 ∧
    ((1 / 2 : ℝ) • stayGrammarLaw (1 / 5) + (1 / 2 : ℝ) • stayGrammarLaw (4 / 5)) () true =
      1 / 2 ∧
    expTable ((1 / 2 : ℝ) • stayGrammar.shareLogits (stayGrammarLaw (1 / 5)) +
          (1 / 2 : ℝ) • stayGrammar.shareLogits (stayGrammarLaw (4 / 5))) () true /
        ∑ b : Bool, expTable ((1 / 2 : ℝ) • stayGrammar.shareLogits (stayGrammarLaw (1 / 5)) +
          (1 / 2 : ℝ) • stayGrammar.shareLogits (stayGrammarLaw (4 / 5))) () b = 1 / 2 ∧
    ∀ P Q : stayGrammar.ProdFun, IsSafeLaw stayGrammar P → IsSafeLaw stayGrammar Q → P ≠ Q →
      ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ θ ∈ natDomain (G := stayGrammar) (),
        ∃ τ : stayGrammar.Derivation (),
          lam * τ.prob P + (1 - lam) * τ.prob Q ≠ logLinearLaw θ () τ := by
  exact PricedGrammars.NaturalDomainWitness.segment_namedRows_witness

open CriticalPair in
/-- **E-II-53(e), witness: the boundary inside the domain** (II.53(c), witness; a witness grammar).
On `S → ⟨S⟩⟨S⟩ | ε` from the safe rows `(1/4, 3/4)` along the size
line `log P + (log x)·𝟙`: the table is in `D_s` exactly for `x ≤ 2/√3` and in its interior exactly
for `x < 2/√3`; at `x = 2/√3` the tree total is `√3`, the named stay (branching) output is `1/2`,
and the named law is critical — a boundary point that belongs to `D_s`, on a branching grammar.

Reading: the skeleton is the library `CriticalPair.branchOrHalt` (production `0` the branching
one), the rows `branchOrHaltRows (1/4)`; "critical" is radius one of the named rows' mean matrix.
-/
theorem witness_branchOrHalt_boundary_in_natDomain :
    IsSafeLaw branchOrHalt (branchOrHaltRows (1 / 4)) ∧
    (∀ x : ℝ, 0 < x →
      (branchOrHalt.shareLogits (branchOrHaltRows (1 / 4)) +
          Real.log x • (1 : branchOrHalt.ProdFun) ∈ natDomain () ↔ x ≤ 2 / Real.sqrt 3) ∧
      (branchOrHalt.shareLogits (branchOrHaltRows (1 / 4)) +
          Real.log x • (1 : branchOrHalt.ProdFun) ∈ interior (natDomain ()) ↔
        x < 2 / Real.sqrt 3)) ∧
    treeTotal (branchOrHalt.shareLogits (branchOrHaltRows (1 / 4)) +
        Real.log (2 / Real.sqrt 3) • (1 : branchOrHalt.ProdFun)) () =
      ENNReal.ofReal (Real.sqrt 3) ∧
    branchOrHalt.namedRows (expTable (branchOrHalt.shareLogits (branchOrHaltRows (1 / 4)) +
        Real.log (2 / Real.sqrt 3) • (1 : branchOrHalt.ProdFun))) () 0 = 1 / 2 ∧
    realRadius (branchOrHalt.meanMatrix (branchOrHalt.namedRows
      (expTable (branchOrHalt.shareLogits (branchOrHaltRows (1 / 4)) +
        Real.log (2 / Real.sqrt 3) • (1 : branchOrHalt.ProdFun))))) = 1 := by
  exact PricedGrammars.NaturalDomainWitness.boundary_in_domain_witness

/-- **E-II-53(e), witness: the boundary outside the domain** (II.53(c), witness; a witness grammar).
On `s → ⟨s⟩ | e`: `Z(θ) = e^{θ_e}/(1 − e^{θ_stay})` when
`θ_stay < 0` and `Z = ∞` otherwise, so `D_s = {θ_stay < 0}`, which is open: its boundary
`θ_stay = 0`, where `Z → ∞`, contains no point of `D_s` (a linear grammar,
`natDomain_diff_interior_eq_critical`).

Reading: the skeleton is `stayGrammar` (the stay `true`, the exit `false`); "contains no point of
`D_s`" is `D_s ∩ frontier D_s = ∅`. -/
theorem witness_stayGrammar_boundary_outside_natDomain :
    (∀ θ : stayGrammar.ProdFun, treeTotal θ () =
      if θ () true < 0 then
        ENNReal.ofReal (Real.exp (θ () false) / (1 - Real.exp (θ () true)))
      else ⊤) ∧
    natDomain (G := stayGrammar) () = {θ | θ () true < 0} ∧
    natDomain (G := stayGrammar) () ∩ frontier (natDomain (G := stayGrammar) ()) = ∅ := by
  exact PricedGrammars.NaturalDomainWitness.boundary_outside_domain_witness

open CriticalPair in
/-- **E-II-53(e), witness: a whole line on the boundary** (II.53(d), witness; a witness grammar).
On `S → ⟨S⟩⟨S⟩ | ε` at the critical rows `(1/2, 1/2)`, along the gauge
direction `(−1, +1)`: every point of the line differs from `log P` by a rule potential, lies in
`D_s` but not in its interior, has tree total `e^t` (finite) and names the critical rows
`(1/2, 1/2)`: the line never meets the interior.

Reading: the skeleton is `CriticalPair.branchOrHalt`, the rows `branchOrHaltRows (1/2)`, the
direction `branchOrHaltGaugeDirection` (`−1` on the branching production). -/
theorem witness_branchOrHalt_boundary_line :
    IsCriticalPositiveLaw branchOrHalt (branchOrHaltRows (1 / 2)) ∧
    ∀ t : ℝ,
      DifferByPotential (branchOrHalt.shareLogits (branchOrHaltRows (1 / 2)))
        (branchOrHalt.shareLogits (branchOrHaltRows (1 / 2)) + t • branchOrHaltGaugeDirection) ∧
      branchOrHalt.shareLogits (branchOrHaltRows (1 / 2)) + t • branchOrHaltGaugeDirection ∈
        natDomain () \ interior (natDomain ()) ∧
      treeTotal (branchOrHalt.shareLogits (branchOrHaltRows (1 / 2)) +
        t • branchOrHaltGaugeDirection) () = ENNReal.ofReal (Real.exp t) ∧
      branchOrHalt.namedRows (expTable (branchOrHalt.shareLogits (branchOrHaltRows (1 / 2)) +
        t • branchOrHaltGaugeDirection)) = branchOrHaltRows (1 / 2) := by
  exact PricedGrammars.NaturalDomainWitness.boundary_line_witness

open CriticalPair ConditionedWitness in
/-- **E-II-53(e), witness: a supercritical table inside the domain** (II.53(c), witness; a witness
grammar). On `S → ⟨S⟩⟨S⟩ | ε` at the supercritical rows `(0.6, 0.4)`
(radius `6/5`): the table `log P` lies in the interior of `D_s`, its tree total is `2/3` (the
finishing probability), and it names the conditioned rows `(0.4, 0.6)`, not `P`.

Reading: the skeleton is `CriticalPair.branchOrHalt`, the law the library
`ConditionedWitness.importLaw` (`3/5` on the branching production). -/
theorem witness_branchOrHalt_supercritical_interior :
    branchOrHalt.IsProperLaw importLaw ∧ branchOrHalt.IsPositiveLaw importLaw ∧
    realRadius (branchOrHalt.meanMatrix importLaw) = 6 / 5 ∧
    branchOrHalt.shareLogits importLaw ∈ interior (natDomain ()) ∧
    treeTotal (branchOrHalt.shareLogits importLaw) () = ENNReal.ofReal (2 / 3) ∧
    branchOrHalt.namedRows (expTable (branchOrHalt.shareLogits importLaw)) () 0 = 2 / 5 ∧
    branchOrHalt.namedRows (expTable (branchOrHalt.shareLogits importLaw)) () 1 = 3 / 5 := by
  exact PricedGrammars.NaturalDomainWitness.supercritical_interior_witness

end NaturalDomainWitnesses

/-! ## O. Discovery for forgotten images (II.54)

Shared readings of this section (each statement's `Reading:` repeats the ones it uses). The law is
the derivation law `μ = G.derivationMeasure Q hQp s` of drawn rows `Q` (`IsDrawnRows`: a priced
grammar's output or a cut law's drawn rows, the standing convention) at any start `s`; the map is
any `φ : G.Derivation s → Y` into a type of images with measurable singletons (the derivations carry
the discrete measurable structure, so every `φ` is measurable); `P^φ = μ.map φ`. The image exponent
is the library `Occupancy.lawExponent` (the least `β ≥ 0` with `Σ_y P^φ(y)^β` finite), `β* =
G.discoveryExponent Q s`; `D_N` and `D^φ_N` are `Occupancy.distinctCount` of `N` draws
(`Occupancy.distinctCountUpto N` along a sequence of draws), `D^φ_N` of the draws mapped by `φ` or
of draws from `P^φ`; `ν^φ = StageClock.lawCountingFunction (μ.map φ)`, `ν = countingFunction`; "at
most `K` derivations of the support share an image" is the library `Occupancy.BoundedFibers φ μ K`.
The "countable set of images" is carried as `[Countable Y]` by the statements that read draws from
`P^φ`; the other statements hold at any image type. -/

/-- **E-II-54(a), the count** (II.54(a)). Run by run, the number of
distinct images among `N` draws is at most the number of distinct derivations among them:
`D^φ_N ≤ D_N`, for a batch of `N` draws and for the first `N` draws of a sequence.

Reading: the section's shared readings. Widened: the inequality holds for every sequence of draws
(not only almost surely), so no law, rows or hypothesis on `G` is read, and `Y` is any type. -/
theorem distinctCount_comp_le_distinctCount {V : Type*} [Fintype V] (G : Skeleton V) (s : V) {Y :
    Type*}
    (φ : G.Derivation s → Y) :
    (∀ (N : ℕ) (ω : Fin N → G.Derivation s),
      Occupancy.distinctCount (φ ∘ ω) ≤ Occupancy.distinctCount ω) ∧
    ∀ (N : ℕ) (ω : ℕ → G.Derivation s),
      Occupancy.distinctCountUpto N (φ ∘ ω) ≤ Occupancy.distinctCountUpto N ω := by
  exact ⟨fun N ω => Occupancy.distinctCount_comp_le φ ω,
    fun N ω => Occupancy.distinctCountUpto_comp_le φ N ω⟩

/-- **E-II-54(a), the exponent** (II.54(a)). At every priced law from `s` and every map `φ`
of the derivations to images, the image exponent is at most the discovery exponent:
`β^φ ≤ β*`; and merging derivations lowers the powered sum at every order `β ∈ (0, 1]`:
`Σ_y P^φ(y)^β ≤ Y_β(s)`.

Reading: the section's shared readings; `Y_β(s) = G.poweredSum Q β s`. The clause's "merging
derivations lowers every powered sum" is read at the orders `(0, 1]`, where it holds: above order
one merging raises a powered sum (`(a + b)^β ≥ a^β + b^β`), and at order `0` the Lean powered sum
of the image law counts massless images (`0^0 = 1`). Widened: `Y` need not be countable. -/
theorem lawExponent_map_le_discoveryExponent_poweredSum {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V)
    {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] (φ : G.Derivation s → Y) :
    Occupancy.lawExponent ((G.derivationMeasure Q hQp s).map φ) ≤ G.discoveryExponent Q s ∧
    ∀ β : ℝ, 0 < β → β ≤ 1 →
      ∑' y, (G.derivationMeasure Q hQp s).map φ {y} ^ β ≤ G.poweredSum Q β s := by
  exact ⟨ImageDiscovery.lawExponent_map_le_discoveryExponent hQ hQp s φ,
    fun β hβ0 hβ1 => ImageDiscovery.tsum_map_rpow_le_poweredSum hQ hQp s φ hβ0 hβ1⟩

/-- **E-II-54(b), the generic ceiling** (II.54(b); II.18(a) read at the image law). At every
priced law from `s`, every map `φ` to a countable set of images and every batch size `N`, the
image law is a probability measure and the expected number of distinct images among `N` draws
from it satisfies `𝔼[D^φ_N] ≤ N^β · Σ_y P^φ(y)^β` at every order `β ∈ [0, 1]`.

Reading: the section's shared readings; `𝔼[D^φ_N]` is the lower integral of the distinct count of
the first `N` draws of an i.i.d. sequence from `P^φ` (`Measure.infinitePi`, `prefixSample`), as in
`ae_tendsto_log_distinctCountUpto_discoveryExponent`; the bound is in `ℝ≥0∞`, so "at every `β` where
the sum is finite" is the bound at every `β` (trivial where the sum is `⊤`). The orders are read in
`[0, 1]`: above one the bound fails (one draw from the uniform law on two images: `1 ≤ 2^{1−β}` is
false for `β > 1`), so the clause's "every `β` where the sum is finite" is read there. The
probability-measure conjunct makes the bound non-vacuous. -/
theorem lintegral_distinctCount_map_le_rpow_tsum {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V)
    {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
    (φ : G.Derivation s → Y) :
    IsProbabilityMeasure ((G.derivationMeasure Q hQp s).map φ) ∧
    ∀ (N : ℕ) (β : ℝ), 0 ≤ β → β ≤ 1 →
      ∫⁻ ω, (Occupancy.distinctCount (Occupancy.prefixSample N ω) : ℝ≥0∞)
          ∂Measure.infinitePi (fun _ : ℕ => (G.derivationMeasure Q hQp s).map φ) ≤
        (N : ℝ≥0∞) ^ β * ∑' y, (G.derivationMeasure Q hQp s).map φ {y} ^ β := by
  exact ⟨ImageDiscovery.isProbabilityMeasure_map_derivationMeasure hQ hQp s φ,
    fun N β hβ0 hβ1 => ImageDiscovery.lintegral_distinctCount_map_le hQ hQp s φ N hβ0 hβ1⟩

/-- **E-II-54(b), the almost-sure upper exponent** (II.54(b); II.18(c)'s upper half read at the
image law). At every priced law from `s` and every map `φ` to a countable set of images,
almost surely along i.i.d. draws from the image law `limsup_N ln D^φ_N / ln N` is at most the
image exponent.

Reading: the section's shared readings; the draws are an i.i.d. sequence from `P^φ`
(`Measure.infinitePi`); the probability-measure conjunct makes the a.s. clause non-vacuous. -/
theorem ae_limsup_log_distinctCountUpto_map_le_lawExponent {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V)
    {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
    (φ : G.Derivation s → Y) :
    IsProbabilityMeasure ((G.derivationMeasure Q hQp s).map φ) ∧
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => (G.derivationMeasure Q hQp s).map φ),
      limsup (fun N : ℕ => Real.log (Occupancy.distinctCountUpto N ω) / Real.log N) atTop ≤
        Occupancy.lawExponent ((G.derivationMeasure Q hQp s).map φ) := by
  exact ⟨ImageDiscovery.isProbabilityMeasure_map_derivationMeasure hQ hQp s φ,
    ImageDiscovery.ae_limsup_log_distinctCountUpto_map_le hQ hQp s φ⟩

/-- **E-II-54(c), the exponent at bounded fibres** (II.54(c)). At every priced law from `s`
and every map `φ` under which at most `K` derivations of the support share an image, the image
exponent equals the discovery exponent: `β^φ = β*`.

Reading: the section's shared readings; the support is the derivations of positive mass
(`Occupancy.BoundedFibers φ μ K`). Widened: `Y` need not be countable. -/
theorem lawExponent_map_eq_discoveryExponent {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V)
    {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] (φ : G.Derivation s → Y)
    (K : ℕ) (hK : Occupancy.BoundedFibers φ (G.derivationMeasure Q hQp s) K) :
    Occupancy.lawExponent ((G.derivationMeasure Q hQp s).map φ) = G.discoveryExponent Q s := by
  exact ImageDiscovery.lawExponent_map_eq_discoveryExponent hQ hQp s φ hK

/-- **E-II-54(c), the count at bounded fibres** (II.54(c)). At every priced law from `s` and
every map `φ` under which at most `K` derivations of the support share an image, almost surely
along i.i.d. draws from the law, at every `N` the distinct images lie between `D_N/K` and `D_N`:
`D_N / K ≤ D^φ_N ≤ D_N`.

Reading: the section's shared readings; `D^φ_N` is the distinct count of the first `N` draws
mapped by `φ`; "almost surely" because a draw of mass zero (outside the support) may share its
image with `K` others; the probability-measure conjunct makes the a.s. clause non-vacuous.
Widened: `Y` is any set. -/
theorem ae_distinctCountUpto_comp_bounds_of_fiber {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V)
    {Y : Type*} (φ : G.Derivation s → Y)
    (K : ℕ) (hK : Occupancy.BoundedFibers φ (G.derivationMeasure Q hQp s) K) :
    IsProbabilityMeasure (G.derivationMeasure Q hQp s) ∧
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s), ∀ N : ℕ,
      Occupancy.distinctCountUpto N ω / K ≤ Occupancy.distinctCountUpto N (φ ∘ ω) ∧
        Occupancy.distinctCountUpto N (φ ∘ ω) ≤ Occupancy.distinctCountUpto N ω := by
  exact ⟨BatchCollision.isProbabilityMeasure_derivationMeasure hQ hQp s,
    ImageDiscovery.ae_distinctCountUpto_comp_bounds hQ hQp s φ hK⟩

/-- **E-II-54(c), the counting function at bounded fibres** (II.54(c)). At every priced law
from `s` and every map `φ` under which at most `K` derivations of the support share an image, the
image counting function lies between `ν(x)/K` and `ν(Kx)` at every horizon `x > 0`:
`ν(x)/K ≤ ν^φ(x) ≤ ν(Kx)`.

Reading: the section's shared readings; the horizons are `x > 0` (at `x ≤ 0` every image and every
derivation passes the threshold, and the library's counts read `0` where there are infinitely many),
as in `ae_tendsto_log_distinctCountUpto_discoveryExponent`. Widened: `Y` need not be countable. -/
theorem countingFunction_map_bounds {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V)
    {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] (φ : G.Derivation s → Y)
    (K : ℕ) (hK : Occupancy.BoundedFibers φ (G.derivationMeasure Q hQp s) K) :
    ∀ x : ℝ, 0 < x →
      (G.countingFunction Q s x : ℝ) / K ≤
          StageClock.lawCountingFunction ((G.derivationMeasure Q hQp s).map φ) x ∧
        StageClock.lawCountingFunction ((G.derivationMeasure Q hQp s).map φ) x ≤
          G.countingFunction Q s (K * x) := by
  exact fun x hx => ImageDiscovery.countingFunction_map_bounds hQ hQp s φ hK hx

/-- **E-II-54(c), the limits at bounded fibres** (II.54(c)). At every priced law from `s` and every
map `φ` to a
countable set of images under which at most `K` derivations of the support share an image:
`lim sup_{x→∞} ln ν^φ(x)/ln x = β*` and `lim inf_{x→∞} ln ν^φ(x)/ln x ≥ β*`, so
`ln ν^φ(x)/ln x → β*`; and almost surely along i.i.d. draws from the image law
`lim sup_N ln D^φ_N/ln N = β*` and `ln D^φ_N/ln N → β*`.

Reading: the section's shared readings; the real `limsup`, `liminf` are over `x : ℝ → ∞`, as in
`limsup_log_countingFunction_eq_discoveryExponent`; the draws are an i.i.d. sequence from `P^φ`
(`Measure.infinitePi`); the probability-measure conjunct makes the a.s. clauses non-vacuous. At
unbounded fibres the limits hold where few derivations of large probability share an image
(`discovery_limits_map_of_multiplicity`) and can fail otherwise:
`witness_slopeGapGrammar_image_no_discovery_limit`. -/
theorem discovery_limits_map {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hprod : G.Productive) (Q : G.ProdFun) (hQ : IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) (s : V)
    {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
    (φ : G.Derivation s → Y) (K : ℕ)
    (hK : Occupancy.BoundedFibers φ (G.derivationMeasure Q hQp s) K) :
    IsProbabilityMeasure ((G.derivationMeasure Q hQp s).map φ) ∧
    limsup (fun x : ℝ => Real.log
        (StageClock.lawCountingFunction ((G.derivationMeasure Q hQp s).map φ) x) / Real.log x)
      atTop = G.discoveryExponent Q s ∧
    G.discoveryExponent Q s ≤
      liminf (fun x : ℝ => Real.log
        (StageClock.lawCountingFunction ((G.derivationMeasure Q hQp s).map φ) x) / Real.log x)
        atTop ∧
    Tendsto (fun x : ℝ => Real.log
        (StageClock.lawCountingFunction ((G.derivationMeasure Q hQp s).map φ) x) / Real.log x)
      atTop (𝓝 (G.discoveryExponent Q s)) ∧
    (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => (G.derivationMeasure Q hQp s).map φ),
      limsup (fun N : ℕ => Real.log (Occupancy.distinctCountUpto N ω) / Real.log N) atTop =
        G.discoveryExponent Q s) ∧
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => (G.derivationMeasure Q hQp s).map φ),
      Tendsto (fun N : ℕ => Real.log (Occupancy.distinctCountUpto N ω) / Real.log N) atTop
        (𝓝 (G.discoveryExponent Q s)) := by
  exact ImageDiscovery.discovery_limits_map hprod hQ hQp s φ hK

/-- **E-II-54(f), the exponent where few derivations share an image** (II.54(f)). At drawn rows
that are proper, from `s`, and for every map `φ`: let `K(x)` be the largest number of derivations of
probability at least `1/x` that share an image. If `ln K(x)/ln x → 0` as `x → ∞`, the image exponent
is the discovery exponent, `β^φ = β*`.

Reading: `K(x)` is `Occupancy.heavyFiberCard φ μ x`; a bounded `K` is
`lawExponent_map_eq_discoveryExponent`. Neither a productive skeleton nor a countable set of images
is assumed. -/
theorem lawExponent_map_eq_discoveryExponent_of_multiplicity {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V)
    (Q : G.ProdFun) {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (hQ : IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) (φ : G.Derivation s → Y)
    (hK : Tendsto (fun x => Real.log (Occupancy.heavyFiberCard φ (G.derivationMeasure Q hQp s) x) /
      Real.log x) atTop (𝓝 0)) :
    Occupancy.lawExponent ((G.derivationMeasure Q hQp s).map φ) = G.discoveryExponent Q s := by
  exact ImageDiscovery.lawExponent_map_eq_discoveryExponent_of_multiplicity hQ hQp s φ hK

/-- **E-II-54(f), the limits where few derivations share an image** (II.54(f)). On a productive
skeleton, at drawn rows that are proper, from `s`, and for every map `φ` to a countable set of
images with `ln K(x)/ln x → 0` (`K(x)` as in
`lawExponent_map_eq_discoveryExponent_of_multiplicity`): `ln ν^φ(x)/ln x → β*`, and almost surely
along independent draws from the image law `ln D^φ_N/ln N → β*`.

Reading: as in `discovery_limits_map`, whose bounded fibres are the case of a bounded `K`; the
probability-measure conjunct makes the a.s. clause non-vacuous. The hypothesis is not automatic:
`witness_slopeGapGrammar_image_no_discovery_limit`. -/
theorem discovery_limits_map_of_multiplicity {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V)
    (Q : G.ProdFun) {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (hprod : G.Productive)
    (hQ : IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) [Countable Y]
    (φ : G.Derivation s → Y)
    (hK : Tendsto (fun x => Real.log (Occupancy.heavyFiberCard φ (G.derivationMeasure Q hQp s) x) /
      Real.log x) atTop (𝓝 0)) :
    IsProbabilityMeasure ((G.derivationMeasure Q hQp s).map φ) ∧
    Tendsto (fun x : ℝ => Real.log
        (StageClock.lawCountingFunction ((G.derivationMeasure Q hQp s).map φ) x) / Real.log x)
      atTop (𝓝 (G.discoveryExponent Q s)) ∧
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => (G.derivationMeasure Q hQp s).map φ),
      Tendsto (fun N : ℕ => Real.log (Occupancy.distinctCountUpto N ω) / Real.log N) atTop
        (𝓝 (G.discoveryExponent Q s)) := by
  exact ImageDiscovery.discovery_limits_map_of_multiplicity hprod hQ hQp s φ hK

/-- **E-II-54(f), a bound size by size** (II.54(f)). At drawn rows that are proper, from `s`, and
for every map `φ`: if for every `ε > 0` some `C` has at most `C e^{ε n}` derivations of size `n` and
positive probability sharing an image, at every `n` and every image, then `β^φ = β*`; and on a
productive skeleton with a countable set of images the two limits of
`discovery_limits_map_of_multiplicity` hold.

Reading: the size is the number of nodes; `C` may depend on `ε`, not on `n` or the image. -/
theorem discovery_map_of_subexponential_nodeCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V)
    (Q : G.ProdFun) {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (hQ : IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) (φ : G.Derivation s → Y)
    (hcard : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n y,
      ({τ : G.Derivation s | φ τ = y ∧ DerivationLaw.nodeCount τ = n ∧ 0 < τ.prob Q}.encard : ℝ≥0∞)
        ≤
        ENNReal.ofReal (C * Real.exp (ε * n))) :
    Occupancy.lawExponent ((G.derivationMeasure Q hQp s).map φ) = G.discoveryExponent Q s ∧
    (G.Productive → Countable Y →
      Tendsto (fun x : ℝ => Real.log
          (StageClock.lawCountingFunction ((G.derivationMeasure Q hQp s).map φ) x) / Real.log x)
        atTop (𝓝 (G.discoveryExponent Q s)) ∧
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => (G.derivationMeasure Q hQp s).map φ),
        Tendsto (fun N : ℕ => Real.log (Occupancy.distinctCountUpto N ω) / Real.log N) atTop
          (𝓝 (G.discoveryExponent Q s))) := by
  exact ImageDiscovery.discovery_map_of_subexponential_nodeCount hQ hQp s φ hcard

/-- **E-II-54(f), polynomially many derivations of a size** (II.54(f)). The conclusions of
`discovery_map_of_subexponential_nodeCount` when at most `C (n + 1)^d` derivations of size `n` and
positive probability share an image, at every `n` and every image.

Reading: as there; `C` and `d` are natural numbers. -/
theorem discovery_map_of_polynomial_nodeCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V)
    (Q : G.ProdFun) {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (hQ : IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) (φ : G.Derivation s → Y)
    (C d : ℕ) (hcard : ∀ n y,
      {τ : G.Derivation s | φ τ = y ∧ DerivationLaw.nodeCount τ = n ∧ 0 < τ.prob Q}.encard ≤
        ((C * (n + 1) ^ d : ℕ) : ℕ∞)) :
    Occupancy.lawExponent ((G.derivationMeasure Q hQp s).map φ) = G.discoveryExponent Q s ∧
    (G.Productive → Countable Y →
      Tendsto (fun x : ℝ => Real.log
          (StageClock.lawCountingFunction ((G.derivationMeasure Q hQp s).map φ) x) / Real.log x)
        atTop (𝓝 (G.discoveryExponent Q s)) ∧
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => (G.derivationMeasure Q hQp s).map φ),
        Tendsto (fun N : ℕ => Real.log (Occupancy.distinctCountUpto N ω) / Real.log N) atTop
          (𝓝 (G.discoveryExponent Q s))) := by
  exact ImageDiscovery.discovery_map_of_polynomial_nodeCount hQ hQp s φ C d hcard

/-- **E-II-54(f), words with few parses** (II.54(f)). At drawn rows that are proper, from `s`,
and at every body assignment: if for every `ε > 0` some `C` has at most `C e^{ε |w|}` parses of
positive probability for every word `w`, the string exponent (the image exponent of the yield map)
is the discovery exponent `β*`; and on a productive skeleton with countably many tokens the counting
exponent of the string law tends to `β*` and, almost surely along independent draws from it,
`ln D_N/ln N → β*` for the number `D_N` of distinct words.

Reading: the parses of `w` from `s` are `β.stringObs s w`; `|w|` is the length of the word.
`List T` carries any measurable structure with measurable singletons. -/
theorem discovery_map_yield_of_subexponential_parses {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V)
    (Q : G.ProdFun) {T : Type*} [MeasurableSpace (List T)] [MeasurableSingletonClass (List T)]
    (hQ : IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) (β : G.BodyAssignment T)
    (hcard : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ w,
      ((β.stringObs s w ∩ {τ | 0 < τ.prob Q}).encard : ℝ≥0∞) ≤
        ENNReal.ofReal (C * Real.exp (ε * w.length))) :
    Occupancy.lawExponent ((G.derivationMeasure Q hQp s).map (β.yield (R := s))) =
      G.discoveryExponent Q s ∧
    (G.Productive → Countable T →
      Tendsto (fun x : ℝ => Real.log (StageClock.lawCountingFunction
          ((G.derivationMeasure Q hQp s).map (β.yield (R := s))) x) / Real.log x)
        atTop (𝓝 (G.discoveryExponent Q s)) ∧
      ∀ᵐ ω ∂Measure.infinitePi
          (fun _ : ℕ => (G.derivationMeasure Q hQp s).map (β.yield (R := s))),
        Tendsto (fun N : ℕ => Real.log (Occupancy.distinctCountUpto N ω) / Real.log N) atTop
          (𝓝 (G.discoveryExponent Q s))) := by
  exact BodyAssignment.discovery_map_yield_of_subexponential_parses hQ hQp s β hcard

/-- **E-II-54(f), words with polynomially many parses** (II.54(f)). The conclusions of
`discovery_map_yield_of_subexponential_parses` when every word `w` has at most `C (|w| + 1)^d`
parses from `s`.

Reading: `β.parseCount s w` counts the parses of `w` from `s`, in `ℕ∞`. No bound of the size of a
derivation by the length of its word is assumed. -/
theorem discovery_map_yield_of_polynomial_parseCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V)
    (Q : G.ProdFun) {T : Type*} [MeasurableSpace (List T)] [MeasurableSingletonClass (List T)]
    (hQ : IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) (β : G.BodyAssignment T)
    (C d : ℕ) (hcard : ∀ w, β.parseCount s w ≤ ((C * (w.length + 1) ^ d : ℕ) : ℕ∞)) :
    Occupancy.lawExponent ((G.derivationMeasure Q hQp s).map (β.yield (R := s))) =
      G.discoveryExponent Q s ∧
    (G.Productive → Countable T →
      Tendsto (fun x : ℝ => Real.log (StageClock.lawCountingFunction
          ((G.derivationMeasure Q hQp s).map (β.yield (R := s))) x) / Real.log x)
        atTop (𝓝 (G.discoveryExponent Q s)) ∧
      ∀ᵐ ω ∂Measure.infinitePi
          (fun _ : ℕ => (G.derivationMeasure Q hQp s).map (β.yield (R := s))),
        Tendsto (fun N : ℕ => Real.log (Occupancy.distinctCountUpto N ω) / Real.log N) atTop
          (𝓝 (G.discoveryExponent Q s))) := by
  exact BodyAssignment.discovery_map_yield_of_polynomial_parseCount hQ hQp s β C d hcard

/-- **E-II-54(d), size-keeping maps** (II.54(d)). At every priced law from `s` and every map `φ`
that keeps the size (the image of a derivation has the derivation's node count as its size), the
image pressure is at most the derivation pressure at every order up to one and at least it at every
order beyond: `𝒫^φ(β) ≤ 𝒫(β)` for `β ∈ [0, 1]` (at `β = 0`, for `φ` onto) and `𝒫^φ(β) ≥ 𝒫(β)` for
`β ≥ 1`.

Reading: the section's shared readings; the image pressure is the library
`Occupancy.lawPressure (μ.map φ) size β` (the growth rate of the size strata
`Σ_{size y = n} P^φ(y)^β`, in `EReal`, `0^0 = 1`), `𝒫 = G.pressure Q s`; "keeps the size" is the
library `Skeleton.IsSizeKeeping φ size`. The orders are `β ≥ 0` (II.D8). At order `0` the image
strata count every image of size `n`, massless ones included (`0^0 = 1`), so the upper bound at
`β = 0` is read for a map onto its images (the clause's "a map onto a countable set of images");
at `β ∈ (0, 1]` it holds for every map. Widened: `Y` need not be countable, and `φ` need not be
onto except at order `0`. -/
theorem lawPressure_map_le_pressure_of_le_one {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V)
    {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] (φ : G.Derivation s → Y)
    (size : Y → ℕ) (hφ : IsSizeKeeping φ size) :
    (∀ β : ℝ, 0 ≤ β → β ≤ 1 → (0 < β ∨ Function.Surjective φ) →
      Occupancy.lawPressure ((G.derivationMeasure Q hQp s).map φ) size β ≤
        G.pressure Q s β) ∧
    ∀ β : ℝ, 1 ≤ β →
      G.pressure Q s β ≤ Occupancy.lawPressure ((G.derivationMeasure Q hQp s).map φ) size β := by
  exact ⟨fun _ hβ0 hβ1 hβ => lawPressure_map_le_pressure G Q hQ hQp s φ size hφ hβ0 hβ1 hβ,
    fun _ hβ => pressure_le_lawPressure_map G Q hQ hQp s φ size hφ hβ⟩

/-- **E-II-54, witness** (II.54, witness of strictness in (a); W-II.18′ read with bodies).
On `A → a⟨A⟩ | b⟨A⟩ | e` at the unit charge and shares `(9/8, 9/8, 3/4)` (outputs
`(1/4, 1/4, 1/2)`), read with both stays yielding the same word `a⟨A⟩` and the exit yielding `e`:
the discovery exponent is `β* = 1/2` while the string exponent (the image exponent of the yield
map) is `0`, so the inequality of `lawExponent_map_le_discoveryExponent_poweredSum` can be strict.

Reading: the skeleton is the library `SlopeGapWitness.skeleton` (productions `0`, `1` the stays,
`2` the exit), the W-II.18′ skeleton of `witness_discoveryRatioJumpGrammar_not_exists_limit`; the
bodies are given by their words (`β.body 0` and `β.body 1` read `a A`, `β.body 2` reads `e`) over
any token type `T` and tokens `a`, `e` (equal or not); the existence of such an assignment and of
the priced grammar are the first conjuncts. `List T` carries any measurable structure with
measurable singletons (Mathlib puts none on lists). -/
theorem witness_slopeGapGrammar_string_exponent_gap {T : Type*} [MeasurableSpace (List T)]
    [MeasurableSingletonClass (List T)]
    (a e : T) :
    (∃ P : SlopeGapWitness.skeleton.PricedGrammar,
      P.charge = SlopeGapWitness.skeleton.unitCharge ∧
        P.shares = fun _ p => if p.val ≤ 1 then 9 / 8 else 3 / 4) ∧
    (∃ β : SlopeGapWitness.skeleton.BodyAssignment T,
      (β.body (R := ()) 0).word = [.token a, .ref ()] ∧
        (β.body (R := ()) 1).word = [.token a, .ref ()] ∧
        (β.body (R := ()) 2).word = [.token e]) ∧
    ∀ P : SlopeGapWitness.skeleton.PricedGrammar,
      P.charge = SlopeGapWitness.skeleton.unitCharge →
      (P.shares = fun _ p => if p.val ≤ 1 then 9 / 8 else 3 / 4) →
      ∀ β : SlopeGapWitness.skeleton.BodyAssignment T,
        (β.body (R := ()) 0).word = [.token a, .ref ()] →
        (β.body (R := ()) 1).word = [.token a, .ref ()] →
        (β.body (R := ()) 2).word = [.token e] →
        P.discoveryExponent () = 1 / 2 ∧
          Occupancy.lawExponent ((P.derivationMeasure ()).map (β.yield (R := ()))) = 0 := by
  exact StringExponentGap.string_exponent_gap_witness a e

/-- **E-II-54(c), witness: no limit at unbounded fibres** (II.54(c)). On W-II.18′'s grammar
`A → a⟨A⟩ | b⟨A⟩ | e` at the unit charge and shares `(9/8, 9/8, 3/4)` (outputs
`(1/4, 1/4, 1/2)`), let `φ` keep every derivation whose number of stays is a factorial and send
every other derivation to the one without stays. The image exponent equals the discovery exponent,
`β^φ = β* = 1/2`, and neither limit exists: `ln ν^φ(x)/ln x` has lower limit `0` and upper limit
`1/2`, and almost surely along i.i.d. draws from the image law `ln D^φ_N/ln N` has lower limit `0`
and upper limit `1/2`.

Reading: the skeleton is the library `SlopeGapWitness.skeleton`; `φ` is
`ImageOscillation.sparseImage`, which reads the number of stays as the number of nodes less one
(second conjunct); images are derivations; the existence of the priced grammar is the first
conjunct; the limits are the real `liminf` and `limsup`, as in `discovery_limits_map`; the
probability-measure conjunct makes the a.s. clause non-vacuous. -/
theorem witness_slopeGapGrammar_image_no_discovery_limit :
    (∃ P : SlopeGapWitness.skeleton.PricedGrammar,
      P.charge = SlopeGapWitness.skeleton.unitCharge ∧
        P.shares = fun _ p => if p.val ≤ 1 then 9 / 8 else 3 / 4) ∧
    (∀ τ : SlopeGapWitness.skeleton.Derivation (),
      ((∃ k : ℕ, DerivationLaw.nodeCount τ = k.factorial + 1) →
        ImageOscillation.sparseImage τ = τ) ∧
      ((¬ ∃ k : ℕ, DerivationLaw.nodeCount τ = k.factorial + 1) →
        ImageOscillation.sparseImage τ = DiscoveryRatioJump.word [])) ∧
    ∀ P : SlopeGapWitness.skeleton.PricedGrammar,
      P.charge = SlopeGapWitness.skeleton.unitCharge →
      (P.shares = fun _ p => if p.val ≤ 1 then 9 / 8 else 3 / 4) →
      P.discoveryExponent () = 1 / 2 ∧
      Occupancy.lawExponent ((P.derivationMeasure ()).map ImageOscillation.sparseImage) = 1 / 2 ∧
      liminf (fun x : ℝ => Real.log (StageClock.lawCountingFunction
        ((P.derivationMeasure ()).map ImageOscillation.sparseImage) x) / Real.log x) atTop = 0 ∧
      limsup (fun x : ℝ => Real.log (StageClock.lawCountingFunction
        ((P.derivationMeasure ()).map ImageOscillation.sparseImage) x) / Real.log x) atTop =
          1 / 2 ∧
      IsProbabilityMeasure ((P.derivationMeasure ()).map ImageOscillation.sparseImage) ∧
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ =>
          (P.derivationMeasure ()).map ImageOscillation.sparseImage),
        liminf (fun N : ℕ => Real.log (Occupancy.distinctCountUpto N ω) / Real.log N) atTop = 0 ∧
        limsup (fun N : ℕ => Real.log (Occupancy.distinctCountUpto N ω) / Real.log N) atTop =
          1 / 2 := by
  exact ⟨ImageOscillation.image_oscillation_witness.1,
    fun _ => ⟨fun h => ImageOscillation.sparseImage_of_factorial h,
      fun h => ImageOscillation.sparseImage_of_not_factorial h⟩,
    ImageOscillation.image_oscillation_witness.2⟩

/-- **E-II-54, witness: one token** (II.54, witness: over a one-token alphabet every string
exponent is `0`). At every priced law from `s` and every body assignment over a one-token
alphabet, the string exponent (the image exponent of the yield map) is `0`.

Reading: the section's shared readings; "a one-token alphabet" is the token type `Unit`; `List
Unit` carries any measurable structure with measurable singletons (Mathlib puts none on lists). -/
theorem lawExponent_map_yield_eq_zero_of_unit {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V)
    [MeasurableSpace (List Unit)] [MeasurableSingletonClass (List Unit)]
    (β : G.BodyAssignment Unit) :
    Occupancy.lawExponent ((G.derivationMeasure Q hQp s).map (β.yield (R := s))) = 0 := by
  exact BodyAssignment.lawExponent_map_yield_eq_zero_of_unit hQ hQp s β

/-! ### Beyond the safe laws; the bottleneck bounds (II.57–II.60)

Readings shared by this section. A *proper law* `Q` is any proper row assignment (`G.IsProperLaw Q`,
strictly positive `G.IsPositiveLaw Q`), safe or not; `M_Q = G.meanMatrix Q`, `ρ(M_Q) = (G.meanMatrix
Q).realRadius`, `d^γ_Q = G.chargePerNode γ Q`; at a safe law `P` (the local `IsSafeLaw G P`),
`Γ̄^γ_P = G.expectedCharge γ P`, `Γ̄^γ_P(·) = G.prodChargeAtExpected γ P` and `χ_γ^{-1}(P) =
G.chartInv γ P` (I.D11, I.D12). The share scale `ms_R(m)` is `G.shareScale m R`; `Γ̄^{γ,𝔰}_Q` and
`Γ̄^{γ,𝔰}_Q(·)` are `G.discountedExpectedCharge γ Q σ` and `G.prodChargeAtDiscounted γ Q σ`, and `m′
= (χ^𝔰_γ)^{-1}(Q)` is `G.shareScaleReadOff γ σ Q` (I.D22, I.D23; the variable `σ` is the share scale
`𝔰`); `G^thin`, `Q^thin_𝔰` and the charge of `G^thin` are `G.thinned`, `G.thinnedLaw Q σ`,
`G.thinnedProdFun γ` (I.D24); `Q^sb_C` is `G.sizeBiasedLaw Q C` (I.D25). Masses of derivations under
a law that need not finish are sums over the derivations (finite trees) of `τ.prob Q` in `[0, ∞]`,
never `G.derivationMeasure` (the zero measure off subcriticality): only finite derivations are read.
The finishing probabilities `q` and the conditioned law `Q_fin` are `G.extinctionVector Q` and
`G.extinctionDualRows Q` (I.31(a)); the size tilt of `P` at `x` (I.D18) and the recast law `ℙ^Q_x`
(I.38) are `G.sizeTiltRows P x`, the radius of convergence `x_P` is `G.sizeWall P s`, the normaliser
`Z^x_R` is `BranchingGap.sizeTransform G P x R`, the expected size `n̄_Q(x)` is
`G.sizeTiltExpectedSize Q x s`; "at `x_P`" reads a real `xP` with `G.sizeWall P s = ENNReal.ofReal
xP` (as `sizeTiltRows_not_safe_at_sizeWall`). The objects of II.D8 at a proper law are the
library's, defined at every row assignment: `S^{Q,R}_n(β) = G.strataSum Q R n β`, `𝒫_Q = G.pressure
Q s` (`EReal`), its real reading `G.realPressure Q s`, `β*_Q = G.discoveryExponent Q s`, `h_−(Q) =
G.leftTangentIntercept Q s`, `h(β) = G.tangentIntercept Q s β`, `b = G.censusGrowth Q s`, `r =
−𝒫(1)`. The divergences of II.D14 with any proper second law are `VisitKL.treeDivergence G s P Q`
and `VisitKL.rowKL G P Q R` (first law first), `v^P_s` is `LawVisitation.visits P s`. The bottleneck
charges `bt_γ(R)`, `bt_γ(p)` are `G.bottleneckCharge γ R`, `G.prodBottleneckCharge γ p` (`EReal`;
real on a productive skeleton, `Skeleton.exists_bottleneckCharge_eq_coe`) and `N_G =
G.shallowNodeBound` (II.D26). The pricing output and the from-zero solve at a charge `γ` and shares
`m` are `G.chart γ m` and `G.chargedLfp γ m` (at a priced grammar `P.output`, `P.solvedCharge`); the
maximum-entropy law `Q_θ` at the charge `a` is `G.maxEntropyRows a θ` and "cheapest" is
`G.IsCheapestProduction a R p` (II.D20).

Grammar hypotheses: the grammar of II.57–II.60 is admissible; each statement carries the hypotheses
it reads (`hprod : G.Productive`, `hpre : G.IsPreconditioned s`) and names in a `Widened:` line
those it does not. The recast and conditioned laws are named laws, compared with the law `Q` they
come from. -/

/-- **The discounted charge-pointed mass** (a definition local to this file, built from library
objects; II.57): a derivation `τ` from `R` with one node `u` marked has mass
`Q(τ)·γ(p_u)·σ^{−depth(u)}` in `[0, ∞]`, the root at depth `0` and `γ(p_u) = 0` at a node that
applies no production. At `σ = 1` it is the charge-pointed mass of II.51(a). JUNK VALUE: at `σ = 0`,
`0` at every node below the root. -/
noncomputable abbrev discountedPointedMass {V : Type*} [Fintype V] (G : Skeleton V)
    (Q γ : G.ProdFun) (σ : ℝ) {R : V} (τ : G.Derivation R) (u : DerivationNodes.Node τ) :
    ℝ≥0∞ :=
  ENNReal.ofReal (τ.prob Q) * u.prod.elim 0 (fun e => ENNReal.ofReal (γ e.1 e.2)) *
    ENNReal.ofReal (σ⁻¹ ^ u.depth)

/-- **The shares of a law at a target's expected charges** (a definition local to this file, built
from library objects; II.58(a), I.43(a) at `y = Γ̄^γ_P`):
`m^{Q|P}_p = n_R·Q(p|R)·Γ̄^γ_P(p)/Γ̄^γ_P(R)`. JUNK VALUES: those of `Skeleton.expectedCharge` (`0`
where its series diverges), and `0` at a rule where `Γ̄^γ_P(R)` reads `0`. -/
noncomputable abbrev sharesAtTargetCharges {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (γ Q P : G.ProdFun) : G.ProdFun :=
  fun R p => (G.n R : ℝ) * Q R p * G.prodChargeAtExpected γ P R p / G.expectedCharge γ P R

/-- **E-II-57(a), the discounted total** (II.57(a), first sentence). Let `Q` be a proper strictly
positive law on an admissible grammar, `γ` a charge and `𝔰 > ρ(M_Q)`. If `ρ(M_Q) ≤ 1`, give a
derivation `τ` from `R` with one node `u` marked the mass `Q(τ)·γ(p_u)·𝔰^{−depth(u)}` (the root at
depth `0`): the total is `𝔰·Γ̄^{γ,𝔰}_Q(R)`.

Reading: see the section head; the mass is `discountedPointedMass G Q γ σ τ u`, summed over the
derivations from `R` and their nodes; "a charge" is a charge positive on every production.

Widened: preconditioning is not read; the identity holds at every rule `R`. -/
theorem tsum_discountedPointedMass {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hprod : G.Productive) (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hcrit : (G.meanMatrix Q).realRadius ≤ 1) (σ : ℝ) (hσ : (G.meanMatrix Q).realRadius < σ)
    (R : V) :
    ∑' τ : G.Derivation R, ∑' u : DerivationNodes.Node τ, discountedPointedMass G Q γ σ τ u =
      ENNReal.ofReal (σ * G.discountedExpectedCharge γ Q σ R) := by
  exact Skeleton.tsum_discountedPointedMass G hprod γ hγ Q hQ hQpos hcrit σ hσ R

open scoped Classical in
/-- **E-II-57(a), the root choice at a share scale** (II.57(a), second sentence). In the setting
of `tsum_discountedPointedMass` (`ρ(M_Q) ≤ 1`, `𝔰 > ρ(M_Q)`): the discounted charge-pointed
derivations from `R` whose root applies `p` have mass `Q(p|R)·Γ̄^{γ,𝔰}_Q(p)`, and under the
normalised mass the root applies `p` with probability `m′_p/n_R`: the share at share scale `𝔰` is
the root choice of a unit of charge drawn from the accumulated charge discounted by generation. At
`𝔰 = 1` it is II.51(a) (`rootApplies_chargePointed`; the read-off at share scale one is the chart's,
`Skeleton.shareScaleReadOff_one`).

Reading: "the root applies `p`" is `∃ ch, τ = Derivation.node p ch`, as in
`rootApplies_chargePointed`; masses as in `tsum_discountedPointedMass`; the quotient is in `[0, ∞]`;
`m′ = G.shareScaleReadOff γ σ Q`.

Widened: preconditioning is not read. -/
theorem tsum_discountedPointedMass_rootApplies {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (hprod : G.Productive) (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hcrit : (G.meanMatrix Q).realRadius ≤ 1) (σ : ℝ) (hσ : (G.meanMatrix Q).realRadius < σ)
    (R : V) (p : G.Production R) :
    ∑' τ : G.Derivation R, ∑' u : DerivationNodes.Node τ,
        (if ∃ ch, τ = Derivation.node p ch then discountedPointedMass G Q γ σ τ u else 0) =
      ENNReal.ofReal (Q R p * G.prodChargeAtDiscounted γ Q σ R p) ∧
    (∑' τ : G.Derivation R, ∑' u : DerivationNodes.Node τ,
        (if ∃ ch, τ = Derivation.node p ch then discountedPointedMass G Q γ σ τ u else 0)) /
      (∑' τ : G.Derivation R, ∑' u : DerivationNodes.Node τ, discountedPointedMass G Q γ σ τ u) =
      ENNReal.ofReal (G.shareScaleReadOff γ σ Q R p / (G.n R : ℝ)) := by
  exact Skeleton.tsum_discountedPointedMass_rootApplies G hprod γ hγ Q hQ hQpos hcrit σ hσ
    R p

open scoped Classical in
/-- **E-II-57(b), every law through the thinned grammar** (II.57(b)). For every proper strictly
positive `Q` and every `𝔰 > max(1, ρ(M_Q))`, `m′_p/n_R` is the probability that the root of a
charge-pointed derivation of the thinned law `Q^thin_𝔰` (II.51(a) on `G^thin`, at its charge read
through forgetting the thinning) applies a production over `p`, that is a production `(p, A)`.
Only finite derivations are read.

Reading: the charge-pointed mass on `G^thin` is `discountedPointedMass` at `σ = 1` (no discount)
for the rows `G.thinnedLaw Q σ` and the charge `G.thinnedProdFun γ`; "applies a production over
`p`" is `∃ A ch, τ = Derivation.node ⟨p, A⟩ ch`; the quotient is in `[0, ∞]`. The thinned skeleton
lives over `V : Type` (`Skeleton.ChildRef`), which every finite rule set has a copy in.

Widened: productivity of `G` is not read (`G^thin` is productive on every
`G`: every `(p, ∅)` is terminal); preconditioning is not read. -/
theorem thinned_chargePointed_rootApplies {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (σ : ℝ) (hσ1 : 1 < σ)
    (hσ : (G.meanMatrix Q).realRadius < σ) (R : V) (p : G.Production R) :
    (∑' τ : G.thinned.Derivation R, ∑' u : DerivationNodes.Node τ,
        (if ∃ (A : Finset (G.ChildRef p)) (ch : _),
            τ = Derivation.node (⟨p, A⟩ : G.thinned.Production R) ch then
          discountedPointedMass G.thinned (G.thinnedLaw Q σ) (G.thinnedProdFun γ) 1 τ u
        else 0)) /
      (∑' τ : G.thinned.Derivation R, ∑' u : DerivationNodes.Node τ,
        discountedPointedMass G.thinned (G.thinnedLaw Q σ) (G.thinnedProdFun γ) 1 τ u) =
      ENNReal.ofReal (G.shareScaleReadOff γ σ Q R p / (G.n R : ℝ)) := by
  exact Skeleton.thinned_chargePointed_rootApplies G γ hγ Q hQ hQpos σ hσ1 hσ R p

/-- **E-II-57(c), the end at infinity** (II.57(c), first half). As `𝔰 → ∞` the root choice
`m′_p/n_R` tends to `Q(p|R)γ(p)/d^γ_Q(R)`, the charge paid at the root.

Reading: the root choice is `m′_p/n_R` (`tsum_discountedPointedMass_rootApplies`,
`thinned_chargePointed_rootApplies`); `𝔰 → ∞` is `atTop` in `σ` (eventually `σ > ρ(M_Q)`);
`d^γ_Q(R) = G.chargePerNode γ Q R`.

Widened: strict positivity of `Q`, productivity and preconditioning are not read.
-/
theorem tendsto_shareScaleReadOff_div_n_atTop {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (R : V) (p : G.Production R) :
    Tendsto (fun σ : ℝ => G.shareScaleReadOff γ σ Q R p / (G.n R : ℝ)) atTop
      (𝓝 (Q R p * γ R p / G.chargePerNode γ Q R)) := by
  exact Skeleton.tendsto_shareScaleReadOff_div_n_atTop G γ hγ Q hQ R p

/-- **E-II-57(c), the end at the spectral radius** (II.57(c), second half). As `𝔰 ↓ ρ(M_Q)`, at a
rule of a component of spectral radius `ρ(M_Q)`, the root choice `m′_p/n_R` tends to the
size-biased production law `Q^sb_C(p|R)` (I.44(e)(ii)).

Reading: the component is a cyclic component `C ∈ Condensation.cycComponents G` (the size-biased
law is defined there, I.D25) with `Matrix.componentRadius (M_Q) C = ρ(M_Q)` (then `ρ(M_Q) > 0`,
`Skeleton.componentRadius_meanMatrix_pos`); `𝔰 ↓ ρ(M_Q)` is `𝓝[>] ρ(M_Q)`.

Widened: productivity and preconditioning are not read. -/
theorem tendsto_shareScaleReadOff_div_n_sizeBiasedLaw {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (C : Finset V)
    (hC : C ∈ Condensation.cycComponents G)
    (hρ : (G.meanMatrix Q).componentRadius C = (G.meanMatrix Q).realRadius)
    (R : V) (hR : R ∈ C) (p : G.Production R) :
    Tendsto (fun σ : ℝ => G.shareScaleReadOff γ σ Q R p / (G.n R : ℝ))
      (𝓝[>] (G.meanMatrix Q).realRadius) (𝓝 (G.sizeBiasedLaw Q C R p)) := by
  exact Skeleton.tendsto_shareScaleReadOff_div_n_sizeBiasedLaw G γ hγ Q hQ hQpos C hC hρ R
    hR
      p

/-- **E-II-58(a), the move and the excess** (II.58(a)). Let `γ` be a charge, `Q` a proper strictly
positive law and `P` a safe target. The shares of `Q` at the target's expected charges,
`m^{Q|P}_p := n_R Q(p|R) Γ̄_P(p)/Γ̄_P(R)`, are unnormalised shares pricing `Q` with fixed point
`Γ̄_P` (I.43(a) at `y = Γ̄_P`); the target's shares are
`χ_γ^{-1}(P)_p = n_R P(p|R) Γ̄_P(p)/Γ̄_P(R)`; the move per production is
`m^{Q|P}_p − χ_γ^{-1}(P)_p = n_R (Q − P)(p|R) Γ̄_P(p)/Γ̄_P(R)`; the excess per rule
`exc_R := ms_R(m^{Q|P}) − 1` is `Σ_p (Q − P)(p|R) Γ̄_P(p)/Γ̄_P(R)` and satisfies
`exc ⊙ Γ̄_P = (M_Q − M_P) Γ̄_P + (d^γ_Q − d^γ_P)`.

Reading: `m^{Q|P} = sharesAtTargetCharges G γ Q P`; "pricing `Q` with fixed point `Γ̄_P`" is
`G.chart γ m^{Q|P} = Q` with `G.chargedLfp γ m^{Q|P} = Γ̄_P`; the target's shares are
`G.chartInv γ P` (its definition, `Skeleton.chartInv_apply`).

Widened: `P` is every safe law, not only the two named targets — the conditioned
law `Q_fin` (I.31(a), when it is subcritical) and the recast law at `x < x_Q` (I.38(a)) are safe;
productivity and preconditioning are not read (a safe law on a skeleton forces every rule
productive). -/
theorem lawFamily_target {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (P : G.ProdFun) (hP : IsSafeLaw G P) :
    G.IsUnnormalizedShares (sharesAtTargetCharges G γ Q P) ∧
    G.chargedLfp γ (sharesAtTargetCharges G γ Q P) = G.expectedCharge γ P ∧
    G.chart γ (sharesAtTargetCharges G γ Q P) = Q ∧
    (∀ (R : V) (p : G.Production R),
      sharesAtTargetCharges G γ Q P R p - G.chartInv γ P R p =
        (G.n R : ℝ) * (Q R p - P R p) * G.prodChargeAtExpected γ P R p /
          G.expectedCharge γ P R) ∧
    (∀ R : V, G.shareScale (sharesAtTargetCharges G γ Q P) R - 1 =
      ∑ p : G.Production R,
        (Q R p - P R p) * G.prodChargeAtExpected γ P R p / G.expectedCharge γ P R) ∧
    ∀ R : V,
      (G.shareScale (sharesAtTargetCharges G γ Q P) R - 1) * G.expectedCharge γ P R =
        ((G.meanMatrix Q - G.meanMatrix P) *ᵥ G.expectedCharge γ P) R +
          (G.chargePerNode γ Q R - G.chargePerNode γ P R) := by
  exact Skeleton.lawFamily_target G γ hγ Q hQ hQpos P hP.1 hP.2.2

/-- **E-II-58(a), one rule at the unit charge** (II.58(a), "at the unit charge on a one-rule
grammar `exc = ρ(M_Q) − ρ(M_P)`"). On a one-rule grammar, at the unit charge, the excess of the
shares of a proper law `Q` at a safe target `P`'s expected charges is the difference of the
spectral radii.

Reading: a one-rule grammar is `[Unique V]`; the unit charge is `G.unitCharge`; the excess as in
`lawFamily_target`.

Widened: `P` is every safe law (`lawFamily_target`), `Q` every proper law (strict
positivity is not read). -/
theorem lawFamily_target_oneRule {V : Type*} [Fintype V] [DecidableEq V] [Unique V] (G : Skeleton V)
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (P : G.ProdFun)
    (hP : IsSafeLaw G P) (R : V) :
    G.shareScale (sharesAtTargetCharges G G.unitCharge Q P) R - 1 =
      (G.meanMatrix Q).realRadius - (G.meanMatrix P).realRadius := by
  exact Skeleton.lawFamily_target_oneRule G Q hQ P hP.1 hP.2.2 R

/-- **E-II-58(a), a safe law read against itself** (II.58(a), last sentence). At a safe `Q` read
against itself — the recast law at `L` its own expected size, `x(L) = 1` (I.38(d)) — the target is
`Q`, every move is zero and every excess is zero.

Reading: the recast law at `x = 1` is `G.sizeTiltRows Q 1` (I.38(d)'s exact case, `x(L) = 1` at
`L = n̄_Q(1)`); "every move is zero" is `m^{Q|P} = χ_γ^{-1}(P)`; "every excess is zero" is
`ms_R(m^{Q|P}) = 1` at every rule.

Widened: productivity and preconditioning are not read. -/
theorem lawFamily_target_self {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun)
    (hQ : IsSafeLaw G Q) :
    G.sizeTiltRows Q 1 = Q ∧
    sharesAtTargetCharges G γ Q (G.sizeTiltRows Q 1) = G.chartInv γ (G.sizeTiltRows Q 1) ∧
    ∀ R : V, G.shareScale (sharesAtTargetCharges G γ Q (G.sizeTiltRows Q 1)) R = 1 := by
  exact Skeleton.lawFamily_target_self G γ hγ Q hQ.1 hQ.2.1 hQ.2.2

/-- **E-II-58(b), the divergence ledger** (II.58(b), first sentence). At a safe target `P` and a
proper strictly positive law `Q`: `KL_s(P ‖ Q)` (II.D14) equals `Σ_R v^P_s(R)·KL_R(P ‖ Q)`, finite,
every term nonnegative (II.43(b) at the statistic `ln(P(p|R)/Q(p|R))` under the safe `P`).

Reading: `v^P_s` is `LawVisitation.visits P s`, finite (first conjunct) and read through
`ENNReal.toReal`; "finite" is the summability of the derivation sum; "every term nonnegative" is
`KL_R(P ‖ Q) ≥ 0` at every rule (the visitation factor is nonnegative).

Widened: `P` is every safe law (`lawFamily_target`); no grammar hypothesis is
read. -/
theorem treeDivergence_eq_sum_visits_rowKL_of_safe {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (P : G.ProdFun) (hP : IsSafeLaw G P) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (s : V) :
    (∀ R : V, LawVisitation.visits P s R ≠ ⊤) ∧
    Summable (fun τ : G.Derivation s =>
      τ.prob P * (Real.log (τ.prob P) - Real.log (τ.prob Q))) ∧
    VisitKL.treeDivergence G s P Q =
      ∑ R : V, (LawVisitation.visits P s R).toReal * VisitKL.rowKL G P Q R ∧
    ∀ R : V, 0 ≤ VisitKL.rowKL G P Q R := by
  exact ⟨(LawVisitation.treeDivergence_eq_sum_visits_rowKL hP.1 hP.2.2 hQpos s).1,
    (LawVisitation.treeDivergence_eq_sum_visits_rowKL hP.1 hP.2.2 hQpos s).2.1,
    (LawVisitation.treeDivergence_eq_sum_visits_rowKL hP.1 hP.2.2 hQpos s).2.2.2,
    DivergenceRigidity.rowKL_nonneg hP.1 hQ hQpos⟩

/-- **E-II-58(b), the ledger at the recast law** (II.58(b), "at the recast law at `x` it is
`n̄_Q(x) ln x − ln Z^x_s`, I.38(f)'s closest-law total"). For `0 < x < x_Q`, the derivation
divergence of the recast law `ℙ^Q_x` from `Q` is `n̄_Q(x) ln x − ln Z^x_s`.

Reading: see the section head; `n̄_Q(x)` is finite below the radius of convergence (first conjunct)
and read through `ENNReal.toReal`, as is `Z^x_s`; the summability conjunct makes the divergence
junk-free. At a size target `L` the law is the one at `x = x(L)`, and every `x(L)` is such an `x`
(I.38(c)).

Widened: `Q` is every strictly positive row assignment (properness is not read:
the identity reads only `Q(τ)` on the derivations from `s`); preconditioning is not read (a
productive skeleton). -/
theorem treeDivergence_sizeTiltRows {V : Type*} [Fintype V] (G : Skeleton V)
    (hprod : G.Productive) (Q : G.ProdFun) (hQpos : G.IsPositiveLaw Q) (s : V) (x : ℝ)
    (hx : 0 < x) (hxQ : ENNReal.ofReal x < G.sizeWall Q s) :
    G.sizeTiltExpectedSize Q x s ≠ ⊤ ∧
    Summable (fun τ : G.Derivation s => τ.prob (G.sizeTiltRows Q x) *
      (Real.log (τ.prob (G.sizeTiltRows Q x)) - Real.log (τ.prob Q))) ∧
    VisitKL.treeDivergence G s (G.sizeTiltRows Q x) Q =
      (G.sizeTiltExpectedSize Q x s).toReal * Real.log x -
        Real.log (BranchingGap.sizeTransform G Q x s).toReal := by
  exact Skeleton.treeDivergence_sizeTiltRows G hprod Q hQpos s x hx hxQ

/-- **E-II-58(b), the ledger at the conditioned law** (II.58(b), "at `Q_fin` it is `−ln q_s`"). For
a proper law `Q` with `0 < q_s`, the derivation divergence of the conditioned law `Q_fin` from `Q`
is `−ln q_s`.

Reading: see the section head; the summability conjunct makes the divergence junk-free.

Widened: neither `q_s < 1` nor the subcriticality of `Q_fin` nor strict
positivity of `Q` is read (`Q_fin(τ) = Q(τ)/q_s` on every derivation from `s`,
`prob_extinctionDualRows`). -/
theorem treeDivergence_extinctionDualRows {V : Type*} [Fintype V] (G : Skeleton V)
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (s : V) (hq : 0 < G.extinctionVector Q s) :
    Summable (fun τ : G.Derivation s => τ.prob (G.extinctionDualRows Q) *
      (Real.log (τ.prob (G.extinctionDualRows Q)) - Real.log (τ.prob Q))) ∧
    VisitKL.treeDivergence G s (G.extinctionDualRows Q) Q = -Real.log (G.extinctionVector Q s) := by
  exact Skeleton.treeDivergence_extinctionDualRows G Q hQ s hq

open CriticalPair in
/-- **E-II-58(c)(i), witness: the recast law** (II.58(c)(i); a witness grammar). On
`S → ⟨S⟩⟨S⟩ | ε` at the unit charge, at `Q = (1/2, 1/2)` against the recast law at `x = 4/5`, rows
`(1/5, 4/5)`, `Γ̄_P = 5/3`: `m^{Q|P} = (13/5, 3/5)` against `χ^{-1}(P) = (26/25, 24/25)`,
`exc = 3/5 = 1 − 2/5`, ledger `(5/3)·KL_S = (5/3) ln(4/5) + ln 2`.

Reading: the skeleton is the library `CriticalPair.branchOrHalt` (production `0` the branching
one), the rows `branchOrHaltRows a` (`(a, 1 − a)`, listed (stay, exit)); `4/5` lies below the
radius of convergence of `Q` (first conjunct) and the recast law there has the rows `(1/5, 4/5)`
(second conjunct); `1 − 2/5` is `ρ(M_Q) − ρ(M_P)`. -/
theorem witness_branchOrHalt_recast_target_shares :
    ENNReal.ofReal (4 / 5) < branchOrHalt.sizeWall (branchOrHaltRows (1 / 2)) () ∧
    branchOrHalt.sizeTiltRows (branchOrHaltRows (1 / 2)) (4 / 5) = branchOrHaltRows (1 / 5) ∧
    branchOrHalt.expectedCharge branchOrHalt.unitCharge (branchOrHaltRows (1 / 5)) () =
      5 / 3 ∧
    (∀ p : branchOrHalt.Production (),
      sharesAtTargetCharges branchOrHalt branchOrHalt.unitCharge (branchOrHaltRows (1 / 2))
          (branchOrHaltRows (1 / 5)) () p = if (p : ℕ) = 0 then 13 / 5 else 3 / 5) ∧
    (∀ p : branchOrHalt.Production (),
      branchOrHalt.chartInv branchOrHalt.unitCharge (branchOrHaltRows (1 / 5)) () p =
        if (p : ℕ) = 0 then 26 / 25 else 24 / 25) ∧
    branchOrHalt.shareScale (sharesAtTargetCharges branchOrHalt branchOrHalt.unitCharge
        (branchOrHaltRows (1 / 2)) (branchOrHaltRows (1 / 5))) () - 1 = 3 / 5 ∧
    (branchOrHalt.meanMatrix (branchOrHaltRows (1 / 2))).realRadius -
        (branchOrHalt.meanMatrix (branchOrHaltRows (1 / 5))).realRadius = 3 / 5 ∧
    VisitKL.treeDivergence branchOrHalt () (branchOrHaltRows (1 / 5))
        (branchOrHaltRows (1 / 2)) = 5 / 3 * Real.log (4 / 5) + Real.log 2 := by
  exact TargetChargeSharesWitness.recast_witness

open CriticalPair in
/-- **E-II-58(c)(ii), witness: the conditioned law** (II.58(c)(ii); a witness grammar). On
`S → ⟨S⟩⟨S⟩ | ε` at the unit charge, at `Q = (0.6, 0.4)` against `Q_fin = (0.4, 0.6)`,
`Γ̄_P = 5`: `m^{Q|P} = (66/25, 4/25)` against `(44/25, 6/25)`, `exc = 2/5 = 1.2 − 0.8`, ledger
`ln(3/2) = −ln q_s`.

Reading: as `witness_branchOrHalt_recast_target_shares`; `q_s = 2/3` (first conjunct), `Q_fin` is
the library `extinctionDualRows` (second conjunct); `1.2 − 0.8` is `ρ(M_Q) − ρ(M_P)`. -/
theorem witness_branchOrHalt_conditioned_target_shares :
    branchOrHalt.extinctionVector (branchOrHaltRows (3 / 5)) () = 2 / 3 ∧
    branchOrHalt.extinctionDualRows (branchOrHaltRows (3 / 5)) = branchOrHaltRows (2 / 5) ∧
    branchOrHalt.expectedCharge branchOrHalt.unitCharge (branchOrHaltRows (2 / 5)) () = 5 ∧
    (∀ p : branchOrHalt.Production (),
      sharesAtTargetCharges branchOrHalt branchOrHalt.unitCharge (branchOrHaltRows (3 / 5))
          (branchOrHaltRows (2 / 5)) () p = if (p : ℕ) = 0 then 66 / 25 else 4 / 25) ∧
    (∀ p : branchOrHalt.Production (),
      branchOrHalt.chartInv branchOrHalt.unitCharge (branchOrHaltRows (2 / 5)) () p =
        if (p : ℕ) = 0 then 44 / 25 else 6 / 25) ∧
    branchOrHalt.shareScale (sharesAtTargetCharges branchOrHalt branchOrHalt.unitCharge
        (branchOrHaltRows (3 / 5)) (branchOrHaltRows (2 / 5))) () - 1 = 2 / 5 ∧
    (branchOrHalt.meanMatrix (branchOrHaltRows (3 / 5))).realRadius -
        (branchOrHalt.meanMatrix (branchOrHaltRows (2 / 5))).realRadius = 2 / 5 ∧
    VisitKL.treeDivergence branchOrHalt () (branchOrHaltRows (2 / 5))
        (branchOrHaltRows (3 / 5)) = Real.log (3 / 2) := by
  exact TargetChargeSharesWitness.conditioned_witness

/-- **E-II-59(a), the pressure of a critical law** (II.59(a)). If `Q` is strictly positive and
critical (`ρ(M_Q) = 1`) on an admissible grammar, then `𝒫_Q(1) = 0`, `β*_Q = 1`, and `𝒫_Q(β)` is at
least a positive multiple of `1 − β` on `[0, 1]`; so `h_−(Q) > 0`.

Reading: see the section head; "strictly positive and critical" is the local
`IsCriticalPositiveLaw G Q` (proper, strictly positive, `ρ(M_Q) = 1`); the lower bound is read in
`EReal` (junk-free). -/
theorem pressure_of_realRadius_eq_one {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hprod : G.Productive) (s : V) (hpre : G.IsPreconditioned s)
    (Q : G.ProdFun) (hQ : IsCriticalPositiveLaw G Q) :
    G.pressure Q s 1 = 0 ∧ G.discoveryExponent Q s = 1 ∧
    (∃ c : ℝ, 0 < c ∧
      ∀ β ∈ Set.Icc (0 : ℝ) 1, ((c * (1 - β) : ℝ) : EReal) ≤ G.pressure Q s β) ∧
    0 < G.leftTangentIntercept Q s := by
  exact Skeleton.pressure_of_realRadius_eq_one hprod hpre hQ.1 hQ.2.1 hQ.2.2

/-- **E-II-59(b), the size tilt adds a linear term** (II.59(b), first and last clauses). For a law
`P` and its size tilt `P^{(x)}` (I.D18; `x < x_P`, and `x = x_P` when `Z^{x_P}_s < ∞`):
`𝒫_{P^{(x)}}(β) = 𝒫_P(β) + β ln x` at every order, and `h_−` is the same for `P` and the tilt.

Reading: see the section head; "`x < x_P`, or `x = x_P` with `Z^{x_P}_s < ∞`" is the disjunction
`hxP` on the real `x > 0`; the identity is in `EReal`.

Widened: `P` is every strictly positive row assignment — neither properness,
subcriticality, preconditioning nor infinitely many derivations from `s` is read (with finitely
many, both pressures are `⊥` and the junk-free identity still holds). -/
theorem pressure_and_leftTangentIntercept_sizeTiltRows {V : Type*} [Fintype V] (G : Skeleton V)
    (hprod : G.Productive) (s : V) (P : G.ProdFun) (hPpos : G.IsPositiveLaw P) (x : ℝ)
    (hx : 0 < x)
    (hxP : ENNReal.ofReal x < G.sizeWall P s ∨
      (ENNReal.ofReal x = G.sizeWall P s ∧ BranchingGap.sizeTransform G P x s ≠ ⊤)) :
    (∀ β : ℝ,
      G.pressure (G.sizeTiltRows P x) s β = G.pressure P s β + ((β * Real.log x : ℝ) : EReal)) ∧
    G.leftTangentIntercept (G.sizeTiltRows P x) s = G.leftTangentIntercept P s := by
  exact Skeleton.pressure_and_leftTangentIntercept_sizeTiltRows hprod s hPpos hx hxP

/-- **E-II-59(b), the tilt at the radius of convergence** (II.59(b), second clause). At
`x = x_P` with `Z^{x_P}_s < ∞`: `𝒫_P(1) = −ln x_P`, and `𝒫_{P^{(x_P)}}(β) = 𝒫_P(β) − β 𝒫_P(1)`.

Reading: see the section head; `x_P` is the real `xP` with `G.sizeWall P s = ENNReal.ofReal xP`
(a finite radius: `Der(s)` is infinite, I.D18); `𝒫_P(1)` is read through `realPressure`.

Widened: `P` is every strictly positive row assignment; the first conjunct does
not read `Z^{x_P}_s < ∞`; preconditioning is not read. -/
theorem realPressure_one_and_pressure_sizeTiltRows_wall {V : Type*} [Fintype V] (G : Skeleton V)
    (hprod : G.Productive) (s : V) (P : G.ProdFun) (hPpos : G.IsPositiveLaw P) (xP : ℝ)
    (hW : G.sizeWall P s = ENNReal.ofReal xP) (hZ : BranchingGap.sizeTransform G P xP s ≠ ⊤) :
    G.realPressure P s 1 = -Real.log xP ∧
    ∀ β : ℝ, G.pressure (G.sizeTiltRows P xP) s β =
      G.pressure P s β - ((β * G.realPressure P s 1 : ℝ) : EReal) := by
  exact Skeleton.realPressure_one_and_pressure_sizeTiltRows_wall hprod s hPpos hW hZ

/-- **E-II-59(c)(i), non-degeneracy by the branch at the radius** (II.59(c)(i)). Let `P` be safe
with infinitely many derivations from `s`. If `Z^{x_P}_s < ∞`, then `h_−(P) > 0` with no curvature
hypothesis, and II.20(b)'s bound `β* ≥ h_−/(h_− + r)` holds with a positive `h_−` whenever `b > 0`.

Reading: see the section head; `Z^{x_P}_s < ∞` reads the real `xP`; "infinitely many derivations
from `s`" is carried by `x_P` finite (I.D18: `x_P = ∞` exactly when `Der(s)` is finite);
`r = −𝒫(1)` is `-G.realPressure P s 1`, as in `discoveryExponent_bounds_of_tangentIntercept`. -/
theorem leftTangentIntercept_pos_of_sizeTransform_wall_ne_top {V : Type*} [Fintype V] [DecidableEq
    V] (G : Skeleton V)
    (hprod : G.Productive) (s : V) (hpre : G.IsPreconditioned s)
    (P : G.ProdFun) (hP : IsSafeLaw G P) (xP : ℝ) (hW : G.sizeWall P s = ENNReal.ofReal xP)
    (hZ : BranchingGap.sizeTransform G P xP s ≠ ⊤) :
    0 < G.leftTangentIntercept P s ∧
    (0 < G.censusGrowth P s →
      G.leftTangentIntercept P s / (G.leftTangentIntercept P s + -G.realPressure P s 1) ≤
        G.discoveryExponent P s) := by
  exact Skeleton.leftTangentIntercept_pos_of_sizeTransform_wall_ne_top hprod hpre hP.1
    hP.2.1 hP.2.2 hW hZ

/-- **E-II-59(c)(ii), the component that diverges first is linear** (II.59(c)(ii), the parenthesis).
Let `P` be safe and `x_P` the radius of convergence from `s`. If the tilt's normaliser at `x_P` is
infinite at a rule `R` that `s` reaches, while it is finite at every rule that the component of `R`
refers to outside itself, then the component of `R` is linear. No rule of a branching component that
`s` reaches has an infinite normaliser at `x_P`.

Reading: see the section head; the normaliser is `Z^{x_P}_R = BranchingGap.sizeTransform G P xP R`;
"linear" is `Condensation.IsLinearComponent` (cyclic, and every production keeps at most one
reference inside the component), "branching" `Condensation.IsBranchingComponent`.

Widened: of a safe law only strict positivity is read; `s` need not reach every rule. -/
theorem isLinearComponent_of_sizeTransform_wall_eq_top {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (hprod : G.Productive) (s : V) (P : G.ProdFun) (hP : G.IsPositiveLaw P)
    (xP : ℝ) (hxP : 0 < xP) (hW : G.sizeWall P s = ENNReal.ofReal xP) (R : V) (hR : G.Reach s R)
    (htop : BranchingGap.sizeTransform G P xP R = ⊤) :
    ¬ Condensation.IsBranchingComponent G R ∧
    ((∀ S ∈ Condensation.component G R, ∀ T, Condensation.Refs G S T →
        T ∉ Condensation.component G R → BranchingGap.sizeTransform G P xP T ≠ ⊤) →
      Condensation.IsLinearComponent G R) := by
  exact ⟨BranchingGap.not_isBranchingComponent_of_sizeWall_eq hprod hP hR hxP hW htop,
    BranchingGap.isLinearComponent_of_sizeWall_eq hprod hP hR hxP hW htop⟩

/-- **The rows of W-II.20 with a free start row** (witness data of E-II-59(c)(ii)), on
`tiedBranchGrammar`: `(σ, 1 − σ)` at `S`, `(θ_A, 1 − θ_A)` at `A`, and
`(θ_B/2, θ_B/2, (1 − θ_B)/3, (1 − θ_B)/3, (1 − θ_B)/3)` at `B`. -/
noncomputable def tiedBranchStartRows (σ θA θB : ℝ) : tiedBranchGrammar.ProdFun :=
  fun R p => if R = 0 then (if p.val = 0 then σ else 1 - σ)
    else if R = 1 then (if p.val = 0 then θA else 1 - θA)
    else (if p.val ≤ 1 then θB / 2 else (1 - θB) / 3)

/-- **E-II-59(c)(ii), witness: the branch with no law at the radius** (II.59(c)(ii); a witness
grammar). If `Z^{x_P}_s = ∞`, `h_−(P)` can be zero: on W-II.20 (`S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩ | ε`,
`B → b_1⟨B⟩ | b_2⟨B⟩ | e_1 | e_2 | e_3`) at rows `(θ_A, 1 − θ_A)` and
`(θ_B/2, θ_B/2, (1 − θ_B)/3 ×3)`, `θ_A > θ_B`, every component is linear, the law is safe with
infinitely many derivations, `x_P = 1/θ_A` with `Z^{x_P}_s = ∞`, and `h(1) = h_− = 0`.

Reading: the skeleton is `tiedBranchGrammar` (`S = 0`, `A = 1`, `B = 2`), the rows
`tiedBranchStartRows σ θA θB` at every start row `σ ∈ (0, 1)` (the clause leaves it free) and every
`0 < θ_B < θ_A < 1`; "every component is linear" is: every rule whose component is not acyclic has
a linear component (`Condensation.IsLinearComponent`). -/
theorem witness_tiedBranchGrammar_leftTangentIntercept_eq_zero (σ θA θB : ℝ) (hσ0 : 0 < σ) (hσ1 : σ
    < 1) (h0 : 0 < θB)
    (h1 : θB < θA) (h2 : θA < 1) :
    IsSafeLaw tiedBranchGrammar (tiedBranchStartRows σ θA θB) ∧
    Infinite (tiedBranchGrammar.Derivation 0) ∧
    tiedBranchGrammar.sizeWall (tiedBranchStartRows σ θA θB) 0 = ENNReal.ofReal θA⁻¹ ∧
    BranchingGap.sizeTransform tiedBranchGrammar (tiedBranchStartRows σ θA θB) θA⁻¹ 0 = ⊤ ∧
    (∀ R : Fin 3, ¬ Condensation.IsAcyclicComponent tiedBranchGrammar R →
      Condensation.IsLinearComponent tiedBranchGrammar R) ∧
    tiedBranchGrammar.tangentIntercept (tiedBranchStartRows σ θA θB) 0 1 = 0 ∧
    tiedBranchGrammar.leftTangentIntercept (tiedBranchStartRows σ θA θB) 0 = 0 := by
  exact TiedBranchRadius.tied_branch_radius_witness hσ0 hσ1 h0 h1 h2

/-- **E-II-59(d), a supercritical law** (II.59(d)). If `0 < q_s < 1`,
`S^{Q,s}_n(β) = q_s^β S^{Q_fin,s}_n(β)` at every `n` and `β`, so `Q` and its conditioned law
(I.31(a)) have the same pressure, discovery exponent and non-degeneracy.

Reading: see the section head; `q_s^β` is `ENNReal.ofReal q_s ^ β`; "non-degeneracy" is `h(β)` at
every order and `h_−`.

Widened: `q_s < 1` is not read (at `q_s = 1` the conditioned law is `Q` on what
`s` reaches), nor strict positivity of `Q`, productivity or preconditioning. -/
theorem strataSum_and_pressure_extinctionDualRows {V : Type*} [Fintype V] (G : Skeleton V)
    (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (s : V) (hq : 0 < G.extinctionVector Q s) :
    (∀ (n : ℕ) (β : ℝ), G.strataSum Q s n β =
      ENNReal.ofReal (G.extinctionVector Q s) ^ β *
        G.strataSum (G.extinctionDualRows Q) s n β) ∧
    (∀ β : ℝ, G.pressure Q s β = G.pressure (G.extinctionDualRows Q) s β) ∧
    G.discoveryExponent Q s = G.discoveryExponent (G.extinctionDualRows Q) s ∧
    (∀ β : ℝ, G.tangentIntercept Q s β = G.tangentIntercept (G.extinctionDualRows Q) s β) ∧
    G.leftTangentIntercept Q s = G.leftTangentIntercept (G.extinctionDualRows Q) s := by
  exact Skeleton.strataSum_and_pressure_extinctionDualRows hQ hq

/-- **E-II-60(a), the minimax system** (II.60(a), first sentence). At every positive charge `γ`,
`bt_γ` (II.D26) is the greatest solution of
`y(R) = min_{p∈out(R)} max(γ(p), max_{S∈dest(p)} y(S))`, the limit of its iteration from `+∞`.

Reading: solutions range over `V → EReal`; `dest(p)` is `{S | c_p(S) ≠ 0}`; the iteration from
`+∞` is the `k`-th iterate of the system's map at the constant `⊤`, converging at every rule.

Widened: `γ` is every real table (II.D26: "the same formulas define `bt` at any
real table"); productivity is not read. -/
theorem bottleneckCharge_greatest_fixedPoint_bottleneckStep {V : Type*} [Fintype V] (G : Skeleton V)
    (γ : G.ProdFun) :
    IsGreatest {y : V → EReal | ∀ R,
      y R = ⨅ p : G.Production R, (γ R p : EReal) ⊔ ⨆ S, ⨆ (_ : G.mult R p S ≠ 0), y S}
      (G.bottleneckCharge γ) ∧
    ∀ R : V, Tendsto (fun k : ℕ => ((fun (y : V → EReal) (T : V) =>
        ⨅ p : G.Production T, (γ T p : EReal) ⊔ ⨆ S, ⨆ (_ : G.mult T p S ≠ 0), y S)^[k]
          (fun _ => ⊤)) R) atTop (𝓝 (G.bottleneckCharge γ R)) := by
  exact ⟨Skeleton.isGreatest_bottleneckCharge γ,
    Skeleton.tendsto_iterate_bottleneckStep γ⟩

/-- **The charges `(1, 5)` on `R → ⟨R⟩ | a`** (witness data of E-II-60(a)), on
`loopExit` (`A → ε | ⟨A⟩`, production `true` the exit, `false` the stay): `1` on the stay,
`5` on the exit. -/
noncomputable def loopExitCharge : loopExit.ProdFun :=
  fun (_ : Unit) (p : Bool) => if p then 5 else 1

/-- **E-II-60(a), witness: the least solution can be smaller** (II.60(a), witness). On
`R → ⟨R⟩ | a` at the charges `(1, 5)` (stay, exit), every `y(R) ∈ [1, 5]` solves the minimax
system and `bt(R) = 5`.

Reading: the skeleton is `loopExit`, the charge `loopExitCharge`; the system as in
`bottleneckCharge_greatest_fixedPoint_bottleneckStep`. -/
theorem witness_loopExit_fixedPoint_lt_bottleneckCharge :
    (∀ y ∈ Set.Icc (1 : EReal) 5, (fun _ : Unit => y) ∈ {y' : Unit → EReal | ∀ R,
      y' R = ⨅ p : loopExit.Production R, (loopExitCharge R p : EReal) ⊔
        ⨆ S, ⨆ (_ : loopExit.mult R p S ≠ 0), y' S}) ∧
    loopExit.bottleneckCharge loopExitCharge () = 5 := by
  exact BottleneckWitness.loopExit_witness

/-- **E-II-60(b), the bottleneck bounds** (II.60(b)). Let `G` be productive and `m` a share vector.
At every positive charge `γ` and every rule,
`bt_γ(R) ≤ Γ̄_{γ,m}(R) ≤ (max_{R′} n_{R′} / min_p m_p)^{|V|}·N_G·bt_γ(R)`: the factor reads the
skeleton and the shares, never the charge.

Reading: `(γ, m, Γ̄_{γ,m})` is a priced grammar `P` (`P.charge`, `P.shares`, `P.solvedCharge`);
`max_{R′} n_{R′}` is `⨆ T, n_T` and `min_p m_p` is `⨅` over all productions (both finite, over a
nonempty index when a rule exists); `|V| = Fintype.card V`; the bounds are read in `EReal`, where
`bt_γ` lives (real here, `Skeleton.exists_bottleneckCharge_eq_coe`). -/
theorem bottleneckCharge_le_solvedCharge_le_mul {V : Type*} [Fintype V] (G : Skeleton V)
    (hprod : G.Productive) (P : G.PricedGrammar) (R : V) :
    G.bottleneckCharge P.charge R ≤ (P.solvedCharge R : EReal) ∧
    (P.solvedCharge R : EReal) ≤
      ((((⨆ T : V, (G.n T : ℝ)) / ⨅ q : (T : V) × G.Production T, P.shares q.1 q.2) ^
          Fintype.card V * G.shallowNodeBound : ℝ) : EReal) * G.bottleneckCharge P.charge R := by
  exact ⟨P.bottleneckCharge_le_solvedCharge R,
    P.solvedCharge_le_mul_bottleneckCharge hprod R⟩

/-- **E-II-60(c), the rows** (II.60(c)). At every priced grammar of a productive skeleton,
`P_{γ,m}(p|R) ≤ (m_p/n_R)·(max_{R′} n_{R′} / min_{p′} m_{p′})^{|V|}·N_G·bt_γ(R)/bt_γ(p)`.

Reading: as `bottleneckCharge_le_solvedCharge_le_mul`; `bt_γ(R)`, `bt_γ(p)` are read in `ℝ` through
`EReal.toReal` (exact: they are real and positive here, `Skeleton.exists_bottleneckCharge_eq_coe`).
-/
theorem output_le_bottleneckCharge_div {V : Type*} [Fintype V] (G : Skeleton V)
    (hprod : G.Productive) (P : G.PricedGrammar) (R : V) (p : G.Production R) :
    P.output R p ≤ P.shares R p / (G.n R : ℝ) *
      ((⨆ T : V, (G.n T : ℝ)) / ⨅ q : (T : V) × G.Production T, P.shares q.1 q.2) ^
        Fintype.card V * G.shallowNodeBound * (G.bottleneckCharge P.charge R).toReal /
      (G.prodBottleneckCharge P.charge p).toReal := by
  exact P.output_le_bottleneckCharge_div hprod R p

/-- **E-II-60(d), steep charges** (II.60(d)). For real exponents `a` on the productions and
`θ > 0`, at the charge `e^{θa}` and a share vector `m`: `θ^{-1} ln Γ̄_{e^{θa},m}(R) → bt_a(R)` as
`θ → ∞`, and `P_{e^{θa},m}(p|R) → 0` at every production with `bt_a(p) > bt_a(R)`: each row
concentrates on the productions whose dearest step is least.

Reading: the charge `e^{θa}` is `fun T q => Real.exp (θ * a T q)`; `Γ̄_{e^{θa},m}` and
`P_{e^{θa},m}` are `G.chargedLfp` and `G.chart` there; `bt_a` is II.D26's formula at the
table `a`; the first limit is read in `EReal`, where `bt_a` lives; `θ → ∞` is `atTop`. -/
theorem tendsto_log_chargedLfp_div_bottleneckCharge {V : Type*} [Fintype V] (G : Skeleton V)
    (hprod : G.Productive) (a m : G.ProdFun) (hm : G.IsShareVector m) (R : V) :
    Tendsto (fun θ : ℝ => ((Real.log (G.chargedLfp
        (fun T q => Real.exp (θ * a T q)) m R) / θ : ℝ) : EReal)) atTop
      (𝓝 (G.bottleneckCharge a R)) ∧
    ∀ p : G.Production R, G.bottleneckCharge a R < G.prodBottleneckCharge a p →
      Tendsto (fun θ : ℝ => G.chart (fun T q => Real.exp (θ * a T q)) m R p) atTop (𝓝 0) := by
  exact ⟨Skeleton.tendsto_log_chargedLfp_div hprod a m hm R,
    fun p hp => Skeleton.tendsto_chart_exp_atTop_zero hprod a m hm p hp⟩

/-- **E-II-60(e), against maximum entropy** (II.60(e)). For positive exponents `a`, the
maximum-entropy law `Q_θ` at the charge `a` (II.D20, II.37) has `Q_θ(p|R) → 0` as `θ → ∞` at every
production that is not cheapest: it concentrates on the least total.

Reading: `Q_θ = G.maxEntropyRows a θ` (the named rows of the weights `e^{−θa}`; above the abscissa
of convergence for large `θ`); "cheapest" is `G.IsCheapestProduction a R p` (II.D20). -/
theorem tendsto_maxEntropyRows_atTop_zero {V : Type*} [Fintype V] (G : Skeleton V) (hprod :
    G.Productive)
    (a : G.ProdFun) (ha : G.IsPositiveCharge a) (R : V)
    (p : G.Production R) (hp : ¬ G.IsCheapestProduction a R p) :
    Tendsto (fun θ : ℝ => G.maxEntropyRows a θ R p) atTop (𝓝 0) := by
  exact Skeleton.tendsto_maxEntropyRows_atTop_zero hprod a ha p hp

/-- **W-II.60(f)** (the skeleton of the witness of E-II-60(f)): rules `S = 0`, `A = 1`;
`S → ⟨A⟩ | b` (productions `0`, `1`), `A → c` (production `0`). -/
def stepTotal : Skeleton (Fin 2) where
  Production R := Fin (![2, 1] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S := if R = 0 ∧ p.val = 0 ∧ S = 1 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The exponents of W-II.60(f)** (witness data): `a(S → ⟨A⟩) = 2`, `a(A → c) = 2`,
`a(S → b) = 3`. -/
noncomputable def stepTotalExponents : stepTotal.ProdFun :=
  fun R p => if R = 0 ∧ p.val = 1 then 3 else 2

/-- **E-II-60(f), witness: the dearest step against the total** (II.60(f); a witness grammar). On
`S → ⟨A⟩ | b`, `A → c` with the exponents `a(S → ⟨A⟩) = 2`, `a(A → c) = 2`, `a(S → b) = 3`
(dearest step `2`, total `4`, against dearest step `3`, total `3`): at equal shares
`P_{e^{θa},𝟙}(S → ⟨A⟩ | S) = 1/(1 + 2e^{−θ}) → 1`, while `Q_θ(S → b | S) = 1/(1 + e^{−θ}) → 1`.

Reading: the skeleton is `stepTotal`, the exponents `stepTotalExponents`; the dearest
steps are `bt_a(p)` (first conjunct), "total `4` against `3`" is that `S → b` is the one cheapest
production of `S` (second conjunct); equal shares `𝟙` are `G.equalShares`; the identities hold at
every real `θ`. -/
theorem witness_stepTotal_bottleneck_ne_cheapest :
    (∀ p : stepTotal.Production 0,
      stepTotal.prodBottleneckCharge stepTotalExponents p =
        if p.val = 0 then 2 else 3) ∧
    (∀ p : stepTotal.Production 0,
      stepTotal.IsCheapestProduction stepTotalExponents 0 p ↔ p.val = 1) ∧
    (∀ (θ : ℝ) (p : stepTotal.Production 0), p.val = 0 →
      stepTotal.chart (fun T q => Real.exp (θ * stepTotalExponents T q))
        stepTotal.equalShares 0 p = 1 / (1 + 2 * Real.exp (-θ))) ∧
    (∀ (θ : ℝ) (p : stepTotal.Production 0), p.val = 1 →
      stepTotal.maxEntropyRows stepTotalExponents θ 0 p = 1 / (1 + Real.exp (-θ))) ∧
    Tendsto (fun θ : ℝ => 1 / (1 + 2 * Real.exp (-θ))) atTop (𝓝 1) ∧
    Tendsto (fun θ : ℝ => 1 / (1 + Real.exp (-θ))) atTop (𝓝 1) := by
  exact BottleneckWitness.stepTotal_witness

/-- **E-II-61(i), the maximum** (II.61(i)). On a finite productive skeleton, for `s` a rule,
`Q` strictly positive rows and `β ∈ ℝ`: `V_β(μ) ≤ 𝒫_s(β)` at every flow table `μ` at `s`; when the
flow polytope at `s` is nonempty a flow table attains `𝒫_s(β)`; the flow polytope is empty exactly
when `Der(s)` is finite, and then `𝒫_s(β) = −∞`; `𝒫_s(β) = sup_μ V_β(μ)` over the flow polytope,
in the extended reals.

Reading: `𝒫_s(β)` is `G.pressure Q s β`, in `EReal`; a flow table at `s` is `IsFlowTable G s μ`: a
probability table `μ` on the productions, supported on the rules reachable from `s`, in which every
rule `S` has as much mass on its productions as there are references to it,
`Σ_p μ(S, p) = Σ_{(R, p)} μ(R, p) c_p(S)`; the flow polytope is the set of these tables. With
`π(R) = Σ_p μ(R, p)`, `h(μ) = −Σ μ(R, p) ln(μ(R, p)/π(R))` and `L(μ) = Σ μ(R, p) ln Q(p|R)`, the
value `V_β(μ) = h(μ) + β L(μ)` is `flowValue Q β μ` (properness, safety and admissibility of `Q` are
not assumed: `G.IsPositiveLaw Q` only); the supremum is the indexed supremum over `μ` with
`IsFlowTable G s μ` (the empty supremum is `⊥ = −∞`). -/
theorem pressure_eq_max_flowValue {V : Type*} [Fintype V] {G : Skeleton V}
    (hprod : G.Productive) {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) (β : ℝ) (s : V) :
    ((∀ μ : (Σ R : V, G.Production R) → ℝ, IsFlowTable G s μ →
        ((flowValue Q β μ : ℝ) : EReal) ≤ G.pressure Q s β) ∧
      ((∃ μ, IsFlowTable G s μ) →
        ∃ μ, IsFlowTable G s μ ∧ G.pressure Q s β = ((flowValue Q β μ : ℝ) : EReal)) ∧
      ((¬ ∃ μ, IsFlowTable G s μ) ↔ Finite (G.Derivation s)) ∧
      G.pressure Q s β = ⨆ (μ : (Σ R : V, G.Production R) → ℝ) (_ : IsFlowTable G s μ),
        ((flowValue Q β μ : ℝ) : EReal)) ∧
    (Finite (G.Derivation s) → G.pressure Q s β = ⊥) := by
  exact open scoped Classical in ⟨Skeleton.pressure_eq_max_flowValue hprod hQ β s,
    fun hfin => Skeleton.pressure_eq_bot_of_finite Q β hfin⟩

/-- **E-II-61(ii), the Gibbs identity** (II.61(ii), first sentence). On a finite productive
skeleton, for `Q` strictly positive rows, `z > 0` with the size transform `Z_s(z)` finite and `μ` a
flow table at `s`: `V_1(μ) + ln z = −D_z(μ)` and `D_z(μ) ≥ 0`, where `D_z(μ)` is the divergence
of `μ` from the rows `Q_z` of the size tilt `τ ↦ z^{|τ|} Q(τ)/Z_s(z)`.

Reading: `V_1 = flowValue Q 1 μ` and `D_z = flowDivergence (G.sizeTiltRows Q z) μ`, the rows of the
size tilt; the identity is stated as `V = −ln z − D_z`. Widened (the order `β`): the statement is at
an order `β ∈ ℝ`, with the size transform and size tilt of the powered rows `Q^β`
(`BranchingGap.sizeTransform G (fun R p => Q R p ^ β) z s`); the clause is `β = 1`, where `Q^β = Q`.
That `D_z ≥ 0` is the second conjunct. -/
theorem flowValue_eq_neg_log_sub_flowDivergence {V : Type*} [Fintype V] {G : Skeleton V}
    {Q : G.ProdFun} (hprod : G.Productive) (hQ : G.IsPositiveLaw Q) (β : ℝ) {s : V}
    {μ : (Σ R : V, G.Production R) → ℝ} (hμ : IsFlowTable G s μ) {z : ℝ} (hz : 0 < z)
    (hfin : BranchingGap.sizeTransform G (fun R p => Q R p ^ β) z s ≠ ⊤) :
    flowValue Q β μ
      = -Real.log z - flowDivergence (G.sizeTiltRows (fun R p => Q R p ^ β) z) μ ∧
    0 ≤ flowDivergence (G.sizeTiltRows (fun R p => Q R p ^ β) z) μ := by
  exact ⟨Skeleton.flowValue_eq_neg_log_sub_flowDivergence hprod hQ β hμ hz hfin,
    Skeleton.flowDivergence_sizeTiltRows_nonneg hprod hQ β hμ hz hfin⟩

/-- **E-II-61, entropy and divergence** (II.61, the identities after (ii)). For every table `Q` of
rows, `β ∈ ℝ` and table `μ` on the productions: `D(μ) = −h(μ) − L(μ)` and
`V_β(μ) = (1 − β) h(μ) − β D(μ)`.

Widened (every table): `h, L, D, V_β` are usually read at a flow table; the identities are algebra
and hold for every table `μ` on the productions, flow table or not.

Reading: `h = flowEntropy μ`, `L = flowLogMean Q μ`, `D = flowDivergence Q μ`, `V_β = flowValue Q β
μ`, with `0 ln 0 = 0` (`Real.log 0 = 0`). -/
theorem flowDivergence_eq_neg_flowEntropy_sub_flowLogMean {V : Type*} [Fintype V]
    {G : Skeleton V} :
    ∀ (Q : G.ProdFun) (β : ℝ) (μ : (Σ R : V, G.Production R) → ℝ),
      flowDivergence Q μ = -flowEntropy μ - flowLogMean Q μ ∧
        flowValue Q β μ = (1 - β) * flowEntropy μ - β * flowDivergence Q μ := by
  exact fun Q β μ => ⟨Skeleton.flowDivergence_eq_neg_flowEntropy_sub_flowLogMean Q μ,
    Skeleton.flowValue_eq_entropy_sub_divergence Q β μ⟩

/-- **E-II-61(a), counting** (II.61(a)). On a finite productive skeleton, for `Q` strictly positive
rows and `s` a rule: `𝒫_s(0) = sup_μ h(μ)` over the flow polytope at `s`, attained when the polytope
is nonempty.

Reading: as `pressure_eq_max_flowValue`; `𝒫_s(0)` is `G.pressure Q s 0`, the growth rate of the
number of derivations of size `n` by the definition of the pressure. -/
theorem pressure_zero_eq_max_flowEntropy {V : Type*} [Fintype V]
    {G : Skeleton V} (hprod : G.Productive) {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) (s : V) :
    (∀ μ : (Σ R : V, G.Production R) → ℝ, IsFlowTable G s μ →
        ((flowEntropy μ : ℝ) : EReal) ≤ G.pressure Q s 0) ∧
      ((∃ μ, IsFlowTable G s μ) →
        ∃ μ, IsFlowTable G s μ ∧ G.pressure Q s 0 = ((flowEntropy μ : ℝ) : EReal)) ∧
      G.pressure Q s 0 = ⨆ (μ : (Σ R : V, G.Production R) → ℝ) (_ : IsFlowTable G s μ),
        ((flowEntropy μ : ℝ) : EReal) := by
  exact open scoped Classical in Skeleton.pressure_zero_eq_max_flowEntropy hprod hQ s

/-- **E-II-61(b), size mass** (II.61(b)). On a finite productive skeleton, for `Q` strictly
positive rows and `s` a rule: `𝒫_s(1) = −inf_μ D(μ)` over the flow polytope at `s`, the infimum
attained when the polytope is nonempty.

Reading: as `pressure_eq_max_flowValue`; `𝒫_s(1)` is `G.pressure Q s 1`, the `limsup` rate of the
mass carried by size `n` by the definition of the pressure; the supremum of `−D` is `−inf D`, and
the attaining table minimises `D` over all flow tables. -/
theorem pressure_one_eq_neg_min_flowDivergence {V : Type*} [Fintype V]
    {G : Skeleton V} (hprod : G.Productive) {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) (s : V) :
    (∀ μ : (Σ R : V, G.Production R) → ℝ, IsFlowTable G s μ →
        ((-flowDivergence Q μ : ℝ) : EReal) ≤ G.pressure Q s 1) ∧
      ((∃ μ, IsFlowTable G s μ) →
        ∃ μ, IsFlowTable G s μ ∧ G.pressure Q s 1 = ((-flowDivergence Q μ : ℝ) : EReal) ∧
          ∀ ν, IsFlowTable G s ν → flowDivergence Q μ ≤ flowDivergence Q ν) ∧
      G.pressure Q s 1 = ⨆ (μ : (Σ R : V, G.Production R) → ℝ) (_ : IsFlowTable G s μ),
        ((-flowDivergence Q μ : ℝ) : EReal) := by
  exact open scoped Classical in Skeleton.pressure_one_eq_neg_min_flowDivergence hprod hQ s

/-- **E-II-61(c), the root** (II.61(c)). On a finite productive skeleton, for `Q` proper, strictly
positive rows and `s` a rule with `Der(s)` infinite: at every flow table `h(μ) + D(μ) = −L(μ) > 0`;
the function `β ↦ 𝒫_s(β)` is real-valued, convex, continuous and strictly decreasing and has
exactly one root `β*`, with `β* ∈ [0, 1]`; `β* = max_μ h(μ)/(h(μ) + D(μ))` over the flow polytope,
the maximum attained, so `β* ≥ h(μ)/(h(μ) + D(μ))` at every flow table, with equality at one that
attains it.

Reading: `h(μ) + D(μ) = −L(μ) > 0` is carried as the three facts
`D(μ) = −h(μ) − L(μ)`, `L(μ) < 0` and `0 < h(μ) + D(μ)`; "real-valued" is
`𝒫_s(β) = ↑(G.realPressure Q s β)` for every `β`, and the convexity, continuity and strict decrease
are those of `G.realPressure Q s`. -/
theorem pressure_root {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun} {s : V}
    (hprod : G.Productive) (hQ : G.IsPositiveLaw Q) (hP : G.IsProperLaw Q)
    (hinf : Infinite (G.Derivation s)) :
    (∀ μ : (Σ R : V, G.Production R) → ℝ, IsFlowTable G s μ →
      flowDivergence Q μ = -flowEntropy μ - flowLogMean Q μ ∧ flowLogMean Q μ < 0 ∧
        0 < flowEntropy μ + flowDivergence Q μ) ∧
    (∀ β, G.pressure Q s β = ((G.realPressure Q s β : ℝ) : EReal)) ∧
    ConvexOn ℝ Set.univ (G.realPressure Q s) ∧ Continuous (G.realPressure Q s) ∧
    StrictAnti (G.realPressure Q s) ∧
    ∃ βs : ℝ, 0 ≤ βs ∧ βs ≤ 1 ∧ (∀ β, G.pressure Q s β = 0 ↔ β = βs) ∧
      (∃ μ, IsFlowTable G s μ ∧ βs = flowEntropy μ / (flowEntropy μ + flowDivergence Q μ)) ∧
      ∀ ν, IsFlowTable G s ν →
        flowEntropy ν / (flowEntropy ν + flowDivergence Q ν) ≤ βs := by
  exact ⟨fun μ hμ => ⟨Skeleton.flowDivergence_eq_neg_flowEntropy_sub_flowLogMean Q μ,
    Skeleton.flowLogMean_neg hprod hQ hP hμ,
    (Skeleton.pressure_root hprod hQ hP hinf).1 μ hμ⟩,
    (Skeleton.pressure_root hprod hQ hP hinf).2⟩

/-- **E-II-61(c), the discovery exponent** (II.61(c), last sentence). On a finite productive
skeleton, for `Q` proper, strictly positive rows and `s` a rule with `Der(s)` infinite: the root
`β*` of `β ↦ 𝒫_s(β)`, with `β* ∈ [0, 1]` and `β* = max_μ h(μ)/(h(μ) + D(μ))` attained, is the
discovery exponent `inf {β ≥ 0 : Σ_n S^s_n(β) < ∞}`.

Reading: the root is the unique `βs` with `G.pressure Q s β = 0 ↔ β = βs`, the discovery exponent
is `G.discoveryExponent Q s`. -/
theorem pressure_root_eq_discoveryExponent {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun}
    {s : V} (hprod : G.Productive) (hQ : G.IsPositiveLaw Q) (hP : G.IsProperLaw Q)
    (hinf : Infinite (G.Derivation s)) :
    ∃ βs : ℝ, 0 ≤ βs ∧ βs ≤ 1 ∧ (∀ β, G.pressure Q s β = 0 ↔ β = βs) ∧
      G.discoveryExponent Q s = βs ∧
      (∃ μ, IsFlowTable G s μ ∧ βs = flowEntropy μ / (flowEntropy μ + flowDivergence Q μ)) ∧
      ∀ ν, IsFlowTable G s ν →
        flowEntropy ν / (flowEntropy ν + flowDivergence Q ν) ≤ βs := by
  exact Skeleton.pressure_root_eq_discoveryExponent hprod hQ hP hinf

/-- **E-II-61(d), the rates of the size probabilities** (II.61(d), the last two sentences). On a
finite productive skeleton, for `Q` proper, strictly positive rows and `s` a rule with `Der(s)`
infinite, at every flow table `μ*` that maximises `L` and every flow table `μ_*` that minimises
`L`: the greatest probability of a derivation of size `n` has exponential rate `ℓ*`,
`limsup_n n^{-1} ln max_{|τ|=n} Q(τ) = L(μ*)`, and the least has rate `ℓ_*`,
`limsup_n n^{-1} ln (1/min_{|τ|=n} Q(τ)) = −L(μ_*)`; a size that carries no derivation reads
`ln 0 = −∞` in both.

Reading: the greatest probability of size `n` is `maxSizeProb Q s n` and the reciprocal of the
least is `leastSizeProbInv Q s n`, both in `ℝ≥0∞` (a size with no derivation reads `0`, whose
logarithm is `−∞`); the rate is `ExpGrowth.expGrowthSup`, the `limsup` of `n^{-1} ln` in `EReal`;
`ℓ*` and `ℓ_*` are the values `L(μM)`, `L(μm)` at a maximiser and a minimiser. -/
theorem sizeProb_rates {V : Type*} [Fintype V] {G : Skeleton V} {s : V} {Q : G.ProdFun}
    (hprod : G.Productive) (hQ : G.IsPositiveLaw Q) (hP : G.IsProperLaw Q)
    (hinf : Infinite (G.Derivation s)) :
    ∀ μM μm : (Σ R : V, G.Production R) → ℝ, IsFlowTable G s μM →
      (∀ ν, IsFlowTable G s ν → flowLogMean Q ν ≤ flowLogMean Q μM) →
      IsFlowTable G s μm →
      (∀ ν, IsFlowTable G s ν → flowLogMean Q μm ≤ flowLogMean Q ν) →
      ExpGrowth.expGrowthSup (fun n => maxSizeProb Q s n) = ((flowLogMean Q μM : ℝ) : EReal) ∧
      ExpGrowth.expGrowthSup (fun n => leastSizeProbInv Q s n) =
        ((-flowLogMean Q μm : ℝ) : EReal) := by
  exact Skeleton.sizeProb_rates hprod hQ hP hinf

/-- **E-II-61(d), the extreme rates** (II.61(d), the pressure and its limits). On a finite
productive skeleton, for `Q` strictly positive rows and `s` a rule with `Der(s)` infinite
(properness is not assumed), with `n_max` the largest production count among `s` and the rules it
reaches: the values `ℓ* = max_μ L(μ)` and `ℓ_* = min_μ L(μ)` are attained; at every flow table `μ*`
that maximises `L` and every `β > 0`, `L(μ*) ≤ 𝒫_s(β)/β ≤ L(μ*) + ln n_max/β` and
`𝒫_s(β)/β → ℓ*` as `β → ∞`; at every flow table `μ_*` that minimises `L` and every `β < 0`,
`−L(μ_*) ≤ 𝒫_s(β)/(−β) ≤ −L(μ_*) + ln n_max/(−β)` and `𝒫_s(β)/(−β) → −ℓ_*` as `β → −∞`.

Reading: the real pressure is the pressure itself, `𝒫_s(β) = ↑(G.realPressure Q s β)` for every
`β` (a conjunct, so the quotients are those of `𝒫_s(β)/β`, not of a junk value); `n_max` is
`G.maxProductions s`; in the quotients `𝒫_s(β)` is `G.realPressure Q s β`; a maximiser `μ*` is a
flow table `μM` with `L(ν) ≤ L(μM)` at every flow table `ν`, a minimiser `μ_*` one with
`L(μm) ≤ L(ν)`. -/
theorem pressure_extremeRates {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun} {s : V}
    (hprod : G.Productive) (hQ : G.IsPositiveLaw Q) (hinf : Infinite (G.Derivation s)) :
    (∃ μ, IsFlowTable G s μ ∧
      ∀ ν, IsFlowTable G s ν → flowLogMean Q ν ≤ flowLogMean Q μ) ∧
    (∃ μ, IsFlowTable G s μ ∧
      ∀ ν, IsFlowTable G s ν → flowLogMean Q μ ≤ flowLogMean Q ν) ∧
    (∀ β : ℝ, G.pressure Q s β = ((G.realPressure Q s β : ℝ) : EReal)) ∧
    ∀ μM μm : (Σ R : V, G.Production R) → ℝ, IsFlowTable G s μM →
      (∀ ν, IsFlowTable G s ν → flowLogMean Q ν ≤ flowLogMean Q μM) →
      IsFlowTable G s μm →
      (∀ ν, IsFlowTable G s ν → flowLogMean Q μm ≤ flowLogMean Q ν) →
      (∀ β : ℝ, 0 < β → flowLogMean Q μM ≤ G.realPressure Q s β / β ∧
        G.realPressure Q s β / β ≤ flowLogMean Q μM + Real.log (G.maxProductions s) / β) ∧
      Tendsto (fun β => G.realPressure Q s β / β) atTop (𝓝 (flowLogMean Q μM)) ∧
      (∀ β : ℝ, β < 0 → -flowLogMean Q μm ≤ G.realPressure Q s β / (-β) ∧
        G.realPressure Q s β / (-β) ≤ -flowLogMean Q μm + Real.log (G.maxProductions s) / (-β)) ∧
      Tendsto (fun β => G.realPressure Q s β / (-β)) atBot (𝓝 (-flowLogMean Q μm)) := by
  exact ⟨(Skeleton.pressure_extremeRates hprod hQ hinf).1,
    (Skeleton.pressure_extremeRates hprod hQ hinf).2.1,
    Skeleton.pressure_eq_coe_realPressure_of_infinite hprod hQ hinf,
    (Skeleton.pressure_extremeRates hprod hQ hinf).2.2⟩

open FlowCycleMeanWitness BranchingDivergence in
/-- **E-II-61(d), witness: one flow table** (II.61(d); a witness grammar). On the one-rule skeleton
`A → ⟨A⟩⟨A⟩ | ε` a table on the two productions is a flow table exactly when it gives each of them
mass `1/2`.

Reading: `treeSkeleton`, the production `true` is `A → ⟨A⟩⟨A⟩`; `halfTable` is the constant table
`1/2`. -/
theorem witness_flowCycleMean_isFlowTable_iff (μ : (Σ R : Unit, treeSkeleton.Production R) → ℝ) :
    IsFlowTable treeSkeleton () μ ↔ μ = halfTable := by
  exact FlowCycleMeanWitness.isFlowTable_iff μ

open FlowCycleMeanWitness BranchingDivergence in
/-- **E-II-61(d), witness: the greatest mean log-probability is the mean of no closed walk**
(II.61(d); a witness grammar). On `A → ⟨A⟩⟨A⟩ | ε` at strictly positive rows with different entries,
the mean `L(μ)` of the flow table `μ`, which is `ℓ*`, differs from the mean of `ln Q` along every
closed walk in the reference graph. So the limit `ℓ*` of `𝒫_s(β)/β` need not be a cycle mean.

Reading: a closed walk of length `k + 1` is a family `e` of productions indexed by `Fin (k + 1)`,
read cyclically, each referencing the rule of the next. The rows need not sum to one. -/
theorem witness_flowCycleMean_maxFlowLogMean_ne_closedWalkMean {Q : treeSkeleton.ProdFun}
    (hQ : treeSkeleton.IsPositiveLaw Q) (hne : Q () (true : Bool) ≠ Q () (false : Bool))
    {μ : (Σ R : Unit, treeSkeleton.Production R) → ℝ} (hμ : IsFlowTable treeSkeleton () μ)
    (k : ℕ) (e : Fin (k + 1) → Σ R : Unit, treeSkeleton.Production R)
    (he : ∀ i, treeSkeleton.mult (e i).1 (e i).2 (e (i + 1)).1 ≠ 0) :
    flowLogMean Q μ ≠ (∑ i, Real.log (Q (e i).1 (e i).2)) / (k + 1) := by
  exact FlowCycleMeanWitness.maxFlowLogMean_ne_closedWalkMean hQ hne hμ k e he

open FlowCycleMeanWitness BranchingDivergence in
/-- **E-II-61(d), witness: the extreme rate** (II.61(d); a witness grammar). On `A → ⟨A⟩⟨A⟩ | ε` at
strictly positive rows, `𝒫_A(β)/β` tends to the average of the two log-probabilities as `β → ∞`. -/
theorem witness_flowCycleMean_tendsto_realPressure_div {Q : treeSkeleton.ProdFun}
    (hQ : treeSkeleton.IsPositiveLaw Q) :
    Tendsto (fun β => treeSkeleton.realPressure Q () β / β) atTop
      (𝓝 ((Real.log (Q () (true : Bool)) + Real.log (Q () (false : Bool))) / 2)) := by
  exact FlowCycleMeanWitness.tendsto_realPressure_div hQ

/-! #### II.61(e) — flow tables and critical laws -/

/-- **E-II-61(e)** (II.61(e), the rows of a flow table). Let `μ` be a flow table at `s`, `π_R` its
mass on the productions of `R`, and `Q_μ(p|R) = μ_p / π_R`. Then `μ_p = π_R Q_μ(p|R)` at every
production, `Σ_R π_R = 1`, `π` is fixed on the left by the mean matrix of `Q_μ`, and this matrix has
spectral radius one.

Reading: `π` is `flowRowMass μ`, and `Q_μ` is `flowRows μ`, zero at a rule without mass. -/
theorem flowRows_realRadius_eq_one {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V}
    {μ : (Σ R : V, G.Production R) → ℝ} (hμ : IsFlowTable G s μ) :
    (∀ R p, flowRowMass μ R * flowRows μ R p = μ ⟨R, p⟩) ∧ ∑ R, flowRowMass μ R = 1 ∧
      flowRowMass μ ᵥ* G.meanMatrix (flowRows μ) = flowRowMass μ ∧
      (G.meanMatrix (flowRows μ)).realRadius = 1 := by
  exact ⟨flowRowMass_mul_flowRows hμ.1, hμ.sum_flowRowMass, hμ.vecMul_flowRowMass,
    hμ.realRadius_flowRows⟩

/-- **E-II-61(e)** (II.61(e), the correspondence). Where every rule reaches every rule, `μ ↦` its
row laws is a bijection from the strictly positive flow tables at `s` onto the proper, strictly
positive laws whose mean matrix has spectral radius one.

Reading: reaching is by one reference or more. -/
theorem bijOn_flowRows {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    (hG : ∀ R S, Condensation.ReachByStep G R S) (s : V) :
    Set.BijOn (flowRows (G := G)) {μ | IsFlowTable G s μ ∧ ∀ e, 0 < μ e}
      {Q | G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ (G.meanMatrix Q).realRadius = 1} := by
  exact Skeleton.bijOn_flowRows hG s

/-- **E-II-62(a), Thomson: the solved charge is the least energy** (II.62(a), first sentences). On a
finite skeleton, at a positive charge `γ` and positive unnormalised shares `m`, for a proper law
`Q`: `Γ̄ ≤ E_Q` at every rule, and `Γ̄` is at most every table `e` with
`Σ_{p ∈ R} Q(p|R)² (n_R/m_p) (γ_p + Σ_S c_p(S) e(S)) ≤ e(R)` at every rule, in particular at most
every solution of the energy system.

Reading: `Γ̄` is `G.chargedLfp γ m`, `E_Q` is `G.energy Q γ m` (the least fixed point of the energy
step `G.energyStep Q γ m` in `[0, ∞]^{rules}`), and the comparison is in `ℝ≥0∞` through
`ENNReal.ofReal`; the clause "at most every table `e` with step `≤ e`" covers a solution of the
energy system (`e = step e`). Widened: the skeleton need not be productive; neither comparison uses
it. -/
theorem ofReal_chargedLfp_le_energy {V : Type*} [Fintype V] {G : Skeleton V}
    {Q γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hQ : G.IsProperLaw Q) :
    (∀ R : V, ENNReal.ofReal (G.chargedLfp γ m R) ≤ G.energy Q γ m R) ∧
      ∀ e : V → ℝ≥0∞, G.energyStep Q γ m e ≤ e →
        ∀ R : V, ENNReal.ofReal (G.chargedLfp γ m R) ≤ e R := by
  exact ⟨fun R => Skeleton.ofReal_chargedLfp_le_energy hγ hm hQ R,
    fun e he R => Skeleton.ofReal_chargedLfp_le_of_energyStep_le hγ hm hQ he R⟩

/-- **E-II-62(a), equality at the pricing output** (II.62(a), last sentence). On a finite
productive skeleton, at a positive charge `γ` and positive unnormalised shares `m`, with `P` the
pricing output: `E_P = Γ̄` at every rule; and for a proper law `Q`,
`E_Q(s) = Γ̄(s)` exactly when `Q = P` at every rule reachable from `s` (`s` included).

Reading: `P` is `G.pricingOutput γ m (G.chargedLfp γ m)`, `Γ̄ = G.chargedLfp γ m`,
`E_Q = G.energy Q γ m`, equalities in `ℝ≥0∞` through `ENNReal.ofReal`; "reachable from `s`, `s`
included" is `Relation.ReflTransGen (Condensation.Refs G) s T`. -/
theorem energy_eq_iff_eq_pricingOutput {V : Type*} [Fintype V] {G : Skeleton V}
    {Q γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hG : G.Productive) (hQ : G.IsProperLaw Q) :
    (∀ R : V, G.energy (G.pricingOutput γ m (G.chargedLfp γ m)) γ m R =
        ENNReal.ofReal (G.chargedLfp γ m R)) ∧
      ∀ s : V, G.energy Q γ m s = ENNReal.ofReal (G.chargedLfp γ m s) ↔
        ∀ T : V, Relation.ReflTransGen (Condensation.Refs G) s T →
          ∀ p : G.Production T, Q T p = G.pricingOutput γ m (G.chargedLfp γ m) T p := by
  exact ⟨fun R => Skeleton.energy_pricingOutput hγ hm hG R,
    fun s => Skeleton.energy_eq_iff_eq_pricingOutput hγ hm hG hQ s⟩

/-- **E-II-62(b), the energy's matrix is the tangent map** (II.62(b)). On a finite productive
skeleton, at a positive charge `γ` and positive unnormalised shares `m`: the coefficient matrix of
the energy system at `Q = P`, `(R, S) ↦ Σ_{p ∈ R} P(p|R)² (n_R/m_p) c_p(S)`, equals `J`, the tangent
map of `Φ` at `Γ̄`, and `J` is the Fréchet derivative of `Φ` at `Γ̄`.

Reading: `P = G.pricingOutput γ m (G.chargedLfp γ m)`, the matrix is `energyMatrix P m`, `J` is
`G.tangentMap γ m (G.chargedLfp γ m)`, `Φ` is `fun y => G.chargedPhiAtShares γ m y` on `V → ℝ`,
and the derivative is the continuous linear map of the matrix `mulVecLin`. -/
theorem energyMatrix_pricingOutput_eq_tangentMap {V : Type*} [Fintype V] {G : Skeleton V}
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hG : G.Productive) :
    energyMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) m =
        G.tangentMap γ m (G.chargedLfp γ m) ∧
      HasFDerivAt (fun y : V → ℝ => G.chargedPhiAtShares γ m y)
        (LinearMap.toContinuousLinearMap
          (energyMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) m).mulVecLin)
        (G.chargedLfp γ m) := by
  exact ⟨Skeleton.energyMatrix_pricingOutput_eq_tangentMap hγ hm
      (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG),
    Skeleton.hasFDerivAt_chargedPhiAtShares_energyMatrix hγ hm
      (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG)⟩

/-- **E-II-62(c), Dirichlet: the inverse solved charge is the least conductance** (II.62(c),
first two sentences, up to the matrix). On a finite productive skeleton, at a positive charge `γ`
and positive unnormalised shares `m`: for every policy of descents `θ`, `1/Γ̄ ≤ C_θ` at every rule,
with equality at the solved policy `θ*`, `θ*_{p,0} = γ_p/Γ̄(p)`, `θ*_{p,i} = Γ̄(S_i)/Γ̄(p)`.

Reading: a policy of descents is `G.ConductancePolicy`, its conductance `C_θ` is
`G.conductance γ m θ` (the least fixed point of `C ↦ b_θ + K_θ C` in `[0, ∞]^{rules}`), the solved
policy is `solvedPolicy γ hγ` at the solved charge `G.chargedLfp γ m`, and the comparison is in
`ℝ≥0∞` through `ENNReal.ofReal`. -/
theorem ofReal_inv_chargedLfp_le_conductance {V : Type*} [Fintype V] {G : Skeleton V}
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hG : G.Productive) :
    (∀ (θ : G.ConductancePolicy) (R : V),
      ENNReal.ofReal (G.chargedLfp γ m R)⁻¹ ≤ G.conductance γ m θ R) ∧
    ∀ R : V, G.conductance γ m
        (solvedPolicy γ hγ (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG)) R =
      ENNReal.ofReal (G.chargedLfp γ m R)⁻¹ := by
  exact ⟨fun θ R => Skeleton.ofReal_inv_chargedLfp_le_conductance hγ hm hG θ R,
    fun R => Skeleton.conductance_solvedPolicy hγ hm hG R⟩

/-- **E-II-62(c), the conductance matrix of the solved policy** (II.62(c), last sentence). On a
finite productive skeleton, at a positive charge `γ` and positive unnormalised shares `m`:
`K_{θ*} = diag(Γ̄^{-2}) J diag(Γ̄²)`.

Reading: `K_{θ*}` is `G.conductanceMatrix θ* m` at the solved policy `θ*` of the solved charge
`G.chargedLfp γ m`, `J` is `G.tangentMap γ m (G.chargedLfp γ m)`, the diagonal matrices are
`Matrix.diagonal` and the product the matrix product. -/
theorem conductanceMatrix_solvedPolicy {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hG : G.Productive) :
    G.conductanceMatrix
        (solvedPolicy γ hγ (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG)) m =
      Matrix.diagonal (fun R => (G.chargedLfp γ m R ^ 2)⁻¹) *
        G.tangentMap γ m (G.chargedLfp γ m) *
        Matrix.diagonal (fun S => G.chargedLfp γ m S ^ 2) := by
  exact Skeleton.conductanceMatrix_solvedPolicy hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG)

/-- **E-II-62(d), the solved policy is the spine's descent law** (II.62(d)). At every priced
grammar (a share vector), the spine law of productions at `R` is `P(p|R) Γ̄(p)/Γ̄(R)`, which is the
share `m_p/n_R`; the spine steps from `R` to `S` with probability
`Σ_{p ∈ R} (P(p|R) Γ̄(p)/Γ̄(R)) Σ_{i : S_i = S} θ*_{p,i}` and is killed at `R` with probability
`Σ_{p ∈ R} (P(p|R) Γ̄(p)/Γ̄(R)) θ*_{p,0}`.

Reading: the spine law is `spineLaw P.charge P.shares P.solvedCharge`, the spine's kernel and
killing are `P.spineKernel`, `P.spineKilling`, and the solved policy is
`solvedPolicy P.charge P.charge_pos P.isFixedPoint`; its step over the references `o` of `p` to
`S` is `step R p o`, its stop probability `stop R p`. -/
theorem spineKernel_eq_sum_spineLaw_solvedPolicy {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} (P : G.PricedGrammar) :
    (∀ R S : V, P.spineKernel R S = ∑ p : G.Production R,
      spineLaw P.charge P.shares P.solvedCharge R p *
        ∑ o : (Σ T : V, Fin (G.mult R p T)),
          (if o.1 = S then (solvedPolicy P.charge P.charge_pos P.isFixedPoint).step R p o
            else 0)) ∧
    (∀ R : V, P.spineKilling R = ∑ p : G.Production R,
      spineLaw P.charge P.shares P.solvedCharge R p *
        (solvedPolicy P.charge P.charge_pos P.isFixedPoint).stop R p) ∧
    ∀ (R : V) (p : G.Production R),
      spineLaw P.charge P.shares P.solvedCharge R p = P.shares R p / (G.n R : ℝ) := by
  exact ⟨fun R S => Skeleton.spineKernel_eq_sum_spineLaw_solvedPolicy P R S,
    fun R => Skeleton.spineKilling_eq_sum_spineLaw_solvedPolicy P R,
    fun R p => Skeleton.spineLaw_eq P.charge_pos P.isShareVector.1 P.isFixedPoint R p⟩

/-- **E-II-62(e), concavity and homogeneity** (II.62(e)). On a finite productive skeleton at fixed
positive unnormalised shares `m`: `1/Γ̄` is a concave function of the conductances `(1/γ_p)_p` on
the positive orthant, and scaling the conductances by `t > 0` scales `1/Γ̄` by `t`:
`1/Γ̄(γ/t) = t · 1/Γ̄(γ)`.

Reading: the conductances are `κ` in `G.posOrthant`, with `γ_p = 1/κ_p`, so `1/Γ̄` at `κ` is
`(G.chargedLfp (fun R p => (κ R p)⁻¹) m R)⁻¹`; the homogeneity is stated in the conductances, where
the charge `λγ` has conductances `λ⁻¹ κ`, so the clause's `1/Γ̄(λγ) = (1/λ) · 1/Γ̄(γ)` is the case
`t = 1/λ`. Widened (every `κ`): the homogeneity is stated for every `κ : G.ProdFun`, not only
`κ ∈ G.posOrthant` (at `κ` with a zero entry the charge has a junk value, and the identity still
holds); the concavity is on `G.posOrthant`. -/
theorem concaveOn_inv_chargedLfp {V : Type*} [Fintype V] {G : Skeleton V} {m : G.ProdFun}
    (hm : G.IsUnnormalizedShares m) (hG : G.Productive) :
    (∀ R : V, ConcaveOn ℝ G.posOrthant
      (fun κ : G.ProdFun => (G.chargedLfp (fun R p => (κ R p)⁻¹) m R)⁻¹)) ∧
    ∀ {t : ℝ}, 0 < t → ∀ (κ : G.ProdFun) (R : V),
      (G.chargedLfp (fun R p => ((t • κ) R p)⁻¹) m R)⁻¹ =
        t * (G.chargedLfp (fun R p => (κ R p)⁻¹) m R)⁻¹ := by
  exact ⟨fun R => Skeleton.concaveOn_inv_chargedLfp hm hG R,
    fun ht κ R => Skeleton.inv_chargedLfp_smul m ht κ R⟩

/-- **E-II-62(f)** (II.62(f), the from-zero solve is a fixed point). On a productive skeleton, at a
positive charge and unnormalised shares `m > 0`, the from-zero solve is a nonnegative fixed point of
`Φ_{γ,m}`.

Reading: the from-zero solve is `G.chargedLfp γ m`; unnormalised shares are
`G.IsUnnormalizedShares m` (positive, no normalisation); a nonnegative fixed point is
`G.IsNonnegFixedPoint γ m`. -/
theorem isNonnegFixedPoint_chargedLfp {V : Type*} [Fintype V] (G : Skeleton V)
    (γ m : G.ProdFun) (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hG : G.Productive) :
    G.IsNonnegFixedPoint γ m (G.chargedLfp γ m) := by
  exact ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG

/-- **E-II-62(g)** (II.62(g), every nonnegative fixed point is the from-zero solve). On every
skeleton, at a positive charge and unnormalised shares `m > 0`, every nonnegative fixed point `Γ` of
`Φ_{γ,m}` is the from-zero solve.

Reading: as in `isNonnegFixedPoint_chargedLfp`; no productivity is read (a fixed point, where one
exists, is the solve). -/
theorem chargedLfp_eq_of_isNonnegFixedPoint {V : Type*} [Fintype V] (G : Skeleton V)
    (γ m : G.ProdFun) (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (Γ : V → ℝ) (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    G.chargedLfp γ m = Γ := by
  exact ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint hγ hm hΓ

/-- **E-II-62(h)** (II.62(h), a nonnegative limit of a fair iteration is a fixed point). On a
skeleton, at a positive charge `γ` and unnormalised shares `m > 0`, let the asynchronous
iteration of `Φ_{γ,m}` from a state `x₀` under a fair schedule `U` converge to a vector `z ≥ 0`.
Then `z` is a nonnegative fixed point of `Φ_{γ,m}`.

Reading: the iteration is `G.chargedIter γ m U x₀` (state `t + 1` recomputes the rules of
`U t`), a fair schedule is `Skeleton.IsFair U`; convergence is in the product topology; a
nonnegative fixed point is `G.IsNonnegFixedPoint γ m z`. No sign of `x₀` and no productivity
is read. -/
theorem isNonnegFixedPoint_of_tendsto_chargedIter_fair {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {U : ℕ → Finset V} (hU : Skeleton.IsFair U)
    {x₀ z : V → ℝ} (hz : ∀ S, 0 ≤ z S)
    (hlim : Tendsto (G.chargedIter γ m U x₀) atTop (𝓝 z)) :
    G.IsNonnegFixedPoint γ m z := by
  exact ChargedSolveBracket.isNonnegFixedPoint_of_tendsto_chargedIter hγ hm hU hz hlim

section PathClassAndCollisions

/-! #### II.26(c) — the path class is safe -/

/-- **E-II-26(c)** (II.26(c), the path class is safe). On a productive skeleton whose rules are all
reachable from `s` and whose reach from `s` is in the path class, no cyclic component branches, and
every proper strictly positive law is subcritical (I.42(c)).

Reading: every rule reachable from `s` is `IsPreconditioned s`; the reach in the path class is
`Condensation.IsPathClassFrom G s` (II.D7); "no cyclic component branches" is: no rule lies in a
branching component (`Condensation.IsBranchingComponent`); subcritical is `IsSubcriticalLaw`
(spectral radius of the mean matrix below one). No charge is read. -/
theorem isSubcriticalLaw_of_isPositiveLaw_of_pathClass {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (hG : G.Productive) (hpre : G.IsPreconditioned s)
    (hpc : Condensation.IsPathClassFrom G s) :
    (∀ R, ¬ Condensation.IsBranchingComponent G R) ∧
      ∀ Q : G.ProdFun, G.IsProperLaw Q → G.IsPositiveLaw Q → G.IsSubcriticalLaw Q := by
  exact ⟨Condensation.not_isBranchingComponent_of_isPathClassFrom hpc hpre,
    fun _ hQ hpos => Skeleton.isSubcriticalLaw_of_isPathClassFrom hG hpre hpc hQ hpos⟩

open UnreachedRuleWitness in
/-- **E-II-26(c), witness: every rule reachable is needed** (II.26(c), "`s → a`,
`B → ⟨B⟩⟨B⟩ | b` is in the path class from `s`, and its proper strictly positive law, `1` on
`s → a`, `3/5` on `B → ⟨B⟩⟨B⟩` and `2/5` on `B → b`, is not subcritical (I.42(d))"). The
skeleton `s → a`, `B → ⟨B⟩⟨B⟩ | b` is productive, its reach from `s` is in the
path class, `B` is not reachable from `s`, and its law `1` on `s → a`, `3/5` on `B → ⟨B⟩⟨B⟩`,
`2/5` on `B → b` is proper, strictly positive and not subcritical.

Reading: the skeleton is `UnreachedRuleWitness.graph` (rules `0 = s`, `1 = B`), the law
`UnreachedRuleWitness.law`; "not every rule reachable" is `¬ IsPreconditioned 0`. -/
theorem witness_unreachedRuleGrammar_not_isSubcriticalLaw :
    graph.Productive ∧ Condensation.IsPathClassFrom graph 0 ∧
      ¬ graph.IsPreconditioned 0 ∧ graph.IsProperLaw law ∧ graph.IsPositiveLaw law ∧
      ¬ graph.IsSubcriticalLaw law := by
  exact ⟨productive, isPathClassFrom_zero, not_isPreconditioned, isProperLaw,
    isPositiveLaw, not_isSubcriticalLaw⟩

/-! #### II.54(e) — collisions -/

/-- **E-II-54(e), collisions at every finite law** (II.54(e), "the inequality, the identity and the
equality case hold for every finite law on a countable set and every map"). For a finite measure
`μ` on a countable set with measurable points and any map `y` to a set of images: two independent
draws have the same image with probability `Σ_w μ(y = w)²`; this is at least `Σ_x μ{x}²`, the
probability that they are the same point; and the two are equal iff `y` is injective on the
support `{x | μ{x} > 0}`.

Reading: two independent draws are `μ.prod μ`; "the same image" is the set of pairs
`{p | y p.1 = y p.2}`; the image law is read through the fibres `{x | y x = w}`, so the images
need no measurable structure; the quantities are in `ℝ≥0∞`.

Widened: the identity and the inequality hold at every measure (no finiteness is
read); finiteness enters the equality case only. -/
theorem prod_setOf_comp_eq_tsum_fiber_mul {X W : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsFiniteMeasure μ] (y : X → W) :
    (μ.prod μ) {p | y p.1 = y p.2} = ∑' w, μ {x | y x = w} * μ {x | y x = w} ∧
      ∑' x, μ {x} * μ {x} ≤ ∑' w, μ {x | y x = w} * μ {x | y x = w} ∧
      (∑' x, μ {x} * μ {x} = ∑' w, μ {x | y x = w} * μ {x | y x = w} ↔
        Set.InjOn y {x | 0 < μ {x}}) := by
  exact ⟨Measure.prod_setOf_comp_eq μ μ y, tsum_measure_singleton_mul_le_tsum_fiber_mul μ μ y,
    tsum_measure_singleton_mul_eq_tsum_fiber_mul_iff μ y⟩

/-- **E-II-54(e)** (II.54(e), collisions). Two independent draws from `P` have the same image with
probability `Σ_y P^φ(y)²`, which is at least `Y_2(s)` (II.D7), the probability that they are the
same derivation; the two are equal iff `φ` is injective on the support of `P`. Here `P` is the
derivation law of proper subcritical rows, as every priced law is.

Reading: the section's shared readings; `P = G.derivationMeasure Q hQp s` at rows `Q` that are
proper and subcritical; `φ : G.Derivation s → Y` is any map (no structure on `Y`); two independent
draws are `P.prod P`; `P^φ(y)` is `P {τ | φ τ = y}`; `Y_2(s)` is `G.collisionProbability Q s`;
the support of `P` is `{τ | 0 < P {τ}}`.

Widened: at every proper subcritical rows `Q`, drawn or not; `Y` is any type. -/
theorem collisionProbability_le_tsum_fiber_mul {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V) (Q : G.ProdFun)
    (hQp : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (s : V) {Y : Type*}
    (φ : G.Derivation s → Y) :
    ((G.derivationMeasure Q hQp s).prod (G.derivationMeasure Q hQp s)) {p | φ p.1 = φ p.2} =
        ∑' y, G.derivationMeasure Q hQp s {τ | φ τ = y} *
          G.derivationMeasure Q hQp s {τ | φ τ = y} ∧
      G.collisionProbability Q s ≤ ∑' y, G.derivationMeasure Q hQp s {τ | φ τ = y} *
          G.derivationMeasure Q hQp s {τ | φ τ = y} ∧
      (G.collisionProbability Q s = ∑' y, G.derivationMeasure Q hQp s {τ | φ τ = y} *
          G.derivationMeasure Q hQp s {τ | φ τ = y} ↔
        Set.InjOn φ {τ | 0 < G.derivationMeasure Q hQp s {τ}}) := by
  exact Skeleton.collisionProbability_le_tsum_fiber_mul G Q hQp hsub s φ

end PathClassAndCollisions

section SizeSpreadAndMomentGap

section SizeSpreadAndMomentGap

/-! #### II.6 — witness W-II.6: the relative spread of the size -/

open PathRuleSpreadWitness in
/-- **E-II-6, witness W-II.6(i): the path rule** (II.6, W-II.6(i)). At the unit charge, where `Γ̄`
is the expected size (II.1) and II.6(e) gives the size variance `σ²`, on `S → a⟨S⟩ | b` (its reach
in the path class, II.D7), at every share vector, `σ² = Γ̄(Γ̄ − 1)` and the squared relative spread
is `σ²/Γ̄² = 1 − 1/Γ̄ < 1`.

Reading: the skeleton is `PathRuleSpreadWitness.pathRule` (one rule; production `true` references
the rule once, production `false` is terminal; the skeleton does not record the tokens `a`, `b`);
"at every share vector" is: at every priced grammar `P` on it at the unit charge
(`P.charge = unitCharge`), whose shares are any share vector
(`witness_stayRule_exists_solvedCharge_eq`); `σ²` is the variance of the accumulated unit charge,
the size, under `P.derivationMeasure`; `Γ̄` is `P.solvedCharge ()`. -/
theorem witness_pathRule_spread_lt_one :
    ∀ P : pathRule.PricedGrammar, P.charge = pathRule.unitCharge →
      variance (fun τ : pathRule.Derivation () => τ.pathStat pathRule.unitCharge)
          (P.derivationMeasure ()) = P.solvedCharge () * (P.solvedCharge () - 1) ∧
      variance (fun τ : pathRule.Derivation () => τ.pathStat pathRule.unitCharge)
          (P.derivationMeasure ()) / P.solvedCharge () ^ 2 = 1 - 1 / P.solvedCharge () ∧
      variance (fun τ : pathRule.Derivation () => τ.pathStat pathRule.unitCharge)
          (P.derivationMeasure ()) / P.solvedCharge () ^ 2 < 1 := by
  exact fun P hc => ⟨variance_size_pathRule P hc, spread_pathRule P hc⟩

open PathRuleSpreadWitness in
/-- **E-II-6, witness W-II.6(i): the path class** (II.6, W-II.6(i), "on `S → a⟨S⟩ | b` (its reach
in the path class, II.D7)"). The reach of `S` in `S → a⟨S⟩ | b` is in the path class: every
production of every rule reachable from `S` has at most one reference.

Reading: as `witness_pathRule_spread_lt_one`; the path class of II.D7 is
`Condensation.IsPathClassFrom` at the one rule `()`: `Σ_S c_p(S) ≤ 1` at every production of every
rule of the down-closure of `()`. -/
theorem witness_pathRule_isPathClassFrom :
    Condensation.IsPathClassFrom pathRule () := by
  exact PathRuleSpreadWitness.isPathClassFrom_pathRule

open PathRuleSpreadWitness in
/-- **E-II-6, witness W-II.6(ii): the branching rule** (II.6, W-II.6(ii)). On `S → ⟨S⟩⟨S⟩ | ε`, at
every share vector, `σ² = Γ̄(Γ̄² − 1)` and `σ²/Γ̄² = Γ̄ − 1/Γ̄`.

Reading: as `witness_pathRule_spread_lt_one`, on `PathRuleSpreadWitness.splitRule` (production
`true` references the rule twice). -/
theorem witness_splitRule_spread_eq_sub_inv :
    ∀ P : splitRule.PricedGrammar, P.charge = splitRule.unitCharge →
      variance (fun τ : splitRule.Derivation () => τ.pathStat splitRule.unitCharge)
          (P.derivationMeasure ()) = P.solvedCharge () * (P.solvedCharge () ^ 2 - 1) ∧
      variance (fun τ : splitRule.Derivation () => τ.pathStat splitRule.unitCharge)
          (P.derivationMeasure ()) / P.solvedCharge () ^ 2 =
        P.solvedCharge () - 1 / P.solvedCharge () := by
  exact fun P hc => ⟨variance_size_splitRule P hc, spread_splitRule.1 P hc⟩

open PathRuleSpreadWitness in
/-- **E-II-6, witness W-II.6(iii): unbounded** (II.6, W-II.6(iii)). On the rule `S → ⟨S⟩⟨S⟩ | ε`,
for every bound some share vector takes `σ²/Γ̄²` above it.

Reading: as `witness_splitRule_spread_eq_sub_inv`; "some share vector" is some priced grammar at the
unit charge. -/
theorem witness_splitRule_exists_spread_gt :
    ∀ B : ℝ, ∃ P : splitRule.PricedGrammar, P.charge = splitRule.unitCharge ∧
      B < variance (fun τ : splitRule.Derivation () => τ.pathStat splitRule.unitCharge)
          (P.derivationMeasure ()) / P.solvedCharge () ^ 2 := by
  exact spread_splitRule.2

open PathRuleSpreadWitness in
/-- **E-II-6, witness W-II.6: every share vector and every expected size** (II.6, W-II.6, "at every
share vector"; "On both rules every `Γ̄ > 1` is the expected size at some share vector"). On the
rule `S → ⟨S⟩^k | ε`, `k ≥ 1`, every share vector is the shares of a priced grammar at the unit
charge, and every `Γ̄ > 1` is the expected size of one.

Reading: `PathRuleSpreadWitness.stayRule k` is the rule whose first production references it `k`
times; the path rule is `stayRule 1` (`pathRule`), the branching rule `stayRule 2` (`splitRule`).
Widened: every `k ≥ 1`, not only the two rules. -/
theorem witness_stayRule_exists_solvedCharge_eq (k : ℕ) (hk : 1 ≤ k) :
    (∀ m : (stayRule k).ProdFun, (stayRule k).IsShareVector m →
      ∃ P : (stayRule k).PricedGrammar, P.charge = (stayRule k).unitCharge ∧ P.shares = m) ∧
    ∀ x : ℝ, 1 < x →
      ∃ P : (stayRule k).PricedGrammar, P.charge = (stayRule k).unitCharge ∧
        P.solvedCharge () = x := by
  exact exists_stayRule k hk

/-! #### II.7 — the subcriticality gap at every order -/

/-- **E-II-7, the subcriticality gap at every order** (II.7, "For every left Perron vector `u^pf`
of `M` (I.D25; a reducible `M` included) and every statistic `f`, the linear systems of II.5 and
of this statement pair with `u^pf` into one identity each: `(1 − ρ(M))⟨u^pf, φ^f⟩ = ⟨u^pf, f̄⟩` and
`(1 − ρ(M))⟨u^pf, σ²⟩ = ⟨u^pf, d_V⟩` (II.5), and `(1 − ρ(M))⟨u^pf, cum_k⟩ = ⟨u^pf, b_k⟩` at every
`k ≥ 2`").

Reading: a left Perron vector is `IsLeftPerronVector Q u` (nonnegative, nonzero,
`uᵀ M_Q = ρ(M_Q) uᵀ`; no irreducibility); `ρ(M)` is `realRadius`; `φ^f` is `statMean Q hQ f`,
`f̄(R) = ⟨f⟩_R` is `pricedAvg Q R (f R)`; `σ²` is the variance of `X^f` under the derivation law,
`d_V` is `varSource`; `cum_k` and `b_k` are `cumulantVector` and `partitionSource`
(`cumulantVector_partitionSource_system`). Widened: at every proper subcritical
law `Q`, not only a pricing output. -/
theorem one_sub_realRadius_mul_dotProduct_eq_source {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (u : V → ℝ)
    (hu : G.IsLeftPerronVector Q u) (f : G.ProdFun) :
    (1 - (G.meanMatrix Q).realRadius) * (u ⬝ᵥ G.statMean Q hQ f) =
      u ⬝ᵥ (fun R => G.pricedAvg Q R (f R)) ∧
    (1 - (G.meanMatrix Q).realRadius) *
        (u ⬝ᵥ fun R => variance (fun τ : G.Derivation R => τ.pathStat f)
          (G.derivationMeasure Q hQ R)) =
      u ⬝ᵥ G.varSource Q f (G.statMean Q hQ f) ∧
    ∀ k : ℕ, 2 ≤ k →
      (1 - (G.meanMatrix Q).realRadius) * (u ⬝ᵥ G.cumulantVector Q hQ f k) =
        u ⬝ᵥ G.partitionSource Q hQ f k := by
  exact ⟨Skeleton.one_sub_realRadius_mul_dotProduct_statMean hQ hsub hu f,
    Skeleton.one_sub_realRadius_mul_dotProduct_variance hQ hsub hu f,
    fun _ hk => Skeleton.one_sub_realRadius_mul_dotProduct_cumulantVector hQ hsub hu f hk⟩

/-- **E-II-7, the gap drops out for the accumulated charge** (II.7, "For the accumulated charge,
with I.44(d) at `𝔰 = 1` (`(1 − ρ(M))⟨u^pf, Γ̄⟩ = ⟨u^pf, d⟩`), the gap drops out:
`⟨u^pf, σ²⟩·⟨u^pf, d⟩ = ⟨u^pf, b_2⟩·⟨u^pf, Γ̄⟩`, with `b_2(R) = Γ̄(R)·Gap^m_R(Γ̄(·))`"). At every
priced grammar and every left Perron vector `u^pf` of `M`, with `σ²` the variance of the
accumulated charge: `⟨u^pf, σ²⟩·⟨u^pf, d⟩ = ⟨u^pf, b_2⟩·⟨u^pf, Γ̄⟩`, and the same with `b_2(R)`
written `Γ̄(R)·Gap^m_R(Γ̄(·))`.

Reading: as `cumulantVector_partitionSource_system`; `σ²(R)` is the variance of the accumulated
charge `X^γ` (`pathStat P.charge`) under the derivation law from `R`, `P.derivationMeasure R`, as in
`pricedAvg_prodSolvedCharge_mul_eq_shareAvg` (II.6(e)); `d` is the charge per node `chargePerNode
P.charge P.output`; `Γ̄` is `P.solvedCharge`; `b_2` is `P.partitionSource P.charge 2`; `Gap^m_R` is
`shareGap` at the pricing (`pricedAvg_prodSolvedCharge_mul_eq_shareAvg`). -/
theorem dotProduct_variance_charge_mul_chargePerNode {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (P : G.PricedGrammar) (u : V → ℝ) (hu : G.IsLeftPerronVector P.output u) :
    (u ⬝ᵥ fun R => variance (fun τ : G.Derivation R => τ.pathStat P.charge)
        (P.derivationMeasure R)) * (u ⬝ᵥ G.chargePerNode P.charge P.output) =
      (u ⬝ᵥ P.partitionSource P.charge 2) * (u ⬝ᵥ P.solvedCharge) ∧
    (u ⬝ᵥ fun R => variance (fun τ : G.Derivation R => τ.pathStat P.charge)
        (P.derivationMeasure R)) * (u ⬝ᵥ G.chargePerNode P.charge P.output) =
      (u ⬝ᵥ fun R => P.solvedCharge R *
          G.shareGap P.charge P.shares P.solvedCharge R (P.prodSolvedCharge R)) *
        (u ⬝ᵥ P.solvedCharge) := by
  exact Skeleton.PricedGrammar.dotProduct_variance_charge_mul_chargePerNode G P u hu

end SizeSpreadAndMomentGap

end SizeSpreadAndMomentGap

/-! ### The largest of `N` derivations (II.100)

Readings shared by this section. `Q` is a proper law on a finite skeleton (`G.IsProperLaw Q`), and
the size `|τ|` is `DerivationLaw.nodeCount τ`. In (a)–(c) `Q` is subcritical (`G.IsSubcriticalLaw
Q`), and in (a) safe: also strictly positive (`G.IsPositiveLaw Q`). A sequence of independent draws
from `s` is a point `ω` of the infinite product of the derivation measure, and the largest size
among the first `N` draws is `prefixMax (fun i => nodeCount (ω i)) N`, which is `0` at `N = 0`.
"Almost surely" is `∀ᵐ ω` under that product. From (d) on a critical class is
`DepthTail.IsCriticalClass (G.meanMatrix Q) C`: a communicating class whose block has spectral
radius one. In (e)–(g) `ρ(M_Q) = 1` (`hrad`, the spectral radius of `M_Q` over `ℂ`), no critical
class reaches another (`hNC`, `Matrix.Reachable`: a path of positive length), and every derivation
finishes (`hfin`, total mass one from every rule); a critical law is not subcritical, so its
derivation law is `CriticalSize.derivPMFOfConsistent` at that proof. The `N` independent draws are a
point of the `N`-fold product, and the largest size is `sampleMax nodeCount N ω`. `u C`, `v C` are
the Perron vectors of the block of `C` (`DepthTail.IsClassPerronPair`: positive on `C`, zero off it,
`u · v = 1`), `ut C`, `vt C` the entrance vectors `ũ^C`, `ṽ^C` (`DepthTail.IsEntranceLeft`,
`DepthTail.IsEntranceRight`), and `B_C` is `DepthTail.classConstant`. The size-tail vector `κ^size_R
= Σ_C √(Σ_T ũ^C_T / (π B_C)) ṽ^C_R` is `DepthTail.sizeAmplitude (G.offspringSystem Q hQ.1) u v ut vt
R / √π`. Convergence in law is the convergence of the distribution functions at every real number,
and the Fréchet law of shape `a` with constant `c` is `ProbabilityTheory.frechetMeasure a c`, the
law of `(c / E)^{1/a}` for `E` exponential of rate one (II.M101).
-/

/-- **E-II-100(a)** (II.100(a), a safe law with a cyclic component below the start). Let `Q` be a
safe law and suppose that `s` or a rule it reaches lies in a cyclic component. The size decay rate
`r` from `s` is a positive real number, and almost surely the largest size among the first `N` of a
sequence of independent draws from `s`, divided by `ln N`, tends to `1/r`.

Reading: see the section head; "`s` or a rule it reaches lies in a cyclic component" is the
negation of `Condensation.IsAcyclicBelow G s`; `r` is a real number whose image in the extended
reals is `G.sizeDecayRate Q s`, that is `−𝒫(1)`. -/
theorem ae_tendsto_prefixMax_nodeCount_div_log {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {s : V} (hs : ¬ Condensation.IsAcyclicBelow G s) :
    ∃ r : ℝ, 0 < r ∧ (r : EReal) = G.sizeDecayRate Q s ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => G.derivationMeasure Q hQ s),
        Tendsto (fun N : ℕ =>
          (prefixMax (fun i => DerivationLaw.nodeCount (ω i)) N : ℝ) / Real.log N) atTop
          (𝓝 (1 / r)) := by
  exact Skeleton.ae_tendsto_prefixMax_nodeCount_div_log hQ hpos hsub hs

/-- **E-II-100(b)** (II.100(b), no cyclic component below the start). Let `Q` be a proper
subcritical law and suppose that neither `s` nor any rule it reaches lies in a cyclic component.
Then almost surely the largest size among the first `N` draws, divided by `ln N`, tends to `0`.

Reading: as in (a); the hypothesis is `Condensation.IsAcyclicBelow G s`.

Widened: strict positivity is not read. -/
theorem ae_tendsto_prefixMax_nodeCount_div_log_of_isAcyclicBelow {V : Type*} [Fintype V]
    [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {s : V} (hs : Condensation.IsAcyclicBelow G s) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => G.derivationMeasure Q hQ s),
      Tendsto (fun N : ℕ =>
        (prefixMax (fun i => DerivationLaw.nodeCount (ω i)) N : ℝ) / Real.log N) atTop
        (𝓝 0) := by
  exact Skeleton.ae_tendsto_prefixMax_nodeCount_div_log_of_isAcyclicBelow hQ hsub hs

/-- **E-II-100(c)** (II.100(c), every subcritical law). Let `Q` be a proper subcritical law. From
every rule `s`, almost surely the largest size among the first `N` draws, divided by `N²`, tends to
`0`.

Reading: as in (a), with no hypothesis on the components and none on the sign of a row. -/
theorem ae_tendsto_prefixMax_nodeCount_div_sq {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (s : V) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => G.derivationMeasure Q hQ s),
      Tendsto (fun N : ℕ =>
        (prefixMax (fun i => DerivationLaw.nodeCount (ω i)) N : ℝ) / (N : ℝ) ^ 2) atTop
        (𝓝 0) := by
  exact Skeleton.ae_tendsto_prefixMax_nodeCount_div_sq hQ hsub s

open Classical in
/-- **E-II-100(d)** (II.100(d), when every derivation finishes). Let `Q` be a proper law. Every
derivation finishes, from every rule, exactly when `ρ(M_Q) ≤ 1` and every critical class `C` has,
at one of its rules, a production of positive probability with at least two references into `C`,
counted with multiplicity. In particular every derivation finishes at a subcritical law.

Reading: see the section head; here the spectral radius is not assumed to be one, and a critical
class may reach another. "Every derivation finishes from `R`" is that the mass
`DerivationLaw.mass (G.rowsLaw Q hQ) R` of the finite derivations is one, and the references of `p`
into `C` are `∑ S, if S ∈ C then G.mult R p S else 0`. The last sentence is the second
conjunct. -/
theorem forall_mass_rowsLaw_eq_one_iff_forall_branching {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q) :
    ((∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1) ↔
      spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) ≤ 1 ∧
      ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C → ∃ R ∈ C, ∃ p : G.Production R,
        0 < Q R p ∧ 2 ≤ ∑ S, if S ∈ C then G.mult R p S else 0) ∧
    (G.IsSubcriticalLaw Q → ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1) := by
  exact ⟨Skeleton.forall_mass_rowsLaw_eq_one_iff_forall_branching hQ,
    fun hsub R => Skeleton.mass_rowsLaw_eq_one_of_realRadius_lt_one hQ
      ((Matrix.realRadius_lt_one_iff _).2 hsub) R⟩

/-- **E-II-100(e), the vectors** (II.100(e), the vectors of the constant exist). Let `Q` be a
proper law with `ρ(M_Q) = 1` in which no critical class reaches another and every derivation
finishes. Every critical class `C` has Perron vectors `u^C`, `v^C` and entrance vectors `ũ^C`,
`ṽ^C`.

Reading: see the section head; the vectors come as four families over the sets of rules, with the
properties at every critical class. -/
theorem exists_perronPairs_and_entranceVectors {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hfin : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1)
    (hNC : ∀ C C', DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsCriticalClass (G.meanMatrix Q) C' → C ≠ C' →
      ∀ c ∈ C, ∀ c' ∈ C', ¬ Matrix.Reachable (G.meanMatrix Q) c c') :
    ∃ u v ut vt : Set V → V → ℝ, ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsClassPerronPair (G.meanMatrix Q) C (u C) (v C) ∧
      DepthTail.IsEntranceLeft (G.offspringSystem Q hQ.1) C (u C) (ut C) ∧
      DepthTail.IsEntranceRight (G.offspringSystem Q hQ.1) C (v C) (vt C) := by
  exact Skeleton.exists_perronPairs_and_entranceVectors hQ hfin hrad hNC

/-- **E-II-100(e), the size tail** (II.100(e)). Under the hypotheses of (e) and at any choice of
its vectors, `√n · Q_R(|τ| > n) → κ^size_R` as `n → ∞`, at every rule `R`, where
`κ^size_R = Σ_C √(Σ_T ũ^C_T / (π B_C)) ṽ^C_R`, the sum over the critical classes.

Reading: see the section head; `Q_R(|τ| > n)` is the probability of `{τ | n < |τ|}` under the
derivation law from `R`. -/
theorem tendsto_sqrt_mul_measureReal_lt_nodeCount {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hfin : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1)
    (hNC : ∀ C C', DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsCriticalClass (G.meanMatrix Q) C' → C ≠ C' →
      ∀ c ∈ C, ∀ c' ∈ C', ¬ Matrix.Reachable (G.meanMatrix Q) c c')
    {u v ut vt : Set V → V → ℝ}
    (huv : ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsClassPerronPair (G.meanMatrix Q) C (u C) (v C))
    (hut : ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsEntranceLeft (G.offspringSystem Q hQ.1) C (u C) (ut C))
    (hvt : ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsEntranceRight (G.offspringSystem Q hQ.1) C (v C) (vt C)) (R : V) :
    Tendsto (fun n : ℕ => √(n : ℝ) *
        (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure.real
          {τ | n < DerivationLaw.nodeCount τ}) atTop
      (𝓝 (DepthTail.sizeAmplitude (G.offspringSystem Q hQ.1) u v ut vt R / √Real.pi)) := by
  exact Skeleton.tendsto_sqrt_mul_measureReal_lt_nodeCount hQ hfin hrad hNC huv hut hvt R

/-- **E-II-100(e), where the constant is positive** (II.100(e)). Under the hypotheses of (e),
`κ^size_R > 0` exactly when `R` reaches a critical class.

Reading: see the section head; a rule of a critical class is joined to every rule of the class,
itself included, by a path of positive length (`Matrix.IsClass`). `κ^size_R` is
`sizeAmplitude … R / √π`, and the statement reads the factor `sizeAmplitude … R`, of the same
sign. -/
theorem sizeAmplitude_offspringSystem_pos_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hfin : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1)
    (hNC : ∀ C C', DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsCriticalClass (G.meanMatrix Q) C' → C ≠ C' →
      ∀ c ∈ C, ∀ c' ∈ C', ¬ Matrix.Reachable (G.meanMatrix Q) c c')
    {u v ut vt : Set V → V → ℝ}
    (huv : ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsClassPerronPair (G.meanMatrix Q) C (u C) (v C))
    (hut : ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsEntranceLeft (G.offspringSystem Q hQ.1) C (u C) (ut C))
    (hvt : ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsEntranceRight (G.offspringSystem Q hQ.1) C (v C) (vt C)) (R : V) :
    0 < DepthTail.sizeAmplitude (G.offspringSystem Q hQ.1) u v ut vt R ↔
      ∃ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C ∧
        ∃ c ∈ C, Matrix.Reachable (G.meanMatrix Q) R c := by
  exact Skeleton.sizeAmplitude_offspringSystem_pos_iff hQ hfin hrad hNC huv hut hvt R

/-- **E-II-100(f), the distribution function** (II.100(f), first sentence). Under the hypotheses of
(e), at every rule `R` and every `x > 0`, the probability that the largest size of `N` independent
draws from `R` is at most `x N²` tends to `exp(−κ^size_R/√x)` as `N → ∞`.

Reading: see the section head. At a rule that reaches no critical class `κ^size_R = 0`, and the
limit is `1`. -/
theorem tendsto_measureReal_sampleMax_nodeCount_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hfin : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1)
    (hNC : ∀ C C', DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsCriticalClass (G.meanMatrix Q) C' → C ≠ C' →
      ∀ c ∈ C, ∀ c' ∈ C', ¬ Matrix.Reachable (G.meanMatrix Q) c c')
    {u v ut vt : Set V → V → ℝ}
    (huv : ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsClassPerronPair (G.meanMatrix Q) C (u C) (v C))
    (hut : ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsEntranceLeft (G.offspringSystem Q hQ.1) C (u C) (ut C))
    (hvt : ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsEntranceRight (G.offspringSystem Q hQ.1) C (v C) (vt C)) (R : V) {x : ℝ}
    (hx : 0 < x) :
    Tendsto (fun N : ℕ => (Measure.pi fun _ : Fin N =>
        (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure).real
          {ω | (sampleMax DerivationLaw.nodeCount N ω : ℝ) ≤ x * (N : ℝ) ^ 2}) atTop
      (𝓝 (Real.exp (-(DepthTail.sizeAmplitude (G.offspringSystem Q hQ.1) u v ut vt R /
        √Real.pi / √x)))) := by
  exact Skeleton.tendsto_measureReal_sampleMax_nodeCount_le hQ hfin hrad hNC huv hut hvt R hx

/-- **E-II-100(f), the limit law** (II.100(f), second sentence). Under the hypotheses of (e), at a
rule `R` that reaches a critical class, the largest size of `N` independent draws from `R`, divided
by `N²`, converges in law to the Fréchet law of shape `1/2` with constant `κ^size_R`.

Reading: see the section head; the distribution functions converge at every real `x`. -/
theorem tendsto_cdf_sampleMax_nodeCount {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hfin : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1)
    (hNC : ∀ C C', DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsCriticalClass (G.meanMatrix Q) C' → C ≠ C' →
      ∀ c ∈ C, ∀ c' ∈ C', ¬ Matrix.Reachable (G.meanMatrix Q) c c')
    {u v ut vt : Set V → V → ℝ}
    (huv : ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsClassPerronPair (G.meanMatrix Q) C (u C) (v C))
    (hut : ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsEntranceLeft (G.offspringSystem Q hQ.1) C (u C) (ut C))
    (hvt : ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsEntranceRight (G.offspringSystem Q hQ.1) C (v C) (vt C)) {R : V}
    (hR : ∃ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C ∧
      ∃ c ∈ C, Matrix.Reachable (G.meanMatrix Q) R c) (x : ℝ) :
    Tendsto (fun N : ℕ => cdf ((Measure.pi fun _ : Fin N =>
        (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure).map
          fun ω => (sampleMax DerivationLaw.nodeCount N ω : ℝ) / (N : ℝ) ^ 2) x) atTop
      (𝓝 (cdf (frechetMeasure (1 / 2)
        (DepthTail.sizeAmplitude (G.offspringSystem Q hQ.1) u v ut vt R / √Real.pi)) x)) := by
  exact Skeleton.tendsto_cdf_sampleMax_nodeCount hQ hfin hrad hNC huv hut hvt hR x

/-- **E-II-100(f), one critical class** (II.100(f), third sentence). Let `Q` be a proper law with
`ρ(M_Q) = 1` at which every derivation finishes, with exactly one critical class `C`, and let `R`
reach `C`. Then `κ^size_R = ṽ_R √(Σ_T ũ_T / (π B_C)) > 0`, and the largest size of `N` independent
draws from `R`, divided by `N²`, converges in law to the Fréchet law of shape `1/2` with constant
`κ^size_R`.

Reading: see the section head; "exactly one critical class" is `hC` with `hone`; the vectors `u`,
`v`, `ut`, `vt` are those of `C`. No condition is put on the sizes: `C` may be size-periodic. -/
theorem tendsto_cdf_sampleMax_nodeCount_of_forall_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hfin : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1) {C : Set V}
    (hC : DepthTail.IsCriticalClass (G.meanMatrix Q) C)
    (hone : ∀ C', DepthTail.IsCriticalClass (G.meanMatrix Q) C' → C' = C) {u v ut vt : V → ℝ}
    (huv : DepthTail.IsClassPerronPair (G.meanMatrix Q) C u v)
    (hut : DepthTail.IsEntranceLeft (G.offspringSystem Q hQ.1) C u ut)
    (hvt : DepthTail.IsEntranceRight (G.offspringSystem Q hQ.1) C v vt) {R : V}
    (hR : ∃ c ∈ C, Matrix.Reachable (G.meanMatrix Q) R c) :
    0 < vt R * √((∑ T, ut T) /
      (Real.pi * DepthTail.classConstant (G.offspringSystem Q hQ.1) u v)) ∧
    ∀ x : ℝ, Tendsto (fun N : ℕ => cdf ((Measure.pi fun _ : Fin N =>
        (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure).map
          fun ω => (sampleMax DerivationLaw.nodeCount N ω : ℝ) / (N : ℝ) ^ 2) x) atTop
      (𝓝 (cdf (frechetMeasure (1 / 2)
        (vt R * √((∑ T, ut T) /
          (Real.pi * DepthTail.classConstant (G.offspringSystem Q hQ.1) u v)))) x)) := by
  exact Skeleton.tendsto_cdf_sampleMax_nodeCount_of_forall_eq hQ hfin hrad hC hone huv hut hvt hR

/-- **E-II-100(g)** (II.100(g), no multiple of `ln N`). Under the hypotheses of (e), at a rule `R`
that reaches a critical class, for every real `K` the probability that the largest size of `N`
independent draws from `R` is at most `K ln N` tends to `0`.

Reading: see the section head. -/
theorem tendsto_measureReal_sampleMax_nodeCount_le_mul_log {V : Type*} [Fintype V]
    [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hfin : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1)
    (hNC : ∀ C C', DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsCriticalClass (G.meanMatrix Q) C' → C ≠ C' →
      ∀ c ∈ C, ∀ c' ∈ C', ¬ Matrix.Reachable (G.meanMatrix Q) c c')
    {u v ut vt : Set V → V → ℝ}
    (huv : ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsClassPerronPair (G.meanMatrix Q) C (u C) (v C))
    (hut : ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsEntranceLeft (G.offspringSystem Q hQ.1) C (u C) (ut C))
    (hvt : ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsEntranceRight (G.offspringSystem Q hQ.1) C (v C) (vt C)) {R : V}
    (hR : ∃ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C ∧
      ∃ c ∈ C, Matrix.Reachable (G.meanMatrix Q) R c) (K : ℝ) :
    Tendsto (fun N : ℕ => (Measure.pi fun _ : Fin N =>
        (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure).real
          {ω | (sampleMax DerivationLaw.nodeCount N ω : ℝ) ≤ K * Real.log N}) atTop
      (𝓝 0) := by
  exact Skeleton.tendsto_measureReal_sampleMax_nodeCount_le_mul_log hQ hfin hrad hNC huv hut hvt
    hR K

/-- **E-II-100, witness W-II.100** (II.100(f), a size-periodic critical class). On
`o → ⟨o⟩⟨o⟩ | a` at even odds every derivation has an odd number of nodes, and the largest size of
`N` independent draws, divided by `N²`, converges in law to the Fréchet law of shape `1/2` with
constant `√(2/π)`.

Reading: the skeleton and law are `CriticalPair.branchOrHalt` and `CriticalPair.branchOrHaltLaw`;
properness and finishing are the proofs inside the statement. The two sentences are the two
conjuncts. -/
theorem witness_branchOrHalt_tendsto_cdf_sampleMax :
    (∀ τ : CriticalPair.branchOrHalt.Derivation (), Odd (DerivationLaw.nodeCount τ)) ∧
    ∀ x : ℝ, Tendsto (fun N : ℕ => cdf ((Measure.pi fun _ : Fin N =>
        (CriticalSize.derivPMFOfConsistent (CriticalPair.branchOrHalt.rowsLaw
          CriticalPair.branchOrHaltLaw CriticalPair.isProperLaw_branchOrHaltLaw)
          LargestDerivationWitness.mass_branchOrHaltLaw ()).toMeasure).map
          fun ω => (sampleMax DerivationLaw.nodeCount N ω : ℝ) / (N : ℝ) ^ 2) x) atTop
      (𝓝 (cdf (frechetMeasure (1 / 2) √(2 / Real.pi)) x)) := by
  exact ⟨LargestDerivationWitness.odd_nodeCount_branchOrHalt,
    LargestDerivationWitness.tendsto_cdf_sampleMax_branchOrHalt⟩

/-- **E-II-100, witness W-II.100′, the grammar** (II.100(f), a critical class that reaches
another). On the grammar and the law of W-I.59, `A → ⟨A⟩⟨A⟩ | ⟨C⟩ | a` at `(1/2, 1/4, 1/4)` and
`C → ⟨C⟩⟨C⟩ | c` at `(1/2, 1/2)`: the law is proper and strictly positive with `ρ(M_Q) = 1`, every
derivation finishes, and the critical class `{A}` reaches the critical class `{C}`.

Reading: the skeleton and law are `CriticalChainWitness.criticalChain` and
`CriticalChainWitness.criticalChainLaw`, with `A = 0` and `C = 1`. Every hypothesis of (e) but one
holds, and the one that fails is that no critical class reaches another. -/
theorem witness_criticalChain_criticalClass_reaches_criticalClass :
    CriticalChainWitness.criticalChain.IsPositiveLaw CriticalChainWitness.criticalChainLaw ∧
      spectralRadius ℂ ((CriticalChainWitness.criticalChain.meanMatrix
        CriticalChainWitness.criticalChainLaw).map Complex.ofReal) = 1 ∧
      (∀ R, DerivationLaw.mass (CriticalChainWitness.criticalChain.rowsLaw
        CriticalChainWitness.criticalChainLaw
        CriticalChainWitness.isProperLaw_criticalChainLaw) R = 1) ∧
      (∀ R, DepthTail.IsCriticalClass (CriticalChainWitness.criticalChain.meanMatrix
        CriticalChainWitness.criticalChainLaw) {R}) ∧
      Matrix.Reachable (CriticalChainWitness.criticalChain.meanMatrix
        CriticalChainWitness.criticalChainLaw) 0 1 := by
  exact ⟨CriticalChainWitness.isPositiveLaw_criticalChainLaw,
    CriticalChainWitness.spectralRadius_criticalChainLaw,
    LargestDerivationWitness.mass_criticalChainLaw,
    CriticalChainWitness.isCriticalClass_criticalChainLaw,
    CriticalChainWitness.reachable_criticalChainLaw.1⟩

/-- **E-II-100, witness W-II.100′, the size tail** (II.100(f)). On the grammar of W-II.100′,
`n^{1/4} · Q_A(|τ| > n) → 2^{−1/4}/Γ(3/4)`.

Reading: as in the preceding statement; `A` is the rule `0`. -/
theorem witness_criticalChain_tendsto_rpow_mul_sizeTail :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ) * (CriticalSize.derivPMFOfConsistent
        (CriticalChainWitness.criticalChain.rowsLaw CriticalChainWitness.criticalChainLaw
          CriticalChainWitness.isProperLaw_criticalChainLaw)
        LargestDerivationWitness.mass_criticalChainLaw 0).toMeasure.real
          {τ | n < DerivationLaw.nodeCount τ}) atTop
      (𝓝 (2 ^ (-(1 / 4) : ℝ) / Real.Gamma (3 / 4))) := by
  exact LargestDerivationWitness.tendsto_rpow_mul_measureReal_lt_nodeCount

/-- **E-II-100, witness W-II.100′, the largest derivation** (II.100(f)). On the grammar of
W-II.100′ the largest size of `N` independent draws from `A`, divided by `N⁴`, converges in law to
the Fréchet law of shape `1/4` with constant `2^{−1/4}/Γ(3/4)`; and for every real `x` the
probability that the largest size is at most `x N²` tends to `0`, so that (f) fails at `A`.

Reading: as in the preceding statements; the two sentences are the two conjuncts. -/
theorem witness_criticalChain_sampleMax_order_pow_four :
    (∀ x : ℝ, Tendsto (fun N : ℕ => cdf ((Measure.pi fun _ : Fin N =>
        (CriticalSize.derivPMFOfConsistent (CriticalChainWitness.criticalChain.rowsLaw
          CriticalChainWitness.criticalChainLaw
          CriticalChainWitness.isProperLaw_criticalChainLaw)
          LargestDerivationWitness.mass_criticalChainLaw 0).toMeasure).map
          fun ω => (sampleMax DerivationLaw.nodeCount N ω : ℝ) / (N : ℝ) ^ 4) x) atTop
      (𝓝 (cdf (frechetMeasure (1 / 4) (2 ^ (-(1 / 4) : ℝ) / Real.Gamma (3 / 4))) x))) ∧
    ∀ x : ℝ, Tendsto (fun N : ℕ => (Measure.pi fun _ : Fin N =>
        (CriticalSize.derivPMFOfConsistent (CriticalChainWitness.criticalChain.rowsLaw
          CriticalChainWitness.criticalChainLaw
          CriticalChainWitness.isProperLaw_criticalChainLaw)
          LargestDerivationWitness.mass_criticalChainLaw 0).toMeasure).real
          {ω | (sampleMax DerivationLaw.nodeCount N ω : ℝ) ≤ x * (N : ℝ) ^ 2}) atTop
      (𝓝 0) := by
  exact ⟨LargestDerivationWitness.tendsto_cdf_sampleMax_criticalChain,
    LargestDerivationWitness.tendsto_measureReal_sampleMax_criticalChain_le⟩

/-- **E-II-100, witness W-II.100″** (II.100(a) needs a strictly positive law). On `A → ⟨A⟩ | a` at
`(0, 1)`: the law is proper and subcritical, `A` lies in a cyclic component, and almost surely the
largest size among the first `N` of a sequence of independent draws, divided by `ln N`, tends to
`0`, and so to `1/r` for no real `r > 0`.

Reading: the skeleton and law are `BottleneckWitness.loopExit` and
`LargestDerivationWitness.deadLoopLaw`; properness is the proof inside the statement. Every
hypothesis of (a) but strict positivity holds. -/
theorem witness_loopExit_ae_tendsto_prefixMax_div_log_zero :
    BottleneckWitness.loopExit.IsSubcriticalLaw LargestDerivationWitness.deadLoopLaw ∧
      ¬ Condensation.IsAcyclicBelow BottleneckWitness.loopExit () ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => BottleneckWitness.loopExit.derivationMeasure
          LargestDerivationWitness.deadLoopLaw LargestDerivationWitness.isProperLaw_deadLoopLaw ()),
        Tendsto (fun N : ℕ =>
          (prefixMax (fun i => DerivationLaw.nodeCount (ω i)) N : ℝ) / Real.log N) atTop
          (𝓝 0) := by
  exact ⟨LargestDerivationWitness.isSubcriticalLaw_deadLoopLaw,
    LargestDerivationWitness.not_isAcyclicBelow_loopExit,
    LargestDerivationWitness.ae_tendsto_prefixMax_deadLoopLaw⟩

/-! #### II.100(h), (i) — any number of critical classes, and laws that may not finish

Readings shared by this section, beyond those of the II.100 head. `Q` is any proper law on a finite
skeleton; `q_R` is `G.extinctionVector Q R`, the probability that a derivation from `R` finishes.
For `q_R > 0` the law `Q_R` conditioned on finishing is `G.conditionedDerivPMF Q hQ R hR`. The `N`
independent derivations are a point `ω` of the `N`-fold product of that law, and the largest size is
`sampleMax nodeCount N ω`; the almost sure statement is on the infinite product, with `prefixMax`.
The critical height `k = height_cr(R)` is `G.criticalHeight Q R` and the size constant `c^size_R` is
`G.sizeConstant Q hQ R` (I.62(b), (g)); `2^{−k}` is written `((2 : ℝ) ^ k)⁻¹`, and
`κ^size_R = c^size_R / Γ(1 − 2^{−k})`. -/

/-- **E-II-100(h), the conditioned law** (II.100(h)). Let `Q` be a proper law and `q_R > 0`. Under
`Q_R` conditioned on finishing a derivation `τ` has the probability `Q(τ) / q_R`; where `q_R = 1`
this is `Q(τ)`, so the conditioned law is `Q_R` itself.

Reading: see the section head; `Q(τ)`, the product of the probabilities of the productions of `τ`,
is `τ.prob Q`. -/
theorem conditionedDerivPMF_apply_and_apply_of_finishes {V : Type*} [Fintype V]
    {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {R : V}
    (hR : 0 < G.extinctionVector Q R) :
    (∀ τ : G.Derivation R,
      G.conditionedDerivPMF Q hQ R hR τ = ENNReal.ofReal (τ.prob Q / G.extinctionVector Q R)) ∧
    (G.extinctionVector Q R = 1 → ∀ τ : G.Derivation R,
      G.conditionedDerivPMF Q hQ R hR τ = ENNReal.ofReal (τ.prob Q)) := by
  exact ⟨conditionedDerivPMF_apply hQ hR,
    fun h => conditionedDerivPMF_apply_of_extinctionVector_eq_one hQ h⟩

/-- **E-II-100(h), the constant** (II.100(h)). At a rule with `k = height_cr(R) ≥ 1`,
`κ^size_R = c^size_R / Γ(1 − 2^{−k}) > 0`. Where every derivation finishes and no critical class
reaches another it is the `κ^size_R` of (e), `Σ_C √(Σ_T ũ^C_T / (π B_C)) ṽ^C_R`.

Reading: see the section head and the II.100 head; "every derivation finishes" is `q_R = 1` at every
rule. -/
theorem sizeConstant_div_Gamma_pos_and_eq_sizeAmplitude {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {R : V}
    (hk : 1 ≤ G.criticalHeight Q R) :
    0 < G.sizeConstant Q hQ R / Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹) ∧
    ((∀ S, G.extinctionVector Q S = 1) →
      (∀ C C', DepthTail.IsCriticalClass (G.meanMatrix Q) C →
        DepthTail.IsCriticalClass (G.meanMatrix Q) C' → C ≠ C' →
        ∀ c ∈ C, ∀ c' ∈ C', ¬ Matrix.Reachable (G.meanMatrix Q) c c') →
      ∀ u v ut vt : Set V → V → ℝ,
      (∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
        DepthTail.IsClassPerronPair (G.meanMatrix Q) C (u C) (v C)) →
      (∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
        DepthTail.IsEntranceLeft (G.offspringSystem Q hQ.1) C (u C) (ut C)) →
      (∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
        DepthTail.IsEntranceRight (G.offspringSystem Q hQ.1) C (v C) (vt C)) →
      G.sizeConstant Q hQ R / Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹) =
        DepthTail.sizeAmplitude (G.offspringSystem Q hQ.1) u v ut vt R / √Real.pi) := by
  exact ⟨sizeConstant_div_Gamma_pos hQ hk, fun hfin hNC _ _ _ _ huv hut hvt =>
    sizeConstant_div_Gamma_eq_sizeAmplitude_div_sqrt_pi hQ hfin hNC huv hut hvt hk⟩

/-- **E-II-100(h), the size tail** (II.100(h)). At a rule with `k = height_cr(R) ≥ 1`, `n^{2^{−k}}`
times the probability of `|τ_1| > n` tends to `κ^size_R` as `n → ∞`, `τ_1` drawn from `Q_R`
conditioned on finishing.

Reading: see the section head. -/
theorem tendsto_rpow_mul_measureReal_lt_nodeCount_of_criticalHeight {V : Type*} [Fintype V]
    [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {R : V}
    (hR : 0 < G.extinctionVector Q R) (hk : 1 ≤ G.criticalHeight Q R) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹ *
      (G.conditionedDerivPMF Q hQ R hR).toMeasure.real {τ | n < DerivationLaw.nodeCount τ}) atTop
      (𝓝 (G.sizeConstant Q hQ R /
        Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹))) := by
  exact Skeleton.tendsto_rpow_mul_measureReal_lt_nodeCount hQ hk

/-- **E-II-100(h), the largest derivation** (II.100(h)). At a rule with `k = height_cr(R) ≥ 1` let
`τ_1, …, τ_N` be independent draws from `Q_R` conditioned on finishing. As `N → ∞`,
`max_{i≤N} |τ_i| ≤ x N^{2^k}` has a probability tending to `exp(−κ^size_R x^{−2^{−k}})` at every
`x > 0`; `max_{i≤N} |τ_i| / N^{2^k}` converges in law to the Fréchet law of shape `2^{−k}` with
constant `κ^size_R`; and `max_{i≤N} |τ_i| ≤ K ln N` has a probability tending to zero for every real
`K`.

Reading: see the section head and the II.100 head; the three sentences are the three conjuncts, and
the distribution functions converge at every real `x`. -/
theorem tendsto_sampleMax_nodeCount_of_criticalHeight {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {R : V}
    (hR : 0 < G.extinctionVector Q R) (hk : 1 ≤ G.criticalHeight Q R) :
    (∀ x : ℝ, 0 < x → Tendsto (fun N : ℕ =>
        (Measure.pi fun _ : Fin N => (G.conditionedDerivPMF Q hQ R hR).toMeasure).real
          {ω | (sampleMax DerivationLaw.nodeCount N ω : ℝ) ≤
            x * (N : ℝ) ^ 2 ^ G.criticalHeight Q R}) atTop
      (𝓝 (Real.exp (-(G.sizeConstant Q hQ R /
        Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹) *
          x ^ (-((2 : ℝ) ^ G.criticalHeight Q R)⁻¹)))))) ∧
    (∀ x : ℝ, Tendsto (fun N : ℕ =>
        cdf ((Measure.pi fun _ : Fin N => (G.conditionedDerivPMF Q hQ R hR).toMeasure).map
          fun ω => (sampleMax DerivationLaw.nodeCount N ω : ℝ) /
            (N : ℝ) ^ 2 ^ G.criticalHeight Q R) x) atTop
      (𝓝 (cdf (frechetMeasure ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹
        (G.sizeConstant Q hQ R /
          Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹))) x))) ∧
    ∀ K : ℝ, Tendsto (fun N : ℕ =>
        (Measure.pi fun _ : Fin N => (G.conditionedDerivPMF Q hQ R hR).toMeasure).real
          {ω | (sampleMax DerivationLaw.nodeCount N ω : ℝ) ≤ K * Real.log N}) atTop (𝓝 0) := by
  exact ⟨fun _ hx => tendsto_measureReal_sampleMax_nodeCount_le_of_criticalHeight hQ hk hx,
    tendsto_cdf_sampleMax_nodeCount_of_criticalHeight hQ hk,
    tendsto_measureReal_sampleMax_nodeCount_le_mul_log_of_criticalHeight hQ hk⟩

/-- **E-II-100(h), critical height zero** (II.100(h), last sentence). Let `q_R > 0` and
`height_cr(R) = 0`, and let `τ_1, τ_2, …` be independent draws from `Q_R` conditioned on finishing.
Then `𝔼 e^{t|τ_1|} < ∞` for some `t > 0`, and for some `K`, almost surely
`max_{i≤N} |τ_i| ≤ K ln N` from some `N` on.

Reading: see the section head; the expectation is the integral in `[0, ∞]`, and `K > 0`. -/
theorem exists_exp_moment_and_ae_prefixMax_le_of_criticalHeight_zero {V : Type*} [Fintype V]
    [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {R : V}
    (hR : 0 < G.extinctionVector Q R) (hk : G.criticalHeight Q R = 0) :
    (∃ t : ℝ, 0 < t ∧ ∫⁻ τ, ENNReal.ofReal (Real.exp (t * DerivationLaw.nodeCount τ))
      ∂(G.conditionedDerivPMF Q hQ R hR).toMeasure ≠ ⊤) ∧
    ∃ K : ℝ, 0 < K ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (G.conditionedDerivPMF Q hQ R hR).toMeasure),
        ∀ᶠ N : ℕ in atTop,
          (prefixMax (fun i => DerivationLaw.nodeCount (ω i)) N : ℝ) ≤ K * Real.log N := by
  exact ⟨exists_lintegral_exp_nodeCount_ne_top_of_criticalHeight_eq_zero hQ hR hk,
    exists_ae_prefixMax_nodeCount_le_mul_log hQ hR hk⟩

/-- **E-II-100(i)** (II.100(i), the size period and the span). At a proper law that is positive at
every production, the size period of a critical class `C` that finishes surely is its span `ϖ_C`.

Reading: see the section head; the size period is `sizePeriod (G.sizeSupport Q R)` at any rule `R`
of `C` (I.62(a)), and `ϖ_C` is `G.componentReturnSpan C`, the greatest common divisor of the sizes
of the completed returns at the rules of `C` (II.D12). -/
theorem sizePeriod_eq_componentReturnSpan_of_mem_class {V : Type*} [Fintype V]
    [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) {C : Finset V} (hC : G.IsFinishingCriticalClass Q (C : Set V))
    {R : V} (hR : R ∈ C) : sizePeriod (G.sizeSupport Q R) = G.componentReturnSpan C := by
  exact Skeleton.sizePeriod_eq_componentReturnSpan_of_isFinishingCriticalClass hQ hpos hC hR

/-- **E-II-100, witness W-II.100′, read through (h)** (II.100, "What the conditions do"). On the
grammar of W-II.100′, `A → ⟨A⟩⟨A⟩ | ⟨C⟩ | a` at `(1/2, 1/4, 1/4)` and `C → ⟨C⟩⟨C⟩ | c` at
`(1/2, 1/2)`: every rule finishes with probability one, `height_cr(A) = 2` and
`c^size_A = 2^{−1/4}`. So W-II.100′ is (h) at `k = 2`: the order `N^{2^k}` is `N⁴` and
`κ^size_A = 2^{−1/4}/Γ(3/4)`.

Reading: see the section head; `A = 0` and `C = 1`. -/
theorem witness_criticalChain_criticalHeight_two :
    (∀ R, CriticalChainWitness.criticalChain.extinctionVector
      CriticalChainWitness.criticalChainLaw R = 1) ∧
    CriticalChainWitness.criticalChain.criticalHeight CriticalChainWitness.criticalChainLaw 0 = 2 ∧
    CriticalChainWitness.criticalChain.sizeConstant CriticalChainWitness.criticalChainLaw
      CriticalChainWitness.isProperLaw_criticalChainLaw 0 = (2 : ℝ) ^ (-(1 / 4) : ℝ) := by
  exact ⟨CriticalChainSizeLawWitness.extinctionVector_criticalChainLaw,
    CriticalChainSizeLawWitness.criticalHeight_criticalChain,
    CriticalChainSizeLawWitness.sizeConstant_criticalChain⟩

/-- **E-II-100, witness W-II.100‴** (II.100(i) needs a law positive at every production). On
`A → ⟨A⟩⟨A⟩ | e | ⟨x⟩` at `(1/2, 1/2, 0)`, where `x` has terminal productions only: the law is
proper, `{A}` is a critical class that finishes surely, its size period is two, and its span is one.

Reading: see the section head; `A = 0` and `x = 1`, and the law is `besideLaw 0`. In the skeleton
`x` has three terminal productions, at probability `1/3` each. -/
theorem witness_branchBeside_sizePeriod_ne_span :
    SizePeriodBelowWitness.branchBeside.IsProperLaw (SizePeriodBelowWitness.besideLaw 0) ∧
    SizePeriodBelowWitness.branchBeside.IsFinishingCriticalClass
      (SizePeriodBelowWitness.besideLaw 0) {0} ∧
    sizePeriod (SizePeriodBelowWitness.branchBeside.sizeSupport
      (SizePeriodBelowWitness.besideLaw 0) 0) = 2 ∧
    SizePeriodBelowWitness.branchBeside.componentReturnSpan {0} = 1 := by
  exact ⟨SizePeriodBelowWitness.isProperLaw_besideLaw le_rfl one_half_pos.le,
    SizePeriodBelowWitness.isFinishingCriticalClass_branchBeside le_rfl one_half_pos.le,
    SizePeriodBelowWitness.sizePeriod_besideLaw_zero,
    SizePeriodBelowWitness.componentReturnSpan_branchBeside⟩

/-! ### The number of distinct derivations and words at a critical law (II.160)

Readings shared by this section. The setting is that of II.100(e): `Q` is a proper law on a finite
skeleton (`hQ`) with `ρ(M_Q) = 1` (`hrad`) at which every derivation finishes (`hfin`) and no
critical class reaches another (`hNC`), and clause (c) asks neither `hrad` nor `hNC`; a critical
class is `DepthTail.IsCriticalClass (G.meanMatrix Q) C`, and "reaches" is `Matrix.Reachable`, a path
of positive length. The derivation law from `R` is `CriticalSize.derivPMFOfConsistent` at the proof
`hfin`. `N` independent draws are a point `ω` of the `N`-fold product, and `distinctCount ω` is the
number of distinct values among them; a sequence of independent draws is a point `ω` of the infinite
product, and `distinctCountUpto N ω` is the number of distinct values among its first `N` entries.
"In mean" is the integral of the first, "almost surely" is `∀ᵐ ω` for the second. The images of the
draws under a map `φ` are `φ ∘ ω`; the words of the draws are the images under the yield map
`Skeleton.BodyAssignment.yield` of a body assignment. "From some `N` on" is `∀ᶠ N in atTop`; there
`ln N > 0`.
-/

open ProbabilityTheory.Occupancy in
/-- **E-II-160(a)** (II.160(a), derivations). Let `Q` be a proper law with `ρ(M_Q) = 1` at which
every derivation finishes and no critical class reaches another, and let `R` reach a critical class.
There are `a, b > 0` such that from some `N` on the number of distinct derivations among `N`
independent draws from `R` is at least `a N / √(ln N)` and at most `b N / √(ln N)`: in mean, and
almost surely along one sequence of draws.

Reading: see the section head; a rule of a critical class reaches that class. The two conjuncts
after the signs are the statement in mean and the almost-sure statement. -/
theorem exists_distinctCount_between_div_sqrt_log {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hfin : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1)
    (hNC : ∀ C C', DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsCriticalClass (G.meanMatrix Q) C' → C ≠ C' →
      ∀ c ∈ C, ∀ c' ∈ C', ¬ Matrix.Reachable (G.meanMatrix Q) c c') {R : V}
    (hR : ∃ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C ∧
      ∃ c ∈ C, Matrix.Reachable (G.meanMatrix Q) R c) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (∀ᶠ N : ℕ in atTop,
        a * (N / √(Real.log N)) ≤ ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N =>
          (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure) ∧
        ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N =>
          (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure)
            ≤ b * (N / √(Real.log N))) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ =>
          (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure),
        ∀ᶠ N : ℕ in atTop, a * (N / √(Real.log N)) ≤ distinctCountUpto N ω ∧
          distinctCountUpto N ω ≤ b * (N / √(Real.log N)) := by
  exact Skeleton.exists_distinctCount_between_div_sqrt_log hQ hfin hrad hNC hR

open ProbabilityTheory.Occupancy in
/-- **E-II-160(b)** (II.160(b), images and words). Under the hypotheses of (a) there are `a, b > 0`
such that for every map `φ` of the derivations from `R`: from some `N` on the number of distinct
images of `N` independent draws is at most `b N / √(ln N)`, in mean and almost surely; and if at
most `K` derivations of positive probability share an image, then from some `N` on it is at least
`(a / K) N / √(ln N)`, in mean and almost surely.

Reading: see the section head; the constants do not depend on the map. "At most `K` derivations of
positive probability share an image" is `BoundedFibers φ P K`, with `P` the derivation law from `R`.
At the yield map of a body assignment the images are words, and the hypothesis is that every word
has at most `K` derivations of positive probability from `R`. The set of images carries no
structure. -/
theorem exists_distinctCount_comp_between_div_sqrt_log {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hfin : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1)
    (hNC : ∀ C C', DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsCriticalClass (G.meanMatrix Q) C' → C ≠ C' →
      ∀ c ∈ C, ∀ c' ∈ C', ¬ Matrix.Reachable (G.meanMatrix Q) c c') {R : V}
    (hR : ∃ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C ∧
      ∃ c ∈ C, Matrix.Reachable (G.meanMatrix Q) R c) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ {Y : Type*} (φ : G.Derivation R → Y),
      ((∀ᶠ N : ℕ in atTop, ∫ ω, ((distinctCount (φ ∘ ω) : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N =>
          (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure)
            ≤ b * (N / √(Real.log N))) ∧
        ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ =>
            (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure),
          ∀ᶠ N : ℕ in atTop, distinctCountUpto N (φ ∘ ω) ≤ b * (N / √(Real.log N))) ∧
      ∀ K : ℕ, BoundedFibers φ
          (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure K →
        (∀ᶠ N : ℕ in atTop, a / K * (N / √(Real.log N)) ≤
          ∫ ω, ((distinctCount (φ ∘ ω) : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N =>
            (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure)) ∧
        ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ =>
            (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure),
          ∀ᶠ N : ℕ in atTop, a / K * (N / √(Real.log N)) ≤ distinctCountUpto N (φ ∘ ω) := by
  exact Skeleton.exists_distinctCount_comp_between_div_sqrt_log hQ hfin hrad hNC hR

open ProbabilityTheory.Occupancy in
/-- **E-II-160(c)** (II.160(c), no critical class below the start). Let `Q` be a proper law at which
every derivation finishes, and let `R` reach no critical class. Then there is `ρ < 1` such that,
from some `N` on, the number of distinct derivations among `N` independent draws from `R` is at most
`N^ρ`: in mean, and almost surely along one sequence of draws.

Reading: see the section head; neither `ρ(M_Q) = 1` nor that no critical class reaches another is
assumed. `hR` is the negation of the last hypothesis of (a), so `R` lies in no critical class
either. -/
theorem exists_distinctCount_le_rpow_of_forall_not_reachable {V : Type*} [Fintype V]
    [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hfin : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1) {R : V}
    (hR : ¬ ∃ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C ∧
      ∃ c ∈ C, Matrix.Reachable (G.meanMatrix Q) R c) :
    ∃ ρ : ℝ, ρ < 1 ∧
      (∀ᶠ N : ℕ in atTop, ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N =>
        (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure) ≤ (N : ℝ) ^ ρ) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ =>
          (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure),
        ∀ᶠ N : ℕ in atTop, distinctCountUpto N ω ≤ (N : ℝ) ^ ρ := by
  exact Skeleton.exists_distinctCount_le_rpow_of_forall_not_reachable hQ hfin hR

open ProbabilityTheory.Occupancy in
/-- **E-II-160(c)** (II.160(c), against the order of (a)). Under the hypotheses of the preceding
statement the number of distinct derivations among `N` independent draws from `R` is `o(N / √(ln
N))`: in mean, and almost surely.

Reading: as in the preceding statement. -/
theorem isLittleO_distinctCount_of_forall_not_reachable {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hfin : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1) {R : V}
    (hR : ¬ ∃ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C ∧
      ∃ c ∈ C, Matrix.Reachable (G.meanMatrix Q) R c) :
    (fun N : ℕ => ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N =>
        (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure))
      =o[atTop] (fun N : ℕ => (N : ℝ) / √(Real.log N)) ∧
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ =>
        (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure),
      (fun N : ℕ => distinctCountUpto N ω) =o[atTop] (fun N : ℕ => (N : ℝ) / √(Real.log N)) := by
  exact Skeleton.isLittleO_distinctCount_of_forall_not_reachable hQ hfin hR

open ProbabilityTheory.Occupancy in
/-- **E-II-160(d)** (II.160(d), words over a one-token alphabet). Let `Q` be a proper law with
`ρ(M_Q) = 1` at which every derivation finishes and no critical class reaches another. For every
rule `R` and every body assignment over a one-token alphabet there is `C > 0` such that, from some
`N` on, the number of distinct words among `N` independent derivations from `R` is at most
`C N^{2/3}`: in mean, and almost surely.

Reading: see the section head; the one-token alphabet is the token type `Unit`, and the word of a
derivation is `β.yield`. `R` need not reach a critical class. -/
theorem exists_distinctCount_yield_le_rpow_of_unit {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hfin : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1)
    (hNC : ∀ C C', DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsCriticalClass (G.meanMatrix Q) C' → C ≠ C' →
      ∀ c ∈ C, ∀ c' ∈ C', ¬ Matrix.Reachable (G.meanMatrix Q) c c')
    (R : V) (β : G.BodyAssignment Unit) :
    ∃ C : ℝ, 0 < C ∧
      (∀ᶠ N : ℕ in atTop, ∫ ω, ((distinctCount (β.yield ∘ ω) : ℕ) : ℝ)
        ∂(Measure.pi fun _ : Fin N =>
          (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure)
            ≤ C * (N : ℝ) ^ (2 / 3 : ℝ)) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ =>
          (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure),
        ∀ᶠ N : ℕ in atTop, distinctCountUpto N (β.yield ∘ ω) ≤ C * (N : ℝ) ^ (2 / 3 : ℝ) := by
  exact β.exists_distinctCount_yield_le_rpow_of_unit hQ hfin hrad hNC R

open ProbabilityTheory.Occupancy in
/-- **E-II-160, witness W-II.160, derivations** (II.160(a), a limit). On `o → ⟨o⟩⟨o⟩ | a` at even
odds the number of distinct derivations among `N` independent draws, times `√(ln N) / N`, tends to
`√(2 ln 2 / π)`: in mean, and almost surely.

Reading: the skeleton and law are `CriticalPair.branchOrHalt` and `CriticalPair.branchOrHaltLaw`;
properness and finishing are the proofs inside the statement. -/
theorem witness_branchOrHalt_tendsto_distinctCount :
    Tendsto (fun N : ℕ => (∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N =>
        (CriticalSize.derivPMFOfConsistent (CriticalPair.branchOrHalt.rowsLaw
          CriticalPair.branchOrHaltLaw CriticalPair.isProperLaw_branchOrHaltLaw)
          LargestDerivationWitness.mass_branchOrHaltLaw ()).toMeasure)) * (√(Real.log N) / N)) atTop
      (𝓝 √(2 * Real.log 2 / Real.pi)) ∧
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (CriticalSize.derivPMFOfConsistent
        (CriticalPair.branchOrHalt.rowsLaw CriticalPair.branchOrHaltLaw
          CriticalPair.isProperLaw_branchOrHaltLaw)
        LargestDerivationWitness.mass_branchOrHaltLaw ()).toMeasure),
      Tendsto (fun N : ℕ => distinctCountUpto N ω * (√(Real.log N) / N)) atTop
        (𝓝 √(2 * Real.log 2 / Real.pi)) := by
  exact CriticalDistinctCountWitness.tendsto_distinctCount_branchOrHalt

open ProbabilityTheory.Occupancy in
/-- **E-II-160, witness W-II.160, words** (II.160(b), the lower bound needs its hypothesis). On the
grammar of W-II.160 with any body assignment over a one-token alphabet, from some `N` on the number
of distinct words among `N` independent derivations is at most `C N^{2/3}` for some `C > 0`, in mean
and almost surely; and for no `K` do at most `K` derivations of positive probability share a word.

Reading: as in the preceding statement; the one-token alphabet is the token type `Unit`. As
`N^{2/3} √(ln N) / N` tends to `0`, no positive multiple of `N / √(ln N)` bounds the number of
distinct words from below here. -/
theorem witness_branchOrHalt_distinctCount_yield
    (β : CriticalPair.branchOrHalt.BodyAssignment Unit) :
    (∃ C : ℝ, 0 < C ∧
      (∀ᶠ N : ℕ in atTop, ∫ ω, ((distinctCount (β.yield ∘ ω) : ℕ) : ℝ)
        ∂(Measure.pi fun _ : Fin N => (CriticalSize.derivPMFOfConsistent
          (CriticalPair.branchOrHalt.rowsLaw CriticalPair.branchOrHaltLaw
            CriticalPair.isProperLaw_branchOrHaltLaw)
          LargestDerivationWitness.mass_branchOrHaltLaw ()).toMeasure)
            ≤ C * (N : ℝ) ^ (2 / 3 : ℝ)) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (CriticalSize.derivPMFOfConsistent
          (CriticalPair.branchOrHalt.rowsLaw CriticalPair.branchOrHaltLaw
            CriticalPair.isProperLaw_branchOrHaltLaw)
          LargestDerivationWitness.mass_branchOrHaltLaw ()).toMeasure),
        ∀ᶠ N : ℕ in atTop, distinctCountUpto N (β.yield ∘ ω) ≤ C * (N : ℝ) ^ (2 / 3 : ℝ)) ∧
    ∀ K : ℕ, ¬ BoundedFibers (β.yield (R := ())) (CriticalSize.derivPMFOfConsistent
      (CriticalPair.branchOrHalt.rowsLaw CriticalPair.branchOrHaltLaw
        CriticalPair.isProperLaw_branchOrHaltLaw)
      LargestDerivationWitness.mass_branchOrHaltLaw ()).toMeasure K := by
  exact CriticalDistinctCountWitness.distinctCount_yield_branchOrHalt β

open ProbabilityTheory.Occupancy in
/-- **E-II-160, witness W-II.160′** (II.160(a), a critical class that reaches another). On
`A → ⟨A⟩⟨A⟩ | ⟨C⟩ | a` at `(1/2, 1/4, 1/4)` and `C → ⟨C⟩⟨C⟩ | c` at `(1/2, 1/2)`, where the critical
class `{A}` reaches the critical class `{C}`, there are `a, b > 0` such that from some `N` on the
number of distinct derivations among `N` independent draws from `A` is at least
`a N / (ln N)^{1/4}` and at most `b N / (ln N)^{1/4}`: in mean, and almost surely.

Reading: the skeleton and law are those of W-II.100′, `CriticalChainWitness.criticalChain` and
`CriticalChainWitness.criticalChainLaw`, with `A = 0` and `C = 1`; they satisfy every hypothesis
of (a) but `hNC`. -/
theorem witness_criticalChain_distinctCount_between :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (∀ᶠ N : ℕ in atTop,
        a * (N / Real.log N ^ (1 / 4 : ℝ)) ≤ ∫ ω, ((distinctCount ω : ℕ) : ℝ)
          ∂(Measure.pi fun _ : Fin N => (CriticalSize.derivPMFOfConsistent
            (CriticalChainWitness.criticalChain.rowsLaw CriticalChainWitness.criticalChainLaw
              CriticalChainWitness.isProperLaw_criticalChainLaw)
            LargestDerivationWitness.mass_criticalChainLaw 0).toMeasure) ∧
        ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N =>
          (CriticalSize.derivPMFOfConsistent
            (CriticalChainWitness.criticalChain.rowsLaw CriticalChainWitness.criticalChainLaw
              CriticalChainWitness.isProperLaw_criticalChainLaw)
            LargestDerivationWitness.mass_criticalChainLaw 0).toMeasure)
            ≤ b * (N / Real.log N ^ (1 / 4 : ℝ))) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (CriticalSize.derivPMFOfConsistent
            (CriticalChainWitness.criticalChain.rowsLaw CriticalChainWitness.criticalChainLaw
              CriticalChainWitness.isProperLaw_criticalChainLaw)
            LargestDerivationWitness.mass_criticalChainLaw 0).toMeasure),
        ∀ᶠ N : ℕ in atTop, a * (N / Real.log N ^ (1 / 4 : ℝ)) ≤ distinctCountUpto N ω ∧
          distinctCountUpto N ω ≤ b * (N / Real.log N ^ (1 / 4 : ℝ)) := by
  exact CriticalDistinctCountWitness.exists_distinctCount_between_criticalChain

open ProbabilityTheory.Occupancy in
/-- **E-II-160, witness W-II.160′, words** (II.160(d), a critical class that reaches another). On
the grammar and law of W-II.160′ let both terminal productions write the one token `a`, so that the
bodies read `A → ⟨A⟩⟨A⟩ | ⟨C⟩ | a` and `C → ⟨C⟩⟨C⟩ | a`. There are `a, b > 0` such that from some
`N` on the number of distinct words among `N` independent derivations from `A` is at least `a
N^{4/5}` and at most `b N^{4/5}`; and for every `t`, from some `N` on it is above `t N^{2/3}`: each
in mean, and almost surely.

Reading: as in the preceding statement; the one-token alphabet is the token type `Unit`, and the
five equations give the five bodies. The last conjunct contradicts (d)'s conclusion at the rule
`A`; of (d)'s hypotheses only `hNC` fails here, so (d) needs it. -/
theorem witness_criticalChain_distinctCount_yield :
    ∃ β : CriticalChainWitness.criticalChain.BodyAssignment Unit,
      ((β.body (R := 0) ⟨0, by decide⟩).word = [.ref 0, .ref 0] ∧
        (β.body (R := 0) ⟨1, by decide⟩).word = [.ref 1] ∧
        (β.body (R := 0) ⟨2, by decide⟩).word = [.token ()] ∧
        (β.body (R := 1) ⟨0, by decide⟩).word = [.ref 1, .ref 1] ∧
        (β.body (R := 1) ⟨1, by decide⟩).word = [.token ()]) ∧
      (∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        (∀ᶠ N : ℕ in atTop,
          a * (N : ℝ) ^ (4 / 5 : ℝ) ≤ ∫ ω, ((distinctCount (β.yield ∘ ω) : ℕ) : ℝ)
            ∂(Measure.pi fun _ : Fin N => (CriticalSize.derivPMFOfConsistent
              (CriticalChainWitness.criticalChain.rowsLaw CriticalChainWitness.criticalChainLaw
                CriticalChainWitness.isProperLaw_criticalChainLaw)
              LargestDerivationWitness.mass_criticalChainLaw 0).toMeasure) ∧
          ∫ ω, ((distinctCount (β.yield ∘ ω) : ℕ) : ℝ)
            ∂(Measure.pi fun _ : Fin N => (CriticalSize.derivPMFOfConsistent
              (CriticalChainWitness.criticalChain.rowsLaw CriticalChainWitness.criticalChainLaw
                CriticalChainWitness.isProperLaw_criticalChainLaw)
              LargestDerivationWitness.mass_criticalChainLaw 0).toMeasure)
            ≤ b * (N : ℝ) ^ (4 / 5 : ℝ)) ∧
        ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (CriticalSize.derivPMFOfConsistent
              (CriticalChainWitness.criticalChain.rowsLaw CriticalChainWitness.criticalChainLaw
                CriticalChainWitness.isProperLaw_criticalChainLaw)
              LargestDerivationWitness.mass_criticalChainLaw 0).toMeasure),
          ∀ᶠ N : ℕ in atTop, a * (N : ℝ) ^ (4 / 5 : ℝ) ≤ distinctCountUpto N (β.yield ∘ ω) ∧
            distinctCountUpto N (β.yield ∘ ω) ≤ b * (N : ℝ) ^ (4 / 5 : ℝ)) ∧
      ∀ t : ℝ,
        (∀ᶠ N : ℕ in atTop,
          t * (N : ℝ) ^ (2 / 3 : ℝ) < ∫ ω, ((distinctCount (β.yield ∘ ω) : ℕ) : ℝ)
            ∂(Measure.pi fun _ : Fin N => (CriticalSize.derivPMFOfConsistent
              (CriticalChainWitness.criticalChain.rowsLaw CriticalChainWitness.criticalChainLaw
                CriticalChainWitness.isProperLaw_criticalChainLaw)
              LargestDerivationWitness.mass_criticalChainLaw 0).toMeasure)) ∧
        ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (CriticalSize.derivPMFOfConsistent
              (CriticalChainWitness.criticalChain.rowsLaw CriticalChainWitness.criticalChainLaw
                CriticalChainWitness.isProperLaw_criticalChainLaw)
              LargestDerivationWitness.mass_criticalChainLaw 0).toMeasure),
          ∀ᶠ N : ℕ in atTop,
            t * (N : ℝ) ^ (2 / 3 : ℝ) < distinctCountUpto N (β.yield ∘ ω) := by
  exact ⟨CriticalChainWordCountWitness.leafBodies,
    CriticalChainWordCountWitness.hasLeafWords_leafBodies,
    CriticalChainWordCountWitness.exists_distinctCount_yield_between_rpow
      CriticalChainWordCountWitness.hasLeafWords_leafBodies,
    CriticalChainWordCountWitness.eventually_mul_rpow_lt_distinctCount_yield
      CriticalChainWordCountWitness.hasLeafWords_leafBodies⟩

open scoped NNReal in
open SilentLoopWordCountWitness in
open ProbabilityTheory.Occupancy in
/-- **E-II-160, witness W-II.160″, words** (II.160(b)). On `o → x⟨o⟩⟨o⟩ | ⟨o⟩ | y` at
`(1/3, 1/3, 1/3)` the number of distinct words among `N` independent derivations, times `√(ln N)/N`,
tends to `√(2 ln 2/π)`, in mean and almost surely; and for no `K` do at most `K` derivations of
positive probability share a word.

Reading: as `witness_branchOrHalt_distinctCount_yield`; the alphabet is `Bool`, `x = true` and
`y = false`. -/
theorem witness_branchPassHalt_distinctCount_yield :
    (Tendsto (fun N : ℕ => (∫ ω, ((distinctCount (prefixBodies.yield ∘ ω) : ℕ) : ℝ)
        ∂(Measure.pi fun _ : Fin N => (CriticalSize.derivPMFOfConsistent
          (branchPassHalt.rowsLaw evenLaw isProperLaw_evenLaw) mass_evenLaw ()).toMeasure))
            * (√(Real.log N) / N)) atTop (𝓝 √(2 * Real.log 2 / Real.pi)) ∧
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (CriticalSize.derivPMFOfConsistent
        (branchPassHalt.rowsLaw evenLaw isProperLaw_evenLaw) mass_evenLaw ()).toMeasure),
      Tendsto (fun N : ℕ => distinctCountUpto N (prefixBodies.yield ∘ ω) * (√(Real.log N) / N))
        atTop (𝓝 √(2 * Real.log 2 / Real.pi))) ∧
    ∀ K : ℕ, ¬ BoundedFibers (prefixBodies.yield (R := ())) (CriticalSize.derivPMFOfConsistent
      (branchPassHalt.rowsLaw evenLaw isProperLaw_evenLaw) mass_evenLaw ()).toMeasure K := by
  exact ⟨tendsto_distinctCount_yield, not_boundedFibers_yield⟩

section StatementsII63

open StoppedPath
open scoped NNReal

/-! ### II.63 — the equal bill -/

/-- **E-II-63(a), no other law bills every derivation alike** (II.63(a)). On a productive skeleton,
at a positive charge and positive unnormalised shares, for a proper law `Q` and a rule `s`: all
finite derivations from `s` have the same bill under `Q` iff `Q` is the pricing output at every rule
reachable from `s`, `s` included.

Reading: `Γ̄` is `G.chargedLfp γ m`; positive unnormalised shares are `G.IsUnnormalizedShares`; the
pricing output `P` is `G.pricingOutput γ m` at the solved charge; the bill of a derivation is
`bill Q γ m τ`; `G.Reach s R` says that `s` reaches `R`, `s` itself included. -/
theorem forall_bill_eq_iff_eq_pricingOutput {V : Type*} [Fintype V] {G : Skeleton V}
    {Q γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hG : G.Productive) (hQ : G.IsProperLaw Q) (s : V) :
    (∀ τ σ : G.Derivation s, bill Q γ m τ = bill Q γ m σ) ↔
      ∀ R, G.Reach s R → ∀ p : G.Production R,
        Q R p = G.pricingOutput γ m (G.chargedLfp γ m) R p := by
  exact PricedGrammars.Skeleton.forall_bill_eq_iff_eq_pricingOutput hγ hm hG hQ s

/-- **E-II-63(a), the equal bill on a productive skeleton** (II.63(a)). At a positive charge and
positive unnormalised shares, the bill of every derivation from `R` under the pricing output is the
solved charge of `R`.

Reading: `Γ̄` is `G.chargedLfp γ m`; positive unnormalised shares are `G.IsUnnormalizedShares`; the
pricing output `P` is `G.pricingOutput γ m` at the solved charge; the bill of a derivation is
`bill Q γ m τ`. -/
theorem bill_pricingOutput_chargedLfp {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (hG : G.Productive) {R : V}
    (τ : G.Derivation R) :
    bill (G.pricingOutput γ m (G.chargedLfp γ m)) γ m τ = G.chargedLfp γ m R := by
  exact PricedGrammars.Skeleton.bill_pricingOutput_chargedLfp hγ hm hG τ

/-- **E-II-63(a), the equal bill of every tree** (II.63(a)). At a positive charge, positive
unnormalised shares and a nonnegative fixed point `Γ` of the pricing map, the bill under the pricing
output of EVERY tree from `R`, finite or infinite, is `Γ(R)`.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the pricing output `P` is
`G.pricingOutput γ m` at the solved charge; the bill of a tree, finite or not, is
`treeBill Q γ m R ω`, in `[0, ∞]`; the solved charge enters as a nonnegative fixed point `Γ` of the
pricing map. Widened: the skeleton need not be productive; `Γ` is any nonnegative fixed point of the
pricing equation, which on a productive skeleton is the solved charge. -/
theorem treeBill_pricingOutput {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (R : V) (ω : MarkedGaltonWatson.Sample G.Production) :
    treeBill (G.pricingOutput γ m Γ) γ m R ω = ENNReal.ofReal (Γ R) := by
  exact PricedGrammars.Skeleton.treeBill_pricingOutput hγ hm hΓ R ω

/-- **E-II-63(b), the energy is the expected bill** (II.63(b)). For every proper law `Q`, at a
charge `γ` and shares `m` (a negative value is read as `0` on both sides): the expectation, under
independent draws from the rows of `Q`, of the bill of the tree from `R` is the energy of `Q` at
`R`. Infinite trees are counted, and both sides may be infinite.

Reading: the bill of a tree, finite or not, is `treeBill Q γ m R ω`, in `[0, ∞]`; a tree is read off
an array of independent draws, and the expectation is the integral over its law
`productionArrayLaw`; the energy `E_Q` is `G.energy Q γ m`, the least solution of the energy system
in `[0, ∞]`. Widened: no sign is asked of the charge or the shares, a negative value being read as
`0`, and the skeleton need not be productive. -/
theorem lintegral_treeBill {V : Type*} [Fintype V] {G : Skeleton V} {Q γ m : G.ProdFun}
    (hQ : G.IsProperLaw Q) (R : V) :
    ∫⁻ ω, treeBill Q γ m R ω ∂(G.toProperLaw Q hQ).productionArrayLaw = G.energy Q γ m R := by
  exact PricedGrammars.Skeleton.lintegral_treeBill hQ R

/-- **E-II-63(b), the finished derivations pay at most the energy** (II.63(b)). At a nonnegative
charge and nonnegative shares, for every proper law: the sum over the finished derivations from `R`
of the probability times the bill is at most the energy, in `[0, ∞]`.

Reading: the bill of a derivation is `bill Q γ m τ`; the energy `E_Q` is `G.energy Q γ m`, the least
solution of the energy system in `[0, ∞]`. Widened: the charge and the shares need only be
nonnegative, and the skeleton need not be productive. -/
theorem tsum_prob_mul_bill_le_energy {V : Type*} [Fintype V] {G : Skeleton V} {Q γ m : G.ProdFun}
    (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) (hm : ∀ R (p : G.Production R), 0 ≤ m R p)
    (hQ : G.IsProperLaw Q) (R : V) :
    ∑' τ : G.Derivation R, ENNReal.ofReal (τ.prob Q * bill Q γ m τ) ≤ G.energy Q γ m R := by
  exact PricedGrammars.Skeleton.tsum_prob_mul_bill_le_energy hγ hm hQ R

/-- **E-II-63(b), the energy of a law whose derivations finish** (II.63(b)). At a nonnegative charge
and nonnegative shares, if the derivations from `R` under the proper law `Q` finish with probability
one, the energy is the sum over the derivations from `R` of the probability times the bill, in
`[0, ∞]`.

Reading: the bill of a derivation is `bill Q γ m τ`; the energy `E_Q` is `G.energy Q γ m`, the least
solution of the energy system in `[0, ∞]`; the probability that the derivations from a rule finish
is `G.extinctionVector Q`. Widened: the charge and the shares need only be nonnegative, and the
skeleton need not be productive. -/
theorem energy_eq_tsum_prob_mul_bill {V : Type*} [Fintype V] {G : Skeleton V} {Q γ m : G.ProdFun}
    (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) (hm : ∀ R (p : G.Production R), 0 ≤ m R p)
    (hQ : G.IsProperLaw Q) {R : V} (hfin : G.extinctionVector Q R = 1) :
    G.energy Q γ m R = ∑' τ : G.Derivation R, ENNReal.ofReal (τ.prob Q * bill Q γ m τ) := by
  exact PricedGrammars.Skeleton.energy_eq_tsum_prob_mul_bill hγ hm hQ hfin

/-- **E-II-63(b), the finished derivations carry a finite energy only if finishing has probability
one** (II.63(b)). At a positive charge and positive unnormalised shares, where the energy of the
proper law `Q` at `R` is finite: the energy is the sum over the derivations from `R` of the
probability times the bill exactly when the derivations from `R` finish with probability one.

Reading: as `energy_eq_tsum_prob_mul_bill`; the probability that the derivations from a rule finish
is `LawVisitation.finishProb Q`, the sum of their probabilities. Widened: the skeleton need not be
productive. -/
theorem energy_eq_tsum_prob_mul_bill_iff {V : Type*} [Fintype V] {G : Skeleton V}
    {Q γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hQ : G.IsProperLaw Q) {R : V} (hfin : G.energy Q γ m R ≠ ⊤) :
    G.energy Q γ m R =
        ∑' τ : G.Derivation R, ENNReal.ofReal (τ.prob Q) * ENNReal.ofReal (bill Q γ m τ) ↔
      LawVisitation.finishProb Q R = 1 := by
  exact PricedGrammars.Skeleton.energy_eq_tsum_prob_mul_bill_iff hγ hm hQ hfin

/-- **E-II-63(c), the energy is the solved charge plus the energy gap** (II.63(c)). On a productive
skeleton, at a positive charge and positive unnormalised shares, the energy of a proper law `Q` is
the solved charge plus the least solution of the energy system of `Q` with source
`Γ̄(R)·χ²(Q(·|R)‖P(·|R))`; both may be infinite.

Reading: `Γ̄` is `G.chargedLfp γ m`; positive unnormalised shares are `G.IsUnnormalizedShares`; the
energy `E_Q` is `G.energy Q γ m`, the least solution of the energy system in `[0, ∞]`; the energy
gap is `energyGap Q γ m`, defined as the least solution of the energy system at the source
`Γ̄(R)·χ²(Q(·|R)‖P(·|R))`. -/
theorem energy_eq_add_energyGap {V : Type*} [Fintype V] {G : Skeleton V} {Q γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (hG : G.Productive)
    (hQ : G.IsProperLaw Q) (R : V) :
    G.energy Q γ m R = ENNReal.ofReal (G.chargedLfp γ m R) + energyGap Q γ m R := by
  exact PricedGrammars.Skeleton.energy_eq_add_energyGap hγ hm hG hQ R

/-- **E-II-63(c), the conductance is `1/Γ̄` plus the conductance gap** (II.63(c)). On a productive
skeleton, at a positive charge and positive unnormalised shares, the conductance of a policy `θ` is
the reciprocal of the solved charge plus the least solution of the conductance system of `θ` with
source `Γ̄(R)⁻¹·Σ_p P(p|R)·χ²(θ_p‖θ*_p)`, `θ*` the solved policy; both may be infinite.

Reading: `Γ̄` is `G.chargedLfp γ m`; positive unnormalised shares are `G.IsUnnormalizedShares`; the
conductance `C_θ` is `G.conductance γ m θ`, the least solution of its system in `[0, ∞]`; the
conductance gap is `conductanceGap`, defined as the least solution of the conductance system at the
source `Γ̄(R)⁻¹·Σ_p P(p|R)·χ²(θ_p‖θ*_p)`; the solved policy `θ*` is `solvedPolicy γ hγ` at the
solved charge; a policy of descents is `G.ConductancePolicy`, with the choice `stop` and one choice
`step` for each reference. -/
theorem conductance_eq_add_conductanceGap {V : Type*} [Fintype V] {G : Skeleton V}
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hG : G.Productive) (θ : G.ConductancePolicy) (R : V) :
    G.conductance γ m θ R = ENNReal.ofReal ((G.chargedLfp γ m R)⁻¹) + conductanceGap θ
      (solvedPolicy γ hγ (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG)) γ m R := by
  exact PricedGrammars.Skeleton.conductance_eq_add_conductanceGap hγ hm hG θ R

/-- **E-II-63(d), the only optimal policy** (II.63(d)). On a productive skeleton, at a positive
charge and positive unnormalised shares, the conductance of a policy `θ` at `s` is the reciprocal of
the solved charge exactly when `θ` is the solved policy, at the stop and at every reference, at
every production of every rule reachable from `s` (`s` included). At the rules not reachable from
`s` the policy is free.

Reading: `Γ̄` is `G.chargedLfp γ m`; positive unnormalised shares are `G.IsUnnormalizedShares`; the
conductance `C_θ` is `G.conductance γ m θ`, the least solution of its system in `[0, ∞]`; the solved
policy `θ*` is `solvedPolicy γ hγ` at the solved charge; a policy of descents is
`G.ConductancePolicy`, with the choice `stop` and one choice `step` for each reference;
`G.Reach s R` says that `s` reaches `R`, `s` itself included. -/
theorem conductance_eq_inv_chargedLfp_iff {V : Type*} [Fintype V] {G : Skeleton V}
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hG : G.Productive) (θ : G.ConductancePolicy) (s : V) :
    G.conductance γ m θ s = ENNReal.ofReal ((G.chargedLfp γ m s)⁻¹) ↔
      ∀ R, G.Reach s R → ∀ p : G.Production R,
        θ.stop R p = (solvedPolicy γ hγ
          (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG)).stop R p ∧
        ∀ o, θ.step R p o = (solvedPolicy γ hγ
          (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG)).step R p o := by
  exact PricedGrammars.Skeleton.conductance_eq_inv_chargedLfp_iff hγ hm hG θ s

/-- **E-II-63(d), the solved policy is the only policy optimal at every rule** (II.63(d)). On a
productive skeleton, at a positive charge and positive unnormalised shares, `C_θ = 1/Γ̄` at every
rule iff `θ` is the solved policy.

Reading: `Γ̄` is `G.chargedLfp γ m`; positive unnormalised shares are `G.IsUnnormalizedShares`; the
conductance `C_θ` is `G.conductance γ m θ`, the least solution of its system in `[0, ∞]`; the solved
policy `θ*` is `solvedPolicy γ hγ` at the solved charge; a policy of descents is
`G.ConductancePolicy`, with the choice `stop` and one choice `step` for each reference. -/
theorem forall_conductance_eq_inv_chargedLfp_iff {V : Type*} [Fintype V] {G : Skeleton V}
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hG : G.Productive) (θ : G.ConductancePolicy) :
    (∀ R, G.conductance γ m θ R = ENNReal.ofReal ((G.chargedLfp γ m R)⁻¹)) ↔
      θ = solvedPolicy γ hγ (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG) := by
  exact PricedGrammars.Skeleton.forall_conductance_eq_inv_chargedLfp_iff hγ hm hG θ

/-- **E-II-63(d), both optima at once** (II.63(d)). On a productive skeleton, at a positive charge
and positive unnormalised shares, `E_Q(s)·C_θ(s) = 1` exactly when the law is the pricing output and
the policy the solved policy at every rule reachable from `s`. (The two inequalities are
`Skeleton.ofReal_chargedLfp_le_energy` and `Skeleton.ofReal_inv_chargedLfp_le_conductance`.)

Reading: `Γ̄` is `G.chargedLfp γ m`; positive unnormalised shares are `G.IsUnnormalizedShares`; the
pricing output `P` is `G.pricingOutput γ m` at the solved charge; the energy `E_Q` is
`G.energy Q γ m`, the least solution of the energy system in `[0, ∞]`; the conductance `C_θ` is
`G.conductance γ m θ`, the least solution of its system in `[0, ∞]`; the solved policy `θ*` is
`solvedPolicy γ hγ` at the solved charge; a policy of descents is `G.ConductancePolicy`, with the
choice `stop` and one choice `step` for each reference; `G.Reach s R` says that `s`
reaches `R`, `s` itself included. -/
theorem energy_mul_conductance_eq_one_iff {V : Type*} [Fintype V] {G : Skeleton V}
    {Q γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hG : G.Productive) (hQ : G.IsProperLaw Q) (θ : G.ConductancePolicy) (s : V) :
    G.energy Q γ m s * G.conductance γ m θ s = 1 ↔
      ∀ R, G.Reach s R → ∀ p : G.Production R,
        Q R p = G.pricingOutput γ m (G.chargedLfp γ m) R p ∧
        θ.stop R p = (solvedPolicy γ hγ
          (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG)).stop R p ∧
        ∀ o, θ.step R p o = (solvedPolicy γ hγ
          (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG)).step R p o := by
  exact PricedGrammars.Skeleton.energy_mul_conductance_eq_one_iff hγ hm hG hQ θ s

/-- **E-II-63(e), the solved charge along a stopped path** (II.63(e)). At a positive charge and a
nonnegative fixed point `Γ` of the pricing map, on EVERY stopped path from `s`:
`Γ(s)·Π(m_p/n_R)·Πθ* = γ(stop)·ΠP(p|R)`, `P` the pricing output and `θ*` the solved policy.

Reading: the pricing output `P` is `G.pricingOutput γ m` at the solved charge; the solved policy
`θ*` is `solvedPolicy γ hγ` at the solved charge; a stopped path from `s` is `G.StoppedPath s`;
`StoppedPath.prodAlong` multiplies over the productions the stopped path applies;
`StoppedPath.stopValue γ π` is the charge of the production at which the stopped path ends;
`StoppedPath.chance θ` multiplies the choices of the policy; the solved charge enters as a
nonnegative fixed point `Γ` of the pricing map. Widened: the skeleton need not be productive; `Γ` is
any nonnegative fixed point of the pricing equation, which on a productive skeleton is the solved
charge. -/
theorem solved_mul_prodAlong_mul_chance {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}
    {Γ : V → ℝ} (hγ : G.IsPositiveCharge γ) (hΓ : G.IsNonnegFixedPoint γ m Γ) {s : V}
    (π : G.StoppedPath s) :
    Γ s * (prodAlong (fun R p => m R p / (G.n R : ℝ)) π * chance (solvedPolicy γ hγ hΓ) π) =
      stopValue γ π * prodAlong (G.pricingOutput γ m Γ) π := by
  exact PricedGrammars.Skeleton.solved_mul_prodAlong_mul_chance hγ hΓ π

/-- **E-II-63(e), every plan of descent reads the same solved charge** (II.63(e)). At a positive
charge, positive unnormalised shares and a nonnegative fixed point `Γ` on a productive skeleton, let
`Θ` be a plan: the choice of where to stop and where to step may depend on all steps already taken,
and may be random or not. The sum over the stopped paths from `s` of the chance of the stopped path
under the plan times `Π(m_p/n_R)·Πθ*/γ(stop)` is `1/Γ(s)`.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the solved policy `θ*` is
`solvedPolicy γ hγ` at the solved charge; a policy of descents is `G.ConductancePolicy`, with the
choice `stop` and one choice `step` for each reference; a stopped path from `s` is
`G.StoppedPath s`; `StoppedPath.prodAlong` multiplies over the productions the stopped path applies;
`StoppedPath.stopValue γ π` is the charge of the production at which the stopped path ends; a plan
of descent is a function from the list of steps made so far to a policy, and
`StoppedPath.planChance` multiplies its choices; `StoppedPath.chance θ` multiplies the choices of
the policy; the solved charge enters as a nonnegative fixed point `Γ` of the pricing map. -/
theorem tsum_planChance_mul_eq_inv {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}
    {Γ : V → ℝ} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hG : G.Productive)
    (Θ : List (DerivationNodes.Stepdata G) → G.ConductancePolicy) (s : V) :
    ∑' π : G.StoppedPath s, ENNReal.ofReal (planChance Θ π *
      (prodAlong (fun R p => m R p / (G.n R : ℝ)) π * chance (solvedPolicy γ hγ hΓ) π /
        stopValue γ π)) = ENNReal.ofReal ((Γ s)⁻¹) := by
  exact PricedGrammars.Skeleton.tsum_planChance_mul_eq_inv hγ hm hΓ hG Θ s

/-- **E-II-63(e), every plan of descent stops** (II.63(e)), under a positive proper law on a
productive skeleton: the stopped paths from any rule have total probability one, whatever the plan.

Reading: a policy of descents is `G.ConductancePolicy`, with the choice `stop` and one choice `step`
for each reference; a stopped path from `s` is `G.StoppedPath s`; `StoppedPath.prodAlong`
multiplies over the productions the stopped path applies; a plan of descent is a function from the
list of steps made so far to a policy, and `StoppedPath.planChance` multiplies its choices. Widened:
the law may be any strictly positive proper law, the pricing output among them. -/
theorem tsum_planMass_of_isPositiveLaw {V : Type*} [Fintype V] {G : Skeleton V}
    (hG : G.Productive) {P : G.ProdFun} (hP : G.IsProperLaw P) (hpos : G.IsPositiveLaw P)
    (Θ : List (DerivationNodes.Stepdata G) → G.ConductancePolicy) (s : V) :
    ∑' π : G.StoppedPath s, ENNReal.ofReal (prodAlong P π * planChance Θ π) = 1 := by
  exact PricedGrammars.Skeleton.tsum_planMass_of_isPositiveLaw hG hP hpos Θ s

/-- **E-II-63(f), the energy as a sum over the stopped paths** (II.63(f)). At positive unnormalised
shares and at any charge `γ`, the energy of any table `Q` at `s` is the sum over the stopped paths
from `s` of `Π_p (Q(p|R)²·n_R/m_p)·γ(stop)`, in `[0, ∞]`.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the energy `E_Q` is
`G.energy Q γ m`, the least solution of the energy system in `[0, ∞]`; a stopped path from `s` is
`G.StoppedPath s`; `StoppedPath.prodAlong` multiplies over the productions the stopped path applies;
`StoppedPath.stopValue γ π` is the charge of the production at which the stopped path ends. Widened:
the table `Q` need not be a proper law. -/
theorem energy_eq_tsum_stoppedPath {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}
    (hm : G.IsUnnormalizedShares m) (Q : G.ProdFun) (s : V) :
    G.energy Q γ m s = ∑' π : G.StoppedPath s, ENNReal.ofReal
      (prodAlong (fun R p => Q R p ^ 2 * (G.n R : ℝ) / m R p) π * stopValue γ π) := by
  exact PricedGrammars.Skeleton.energy_eq_tsum_stoppedPath hm Q s

/-- **E-II-63(f), the conductance as a sum over the stopped paths** (II.63(f)). At positive
unnormalised shares and at any charge `γ`, the conductance of a policy `θ` at `s` is the sum over
the stopped paths from `s` of `Π_p (m_p/n_R)·(Πθ)²/γ(stop)`, in `[0, ∞]`.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the conductance `C_θ` is
`G.conductance γ m θ`, the least solution of its system in `[0, ∞]`; a policy of descents is
`G.ConductancePolicy`, with the choice `stop` and one choice `step` for each reference; a
stopped path from `s` is `G.StoppedPath s`; `StoppedPath.prodAlong` multiplies over the productions
the stopped path applies; `StoppedPath.stopValue γ π` is the charge of the production at which the
stopped path ends; `StoppedPath.chance θ` multiplies the choices of the policy. -/
theorem conductance_eq_tsum_stoppedPath {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}
    (hm : G.IsUnnormalizedShares m) (θ : G.ConductancePolicy) (s : V) :
    G.conductance γ m θ s = ∑' π : G.StoppedPath s, ENNReal.ofReal
      (prodAlong (fun R p => m R p / (G.n R : ℝ)) π * chance θ π ^ 2 / stopValue γ π) := by
  exact PricedGrammars.Skeleton.conductance_eq_tsum_stoppedPath hm θ s

/-- **E-II-63(f), the energy by a divergence of two laws on the stopped paths** (II.63(f)). At a
positive charge, positive unnormalised shares and a nonnegative fixed point `Γ` of the pricing map,
for every proper law `Q`: `E_Q(s) = Γ(s)·(1 + χ²)`, `χ²` the chi-squared divergence of the law of
stopped paths of `(Q, θ*)` from that of `(P, θ*)`; both sides may be infinite.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the pricing output `P` is
`G.pricingOutput γ m` at the solved charge; the energy `E_Q` is `G.energy Q γ m`, the least solution
of the energy system in `[0, ∞]`; the solved policy `θ*` is `solvedPolicy γ hγ` at the solved
charge; a stopped path from `s` is `G.StoppedPath s`; `pathMass Q θ π` is the probability of the
stopped path under `(Q, θ)`; the solved charge enters as a nonnegative fixed point `Γ` of the
pricing map. Widened: the skeleton need not be productive; `Γ` is any nonnegative fixed point of the
pricing equation, which on a productive skeleton is the solved charge. -/
theorem energy_eq_mul_one_add_tsum_chiSq {V : Type*} [Fintype V] {G : Skeleton V}
    {Q γ m : G.ProdFun} {Γ : V → ℝ} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hQ : G.IsProperLaw Q) (s : V) :
    G.energy Q γ m s = ENNReal.ofReal (Γ s) * (1 + ∑' π : G.StoppedPath s, ENNReal.ofReal
      ((pathMass Q (solvedPolicy γ hγ hΓ) π -
          pathMass (G.pricingOutput γ m Γ) (solvedPolicy γ hγ hΓ) π) ^ 2 /
        pathMass (G.pricingOutput γ m Γ) (solvedPolicy γ hγ hΓ) π)) := by
  exact PricedGrammars.Skeleton.energy_eq_mul_one_add_tsum_chiSq hγ hm hΓ hQ s

/-- **E-II-63(f), the conductance by a divergence of two laws on the stopped paths** (II.63(f)). At
a positive charge, positive unnormalised shares and a nonnegative fixed point `Γ` on a productive
skeleton, for every policy `θ`: `C_θ(s) = Γ(s)⁻¹·(1 + χ²)`, `χ²` the chi-squared divergence of the
law of stopped paths of `(P, θ)` from that of `(P, θ*)`; both sides may be infinite.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the pricing output `P` is
`G.pricingOutput γ m` at the solved charge; the conductance `C_θ` is `G.conductance γ m θ`, the
least solution of its system in `[0, ∞]`; the solved policy `θ*` is `solvedPolicy γ hγ` at the
solved charge; a policy of descents is `G.ConductancePolicy`, with the choice `stop` and one choice
`step` for each reference; a stopped path from `s` is `G.StoppedPath s`; `pathMass Q θ π`
is the probability of the stopped path under `(Q, θ)`; the solved charge enters as a nonnegative
fixed point `Γ` of the pricing map. -/
theorem conductance_eq_mul_one_add_tsum_chiSq {V : Type*} [Fintype V] {G : Skeleton V}
    {γ m : G.ProdFun} {Γ : V → ℝ} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hG : G.Productive) (θ : G.ConductancePolicy) (s : V) :
    G.conductance γ m θ s = ENNReal.ofReal ((Γ s)⁻¹) * (1 + ∑' π : G.StoppedPath s, ENNReal.ofReal
      ((pathMass (G.pricingOutput γ m Γ) θ π -
          pathMass (G.pricingOutput γ m Γ) (solvedPolicy γ hγ hΓ) π) ^ 2 /
        pathMass (G.pricingOutput γ m Γ) (solvedPolicy γ hγ hΓ) π)) := by
  exact PricedGrammars.Skeleton.conductance_eq_mul_one_add_tsum_chiSq hγ hm hΓ hG θ s

/-- **E-II-63(g), every stopped path has the same price** (II.63(g)). At a positive charge and
positive unnormalised shares, under the pricing output and the solved policy, the price of every
stopped path from `s` is the solved charge of `s`.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the pricing output `P` is
`G.pricingOutput γ m` at the solved charge; the solved policy `θ*` is `solvedPolicy γ hγ` at the
solved charge; a stopped path from `s` is `G.StoppedPath s`; `pathPrice Q θ γ m π` is the price of
the stopped path; the solved charge enters as a nonnegative fixed point `Γ` of the pricing map.
Widened: the skeleton need not be productive; `Γ` is any nonnegative fixed point of the pricing
equation, which on a productive skeleton is the solved charge. -/
theorem pathPrice_solved {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun} {Γ : V → ℝ}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (hΓ : G.IsNonnegFixedPoint γ m Γ)
    {s : V} (π : G.StoppedPath s) :
    pathPrice (G.pricingOutput γ m Γ) (solvedPolicy γ hγ hΓ) γ m π = Γ s := by
  exact PricedGrammars.Skeleton.pathPrice_solved hγ hm hΓ π

/-- **E-II-63(g), the expected logarithm of the price under a policy, exactly** (II.63(g)). At a
positive charge, positive unnormalised shares and a nonnegative fixed point `Γ` on a productive
skeleton, let `P` be the pricing output, `θ*` the solved policy and `θ` any policy. The logarithm of
the price of the stopped path at `(P, θ)` is summable against the law of stopped paths of `(P, θ)`
from `s`, and its expectation is `ln Γ(s)` minus the expected sum, over the productions of the
stopped path, of the relative entropy of `θ` from `θ*`.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the pricing output `P` is
`G.pricingOutput γ m` at the solved charge; the solved policy `θ*` is `solvedPolicy γ hγ` at the
solved charge; a policy of descents is `G.ConductancePolicy`, with the choice `stop` and one choice
`step` for each reference; a stopped path from `s` is `G.StoppedPath s`; `pathMass Q θ π`
is the probability of the stopped path under `(Q, θ)`; `pathPrice Q θ γ m π` is the price of the
stopped path; `θ.klDiv θ*` is the relative entropy at a production; the solved charge enters as a
nonnegative fixed point `Γ` of the pricing map. -/
theorem hasSum_pathMass_mul_log_pathPrice_policy {V : Type*} [Fintype V] {G : Skeleton V}
    {γ m : G.ProdFun} {Γ : V → ℝ} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hG : G.Productive) (θ : G.ConductancePolicy) (s : V) :
    HasSum (fun π : G.StoppedPath s => pathMass (G.pricingOutput γ m Γ) θ π *
        Real.log (pathPrice (G.pricingOutput γ m Γ) θ γ m π))
      (Real.log (Γ s) - ∑' π : G.StoppedPath s, pathMass (G.pricingOutput γ m Γ) θ π *
        sumAlong (θ.klDiv (solvedPolicy γ hγ hΓ)) π) := by
  exact PricedGrammars.Skeleton.hasSum_pathMass_mul_log_pathPrice_policy hγ hm hΓ hG θ s

/-- **E-II-63(g), the expected logarithm of the price under a law, exactly** (II.63(g)). At a
positive charge, positive unnormalised shares and a nonnegative fixed point `Γ`, let `P` be the
pricing output, `θ*` the solved policy and `Q` any proper law. The logarithm of the price of the
stopped path at `(Q, θ*)` is summable against the law of stopped paths of `(Q, θ*)` from `s`, and
its expectation is `ln Γ(s)` plus the expected sum, over the rules the stopped path visits, of the
relative entropy of the row of `Q` from the row of `P`.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the pricing output `P` is
`G.pricingOutput γ m` at the solved charge; the solved policy `θ*` is `solvedPolicy γ hγ` at the
solved charge; a stopped path from `s` is `G.StoppedPath s`; `pathMass Q θ π` is the probability of
the stopped path under `(Q, θ)`; `pathPrice Q θ γ m π` is the price of the stopped path;
`VisitKL.rowKL` is the relative entropy of two rows; the solved charge enters as a nonnegative fixed
point `Γ` of the pricing map. Widened: the skeleton need not be productive; `Γ` is any nonnegative
fixed point of the pricing equation, which on a productive skeleton is the solved charge. -/
theorem hasSum_pathMass_mul_log_pathPrice_law {V : Type*} [Fintype V] {G : Skeleton V}
    {Q γ m : G.ProdFun} {Γ : V → ℝ} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hQ : G.IsProperLaw Q) (s : V) :
    HasSum (fun π : G.StoppedPath s => pathMass Q (solvedPolicy γ hγ hΓ) π *
        Real.log (pathPrice Q (solvedPolicy γ hγ hΓ) γ m π))
      (Real.log (Γ s) + ∑' π : G.StoppedPath s, pathMass Q (solvedPolicy γ hγ hΓ) π *
        sumAlong (fun R _ => VisitKL.rowKL G Q (G.pricingOutput γ m Γ) R) π) := by
  exact PricedGrammars.Skeleton.hasSum_pathMass_mul_log_pathPrice_law hγ hm hΓ hQ s

/-- **E-II-63(g), no policy raises the expected logarithm of the price above the logarithm of the
solved charge** (II.63(g)). On a productive skeleton, at a positive charge and positive unnormalised
shares, let `P` be the pricing output. For every policy of descents `θ` the expected logarithm of
the price of a stopped path at `(P, θ)`, under the law of stopped paths of `(P, θ)` from `s`, is at
most `ln Γ(s)`.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the pricing output `P` is
`G.pricingOutput γ m` at the solved charge; a policy of descents is `G.ConductancePolicy`, with the
choice `stop` and one choice `step` for each reference; a stopped path from `s` is
`G.StoppedPath s`; `pathMass Q θ π` is the probability of the stopped path under `(Q, θ)`;
`pathPrice Q θ γ m π` is the price of the stopped path; the solved charge enters as a nonnegative
fixed point `Γ` of the pricing map. -/
theorem tsum_log_pathPrice_policy_le {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}
    {Γ : V → ℝ} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hG : G.Productive) (θ : G.ConductancePolicy) (s : V) :
    ∑' π : G.StoppedPath s, pathMass (G.pricingOutput γ m Γ) θ π *
      Real.log (pathPrice (G.pricingOutput γ m Γ) θ γ m π) ≤ Real.log (Γ s) := by
  exact PricedGrammars.Skeleton.tsum_log_pathPrice_policy_le hγ hm hΓ hG θ s

/-- **E-II-63(g), no proper law lowers the expected logarithm of the price below the logarithm of
the solved charge** (II.63(g)). At a positive charge and positive unnormalised shares, let `θ*` be
the solved policy. For every proper law `Q` the expected logarithm of the price of a stopped path at
`(Q, θ*)`, under the law of stopped paths of `(Q, θ*)` from `s`, is at least `ln Γ(s)`.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the solved policy `θ*` is
`solvedPolicy γ hγ` at the solved charge; a stopped path from `s` is `G.StoppedPath s`;
`pathMass Q θ π` is the probability of the stopped path under `(Q, θ)`; `pathPrice Q θ γ m π` is the
price of the stopped path; the solved charge enters as a nonnegative fixed point `Γ` of the pricing
map. Widened: the skeleton need not be productive; `Γ` is any nonnegative fixed point of the pricing
equation, which on a productive skeleton is the solved charge. -/
theorem log_le_tsum_log_pathPrice_law {V : Type*} [Fintype V] {G : Skeleton V} {Q γ m : G.ProdFun}
    {Γ : V → ℝ} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hQ : G.IsProperLaw Q) (s : V) :
    Real.log (Γ s) ≤ ∑' π : G.StoppedPath s, pathMass Q (solvedPolicy γ hγ hΓ) π *
      Real.log (pathPrice Q (solvedPolicy γ hγ hΓ) γ m π) := by
  exact PricedGrammars.Skeleton.log_le_tsum_log_pathPrice_law hγ hm hΓ hQ s

/-- **E-II-63(g), the policy case of equality** (II.63(g)). On a productive skeleton, at a positive
charge and positive unnormalised shares: the expected logarithm of the price at `(P, θ)` of the
stopped paths from `s` is `ln Γ(s)` exactly when `θ` is the solved policy, at the stop and at every
reference, at every production of every rule reachable from `s`.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the pricing output `P` is
`G.pricingOutput γ m` at the solved charge; the solved policy `θ*` is `solvedPolicy γ hγ` at the
solved charge; a policy of descents is `G.ConductancePolicy`, with the choice `stop` and one choice
`step` for each reference; `G.Reach s R` says that `s` reaches `R`, `s` itself included; a
stopped path from `s` is `G.StoppedPath s`; `pathMass Q θ π` is the probability of the stopped path
under `(Q, θ)`; `pathPrice Q θ γ m π` is the price of the stopped path; the solved charge enters as
a nonnegative fixed point `Γ` of the pricing map. -/
theorem tsum_log_pathPrice_policy_eq_iff {V : Type*} [Fintype V] {G : Skeleton V}
    {γ m : G.ProdFun} {Γ : V → ℝ} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hG : G.Productive) (θ : G.ConductancePolicy) (s : V) :
    ∑' π : G.StoppedPath s, pathMass (G.pricingOutput γ m Γ) θ π *
        Real.log (pathPrice (G.pricingOutput γ m Γ) θ γ m π) = Real.log (Γ s) ↔
      ∀ R, G.Reach s R → ∀ p : G.Production R,
        θ.stop R p = (solvedPolicy γ hγ hΓ).stop R p ∧
          ∀ o, θ.step R p o = (solvedPolicy γ hγ hΓ).step R p o := by
  exact PricedGrammars.Skeleton.tsum_log_pathPrice_policy_eq_iff hγ hm hΓ hG θ s

/-- **E-II-63(g), the law case of equality** (II.63(g)). At a positive charge and positive
unnormalised shares, for a proper law `Q`: the expected logarithm of the price at `(Q, θ*)` of the
stopped paths from `s` is `ln Γ(s)` exactly when `Q` is the pricing output at every rule reachable
from `s`.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the pricing output `P` is
`G.pricingOutput γ m` at the solved charge; the solved policy `θ*` is `solvedPolicy γ hγ` at the
solved charge; `G.Reach s R` says that `s` reaches `R`, `s` itself included; a stopped path from `s`
is `G.StoppedPath s`; `pathMass Q θ π` is the probability of the stopped path under `(Q, θ)`;
`pathPrice Q θ γ m π` is the price of the stopped path; the solved charge enters as a nonnegative
fixed point `Γ` of the pricing map. Widened: the skeleton need not be productive; `Γ` is any
nonnegative fixed point of the pricing equation, which on a productive skeleton is the solved
charge. -/
theorem tsum_log_pathPrice_law_eq_iff {V : Type*} [Fintype V] {G : Skeleton V} {Q γ m : G.ProdFun}
    {Γ : V → ℝ} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hQ : G.IsProperLaw Q) (s : V) :
    ∑' π : G.StoppedPath s, pathMass Q (solvedPolicy γ hγ hΓ) π *
        Real.log (pathPrice Q (solvedPolicy γ hγ hΓ) γ m π) = Real.log (Γ s) ↔
      ∀ R, G.Reach s R → ∀ p : G.Production R, Q R p = G.pricingOutput γ m Γ R p := by
  exact PricedGrammars.Skeleton.tsum_log_pathPrice_law_eq_iff hγ hm hΓ hQ s

/-- **E-II-63(g), the expected logarithm of the price under a law is at most the logarithm of its
energy** (II.63(g)). At a positive charge, positive unnormalised shares and a nonnegative fixed
point of the pricing map, let `Q` be a proper law with finite energy at `s`. The expected logarithm
of the price of a stopped path at `(Q, θ*)` from `s` is at most `ln E_Q(s)`.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the energy `E_Q` is
`G.energy Q γ m`, the least solution of the energy system in `[0, ∞]`; the solved policy `θ*` is
`solvedPolicy γ hγ` at the solved charge; a stopped path from `s` is `G.StoppedPath s`;
`pathMass Q θ π` is the probability of the stopped path under `(Q, θ)`; `pathPrice Q θ γ m π` is the
price of the stopped path; the solved charge enters as a nonnegative fixed point `Γ` of the pricing
map. Widened: the skeleton need not be productive; `Γ` is any nonnegative fixed point of the pricing
equation, which on a productive skeleton is the solved charge. -/
theorem tsum_log_pathPrice_law_le_log_energy {V : Type*} [Fintype V] {G : Skeleton V}
    {Q γ m : G.ProdFun} {Γ : V → ℝ} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hQ : G.IsProperLaw Q) (s : V) (hE : G.energy Q γ m s ≠ ∞) :
    ∑' π : G.StoppedPath s, pathMass Q (solvedPolicy γ hγ hΓ) π *
        Real.log (pathPrice Q (solvedPolicy γ hγ hΓ) γ m π) ≤
      Real.log (G.energy Q γ m s).toReal := by
  exact PricedGrammars.Skeleton.tsum_log_pathPrice_law_le_log_energy hγ hm hΓ hQ s hE

open BillExpectationWitness CriticalPair HubWitness in
/-- **E-II-63, witness W-II.63: the solved charge is `1 + √3`** (II.63, W-II.63) on `S → ⟨S⟩⟨S⟩ | a`
at the unit charge, shares `(3/2, 1/2)`.

Reading: the grammar `S → ⟨S⟩⟨S⟩ | a` is `CriticalPair.branchOrHalt`, with the shares `branchShares`
and the law `branchLaw`. -/
theorem witness_branchOrHalt_chargedLfp (R : Unit) :
    branchOrHalt.chargedLfp branchCharge branchShares R = 1 + √3 := by
  exact PricedGrammars.BillExpectationWitness.chargedLfp_branch R

open BillExpectationWitness CriticalPair HubWitness in
/-- **E-II-63, witness W-II.63: the energy is `28`** (II.63, W-II.63) on `S → ⟨S⟩⟨S⟩ | a` at the
unit charge, shares `(3/2, 1/2)`, at the law `(3/5, 2/5)`.

Reading: the grammar `S → ⟨S⟩⟨S⟩ | a` is `CriticalPair.branchOrHalt`, with the shares `branchShares`
and the law `branchLaw`; the energy `E_Q` is `G.energy Q γ m`, the least solution of the energy
system in `[0, ∞]`. -/
theorem witness_branchOrHalt_energy :
    branchOrHalt.energy branchLaw branchCharge branchShares () = 28 := by
  exact PricedGrammars.BillExpectationWitness.energy_branch

open BillExpectationWitness CriticalPair HubWitness in
/-- **E-II-63, witness W-II.63: the derivations finish with probability `2/3`** (II.63, W-II.63) on
`S → ⟨S⟩⟨S⟩ | a` at the law `(3/5, 2/5)`.

Reading: the grammar `S → ⟨S⟩⟨S⟩ | a` is `CriticalPair.branchOrHalt`, with the shares `branchShares`
and the law `branchLaw`; the probability that the derivations from a rule finish is
`G.extinctionVector Q`. -/
theorem witness_branchOrHalt_extinctionVector :
    branchOrHalt.extinctionVector branchLaw () = 2 / 3 := by
  exact PricedGrammars.BillExpectationWitness.extinctionVector_branchLaw

open BillExpectationWitness CriticalPair HubWitness in
/-- **E-II-63, witness W-II.63: the finished derivations pay `64/27`** (II.63, W-II.63) on
`S → ⟨S⟩⟨S⟩ | a` at the unit charge, shares `(3/2, 1/2)`, at the law `(3/5, 2/5)`: the sum over the
finished derivations of the probability times the bill, below the solved charge `1 + √3` and the
energy `28`.

Reading: the grammar `S → ⟨S⟩⟨S⟩ | a` is `CriticalPair.branchOrHalt`, with the shares `branchShares`
and the law `branchLaw`; the bill of a derivation is `bill Q γ m τ`. -/
theorem witness_branchOrHalt_tsum_prob_mul_bill :
    ∑' τ : branchOrHalt.Derivation (), ENNReal.ofReal
      (τ.prob branchLaw * bill branchLaw branchCharge branchShares τ) =
        ENNReal.ofReal (64 / 27) := by
  exact PricedGrammars.BillExpectationWitness.tsum_prob_mul_bill_branch

open BillExpectationWitness CriticalPair HubWitness in
/-- **E-II-63, witness W-II.63: the finished derivations do not bound the solved charge** (II.63,
W-II.63). On `S → ⟨S⟩⟨S⟩ | a` at the unit charge, the shares `(3/2, 1/2)` and the law `(3/5, 2/5)`:
the bill summed over the finished derivations, each with its probability, is smaller than the solved
charge.

Reading: the grammar `S → ⟨S⟩⟨S⟩ | a` is `CriticalPair.branchOrHalt`, with the shares `branchShares`
and the law `branchLaw`; the bill of a derivation is `bill Q γ m τ`. -/
theorem witness_branchOrHalt_tsum_prob_mul_bill_lt_solvedCharge :
    ∑' τ : branchOrHalt.Derivation (), ENNReal.ofReal
      (τ.prob branchLaw * bill branchLaw branchCharge branchShares τ) <
        ENNReal.ofReal (branchOrHalt.chargedLfp branchCharge branchShares ()) := by
  exact PricedGrammars.BillExpectationWitness.tsum_prob_mul_bill_lt_solvedCharge

open BillExpectationWitness CriticalPair HubWitness in
/-- **E-II-63, witness W-II.63′: the derivations finish with probability one** (II.63, W-II.63′) on
`S → ⟨S⟩ | a` at the law `(1/2, 1/2)`.

Reading: the grammar `S → ⟨S⟩ | a` is `HubWitness.hub 1`, with `loopShares` and `loopLaw`; the
probability that the derivations from a rule finish is `G.extinctionVector Q`. -/
theorem witness_hub_extinctionVector_eq_one :
    (HubWitness.hub 1).extinctionVector loopLaw () = 1 := by
  exact PricedGrammars.BillExpectationWitness.extinctionVector_loop

open BillExpectationWitness CriticalPair HubWitness in
/-- **E-II-63, witness W-II.63′: the energy is infinite** (II.63, W-II.63′) on `S → ⟨S⟩ | a` at the
unit charge, shares `(1/5, 9/5)` and the law `(1/2, 1/2)`, although its derivations finish with
probability one.

Reading: the grammar `S → ⟨S⟩ | a` is `HubWitness.hub 1`, with `loopShares` and `loopLaw`; the
energy `E_Q` is `G.energy Q γ m`, the least solution of the energy system in `[0, ∞]`. -/
theorem witness_hub_energy_eq_top :
    (HubWitness.hub 1).energy loopLaw (fun _ _ => 1) loopShares () = ⊤ := by
  exact PricedGrammars.BillExpectationWitness.energy_loop

end StatementsII63

section StatementsII64

open StoppedPath
open scoped NNReal

/-! ### II.64 — the exchange rate at the wall -/

/-- **E-II-64(a), with one critical class of height one the exchange rate has a limit at the wall**
(II.64(a)). Let proper subcritical laws `Q t` tend to `Q'` along a countably generated filter (a
sequence, or a real parameter that tends to a limit), let `C` be a critical class of `Q'` that `s`
reaches through productions of positive probability, and let every critical class within the reach
of `s` lead to `C`. Critical classes above `C`, one above another, are allowed. For the left Perron
vector `u` that vanishes off the reach of `s`, the exchange rate from a positive charge `A` to a
charge `B` tends to `Σ_R u(R)·d^B(R) / Σ_R u(R)·d^A(R)`, the same limit along every such approach.

Reading: the exchange rate is `G.exchangeRate`; a critical class is a class of the mean matrix with
`componentRadius` one; the charge per node `d^γ_Q` is `G.chargePerNode γ Q`; a left Perron vector of
the mean matrix is `G.IsLeftPerronVector`. -/
theorem tendsto_exchangeRate_of_critical_class_heightOne {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {ι : Type*} {l : Filter ι} {Q' : G.ProdFun} {C : Finset V} {s : V}
    [l.IsCountablyGenerated] {Q : ι → G.ProdFun} (hQ : ∀ᶠ (t : ι) in l, G.IsProperLaw (Q t))
    (hsub : ∀ᶠ (t : ι) in l, G.IsSubcriticalLaw (Q t)) (hQt : Tendsto Q l (𝓝 Q'))
    (hCl : (G.meanMatrix Q').IsClass ↑C) (hC : (G.meanMatrix Q').componentRadius C = 1)
    (hsC : ∃ T ∈ C, CountFlow.UsedReaches G (fun T q => 0 < Q' T q) s T)
    (hlast : ∀ (K : Finset V), (G.meanMatrix Q').IsClass ↑K →
      (G.meanMatrix Q').componentRadius K = 1 → (∃ T ∈ K,
        Relation.ReflTransGen (Condensation.Refs G) s T) →
          ∃ T ∈ K, ∃ T' ∈ C, (G.meanMatrix Q').Reachable T T')
    {u : V → ℝ} (hu : G.IsLeftPerronVector Q' u)
    (hus : ∀ R, ¬Relation.ReflTransGen (Condensation.Refs G) s R → u R = 0) {A : G.ProdFun}
    (hA : G.IsPositiveCharge A) (B : G.ProdFun) :
    Tendsto (fun t => G.exchangeRate (Q t) A B s) l
      (𝓝 ((∑ R, u R * G.chargePerNode B Q' R) / ∑ R, u R * G.chargePerNode A Q' R)) := by
  exact PricedGrammars.Skeleton.tendsto_exchangeRate_of_critical_class_heightOne hQ hsub hQt hCl hC
    hsC
    hlast hu hus hA B

/-- **E-II-64(a), with one critical class of height one the entropy per unit of expected charge has
a limit at the wall** (II.64(a)). Let proper subcritical laws tend to `Q'` along a countably
generated filter (a sequence, or a real parameter that tends to a limit), let `C` be a critical
class of `Q'` that `s` reaches through productions of positive probability, and let every critical
class within the reach of `s` lead to `C`. For the left Perron vector `u` that vanishes off the
reach of `s`, at a positive charge `A` the entropy from `s` over the expected `A`-charge tends to
`Σ_R u(R)·H(R) / Σ_R u(R)·d^A(R)`, `H(R)` the entropy of the row of `R` under `Q'`.

Reading: the entropy rate per unit charge is `G.entropyRatePerCharge`; a critical class is a class
of the mean matrix with `componentRadius` one; the charge per node `d^γ_Q` is `G.chargePerNode γ Q`;
a left Perron vector of the mean matrix is `G.IsLeftPerronVector`. -/
theorem tendsto_entropyRatePerCharge_of_critical_class_heightOne {V : Type*} [Fintype V]
    [DecidableEq V] {G : Skeleton V} {ι : Type*} {l : Filter ι} {Q' : G.ProdFun} {C : Finset V}
    {s : V} [l.IsCountablyGenerated] {Q : ι → G.ProdFun}
    (hQ : ∀ᶠ (t : ι) in l, G.IsProperLaw (Q t)) (hsub : ∀ᶠ (t : ι) in l, G.IsSubcriticalLaw (Q t))
    (hQt : Tendsto Q l (𝓝 Q')) (hCl : (G.meanMatrix Q').IsClass ↑C)
    (hC : (G.meanMatrix Q').componentRadius C = 1)
    (hsC : ∃ T ∈ C, CountFlow.UsedReaches G (fun T q => 0 < Q' T q) s T)
    (hlast : ∀ (K : Finset V), (G.meanMatrix Q').IsClass ↑K →
      (G.meanMatrix Q').componentRadius K = 1 → (∃ T ∈ K,
        Relation.ReflTransGen (Condensation.Refs G) s T) →
          ∃ T ∈ K, ∃ T' ∈ C, (G.meanMatrix Q').Reachable T T')
    {u : V → ℝ} (hu : G.IsLeftPerronVector Q' u)
    (hus : ∀ R, ¬Relation.ReflTransGen (Condensation.Refs G) s R → u R = 0) {A : G.ProdFun}
    (hA : G.IsPositiveCharge A) :
    Tendsto (fun t => G.entropyRatePerCharge (Q t) A s) l
      (𝓝 ((∑ R, u R * DerivationLaw.ruleEntropy G Q' R) /
        ∑ R, u R * G.chargePerNode A Q' R)) := by
  exact PricedGrammars.Skeleton.tendsto_entropyRatePerCharge_of_critical_class_heightOne hQ hsub hQt
    hCl hC hsC hlast hu hus hA

/-- **E-II-64(a), a critical class carries a left Perron vector** (II.64(a)). Let nonnegative rows
have a mean matrix of radius one, attained on `C`. Some left Perron vector vanishes at every rule
that `C` does not reach through productions of positive probability.

Reading: spectral radii are `Matrix.realRadius`; a critical class is a class of the mean matrix with
`componentRadius` one; a left Perron vector of the mean matrix is `G.IsLeftPerronVector`. -/
theorem exists_isLeftPerronVector_of_critical_class {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {Q' : G.ProdFun} (hQ' : ∀ R (p : G.Production R), 0 ≤ Q' R p)
    (hρ : (G.meanMatrix Q').realRadius = 1) {C : Finset V}
    (hC : (G.meanMatrix Q').componentRadius C = 1) :
    ∃ u : V → ℝ, G.IsLeftPerronVector Q' u ∧ ∀ R, u R ≠ 0 →
      ∃ T ∈ C, CountFlow.UsedReaches G (fun T q => 0 < Q' T q) T R := by
  exact PricedGrammars.Skeleton.exists_isLeftPerronVector_of_critical_class hQ' hρ hC

/-- **E-II-64(a), with one critical class of height one the left Perron vector is unique up to a
factor** (II.64(a)). Let nonnegative rows have a mean matrix of radius one, and let `C` be a
critical class to which every critical class within the reach of `s` leads. Let `u` be a left Perron
vector that vanishes off the reach of `s`. Every nonnegative vector that the mean matrix fixes on
the left and that vanishes off the reach of `s` is a multiple of `u`.

Reading: spectral radii are `Matrix.realRadius`; a critical class is a class of the mean matrix with
`componentRadius` one; a left Perron vector of the mean matrix is `G.IsLeftPerronVector`. -/
theorem exists_eq_mul_of_critical_class_heightOne {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {Q' : G.ProdFun} {C : Finset V} {s : V}
    (hQ' : ∀ R (p : G.Production R), 0 ≤ Q' R p) (hρ : (G.meanMatrix Q').realRadius = 1)
    (hCl : (G.meanMatrix Q').IsClass ↑C) (hC : (G.meanMatrix Q').componentRadius C = 1)
    (hlast : ∀ (K : Finset V), (G.meanMatrix Q').IsClass ↑K →
      (G.meanMatrix Q').componentRadius K = 1 → (∃ T ∈ K,
        Relation.ReflTransGen (Condensation.Refs G) s T) →
          ∃ T ∈ K, ∃ T' ∈ C, (G.meanMatrix Q').Reachable T T')
    {u : V → ℝ} (hu : G.IsLeftPerronVector Q' u)
    (hus : ∀ R, ¬Relation.ReflTransGen (Condensation.Refs G) s R → u R = 0) {w : V → ℝ}
    (hw0 : ∀ R, 0 ≤ w R) (hws : ∀ R, ¬Relation.ReflTransGen (Condensation.Refs G) s R → w R = 0)
    (hwr : ∀ S, (w ᵥ* G.meanMatrix Q') S = 1 * w S) :
    ∃ c : ℝ, ∀ R, w R = c * u R := by
  exact PricedGrammars.Skeleton.exists_eq_mul_of_critical_class_heightOne hQ' hρ hCl hC hlast hu hus
    hw0 hws hwr

/-- **E-II-64(a), the exchange rate at a moving share scale** (II.64(a)). Let proper laws `Q t` tend
to `Q'` along a countably generated filter (a sequence, or a real parameter that tends to a limit),
and let share scales `σ t` above the radii of their mean matrices tend to `r`. Let `C` be a class of
radius `r` of the limit law that `s` reaches through productions of positive probability, and to
which every class of radius `r` within the reach of `s` leads. Let `u ≥ 0` be a nonzero left
eigenvector at `r` of the mean matrix of `Q'` that vanishes off the reach of `s`. For a positive
charge `A` and a charge `B`, the quotient of the expected `B`-charge from `s` by the expected
`A`-charge from `s`, both at the share scale `σ t`, tends to `Σ_R u(R)·d^B(R) / Σ_R u(R)·d^A(R)`.

Reading: spectral radii are `Matrix.realRadius`; the expected charge at the share scale `σ` is
`G.discountedExpectedCharge`, and a class of radius `r` is a component whose `componentRadius` is
`r`; the charge per node `d^γ_Q` is `G.chargePerNode γ Q`. -/
theorem tendsto_discountedExpectedCharge_div_of_last_class {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {ι : Type*} {l : Filter ι} {Q' : G.ProdFun} {C : Finset V} {s : V}
    [l.IsCountablyGenerated] {Q : ι → G.ProdFun} {σ : ι → ℝ} {r : ℝ}
    (hQ : ∀ᶠ (t : ι) in l, G.IsProperLaw (Q t))
    (hσ : ∀ᶠ (t : ι) in l, (G.meanMatrix (Q t)).realRadius < σ t) (hQt : Tendsto Q l (𝓝 Q'))
    (hσt : Tendsto σ l (𝓝 r)) (hCl : (G.meanMatrix Q').IsClass ↑C)
    (hC : (G.meanMatrix Q').componentRadius C = r)
    (hsC : ∃ T ∈ C, CountFlow.UsedReaches G (fun T q => 0 < Q' T q) s T)
    (hlast : ∀ (K : Finset V), (G.meanMatrix Q').IsClass ↑K →
      (G.meanMatrix Q').componentRadius K = r → (∃ T ∈ K,
        Relation.ReflTransGen (Condensation.Refs G) s T) →
          ∃ T ∈ K, ∃ T' ∈ C, (G.meanMatrix Q').Reachable T T')
    {u : V → ℝ} (hu0 : ∀ R, 0 ≤ u R) (hune : u ≠ 0)
    (hur : ∀ S, (u ᵥ* G.meanMatrix Q') S = r * u S)
    (hus : ∀ R, ¬Relation.ReflTransGen (Condensation.Refs G) s R → u R = 0) {A : G.ProdFun}
    (hA : G.IsPositiveCharge A) (B : G.ProdFun) :
    Tendsto (fun t => G.discountedExpectedCharge B (Q t) (σ t) s /
        G.discountedExpectedCharge A (Q t) (σ t) s) l
      (𝓝 ((∑ R, u R * G.chargePerNode B Q' R) / ∑ R, u R * G.chargePerNode A Q' R)) := by
  exact PricedGrammars.Skeleton.tendsto_discountedExpectedCharge_div_of_last_class hQ hσ hQt hσt
    hCl hC hsC hlast hu0 hune hur hus hA B

open ChainedClassesWitness in
/-- **E-II-64(a), a critical class above another does not enter the limit** (II.64(a)). On
`A → ⟨A⟩⟨A⟩ | ⟨B⟩`, `B → ⟨B⟩⟨B⟩ | b`, each rule taking its production with two references with
probability `1/2 − ε`: the exchange rate from `A`, from the unit charge to the charge `1` at `A` and
`3` at `B`, tends to `3` as `ε` decreases to `0`, the value of `B` alone.

Reading: the grammar is `chain`, `A` is `0` and `B` is `1`, and the laws are `rows ε`; the exchange
rate is `G.exchangeRate`. -/
theorem witness_chainedClasses_tendsto_exchangeRate :
    Tendsto (fun ε => chain.exchangeRate (rows ε) (fun _ _ => 1)
      (fun R _ => if R = 0 then 1 else 3) 0) (𝓝[>] 0) (𝓝 3) := by
  exact PricedGrammars.ChainedClassesWitness.tendsto_exchangeRate_rows

/-- **E-II-64(b), the limits of the exchange rate at the wall are exactly the closed range of the
critical components of height one** (II.64(b)). On a productive skeleton let `Q` be proper and
strictly positive with radius at most one, let `𝓛` be the critical components of height one for `s`,
one or more, and give each `C ∈ 𝓛` a left Perron vector `ũ^C` that vanishes off the rules `C`
reaches. For a positive charge `A` and a charge `B`, the limits of the exchange rate from `s` along
sequences of safe laws that tend to `Q` are the points of the closed interval from the least to the
greatest of the quotients `Σ_R ũ^C(R)·d^B(R) / Σ_R ũ^C(R)·d^A(R)`.

Reading: spectral radii are `Matrix.realRadius`; the exchange rate is `G.exchangeRate`; the charge
per node `d^γ_Q` is `G.chargePerNode γ Q`; a critical component of height one is
`G.IsHeightOneCriticalComponent Q s C`; a left Perron vector of the mean matrix is
`G.IsLeftPerronVector`. -/
theorem setOf_tendsto_exchangeRate_eq_Icc {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    (hprod : G.Productive) {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q)
    (hcrit : (G.meanMatrix Q).realRadius ≤ 1) {s : V} {𝓛 : Finset (Finset V)}
    (h𝓛 : ∀ (C : Finset V), C ∈ 𝓛 ↔ G.IsHeightOneCriticalComponent Q s C) (hne : 𝓛.Nonempty)
    {u : Finset V → V → ℝ} (hu : ∀ C ∈ 𝓛, G.IsLeftPerronVector Q (u C))
    (huC : ∀ C ∈ 𝓛, ∀ R, u C R ≠ 0 → ∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) T R)
    {A : G.ProdFun} (hA : G.IsPositiveCharge A) (B : G.ProdFun) :
    {x : ℝ | ∃ P : ℕ → G.ProdFun, (∀ n, G.IsSafeLaw (P n)) ∧ Tendsto P atTop (𝓝 Q) ∧
      Tendsto (fun n => G.exchangeRate (P n) A B s) atTop (𝓝 x)} =
      Set.Icc
        (𝓛.inf' hne fun C =>
          (∑ R, u C R * G.chargePerNode B Q R) / ∑ R, u C R * G.chargePerNode A Q R)
        (𝓛.sup' hne fun C =>
          (∑ R, u C R * G.chargePerNode B Q R) / ∑ R, u C R * G.chargePerNode A Q R) := by
  exact PricedGrammars.Skeleton.setOf_tendsto_exchangeRate_eq_Icc hprod hQp hQ hcrit h𝓛 hne hu huC
    hA B

/-- **E-II-64(b), the limits of the entropy per unit of expected charge at the wall are exactly a
closed interval** (II.64(b)). On a productive skeleton let `Q` be proper and strictly positive with
radius at most one, `𝓛` the critical components of height one for `s`, one or more, each with a left
Perron vector `ũ^C` that vanishes off the rules `C` reaches. At a positive charge `A` the limits of
the entropy from `s` over the expected `A`-charge, along sequences of safe laws that tend to `Q`,
are the points from the least to the greatest of the quotients
`Σ_R ũ^C(R)·H(R) / Σ_R ũ^C(R)·d^A(R)`, `H(R)` the entropy of the row of `R` under `Q`.

Reading: spectral radii are `Matrix.realRadius`; the entropy rate per unit charge is
`G.entropyRatePerCharge`; the charge per node `d^γ_Q` is `G.chargePerNode γ Q`; a critical component
of height one is `G.IsHeightOneCriticalComponent Q s C`; a left Perron vector of the mean matrix is
`G.IsLeftPerronVector`. -/
theorem setOf_tendsto_entropyRatePerCharge_eq_Icc {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} (hprod : G.Productive) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius ≤ 1) {s : V}
    {𝓛 : Finset (Finset V)} (h𝓛 : ∀ (C : Finset V), C ∈ 𝓛 ↔ G.IsHeightOneCriticalComponent Q s C)
    (hne : 𝓛.Nonempty) {u : Finset V → V → ℝ} (hu : ∀ C ∈ 𝓛, G.IsLeftPerronVector Q (u C))
    (huC : ∀ C ∈ 𝓛, ∀ R, u C R ≠ 0 → ∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) T R)
    {A : G.ProdFun} (hA : G.IsPositiveCharge A) :
    {x : ℝ | ∃ P : ℕ → G.ProdFun, (∀ n, G.IsSafeLaw (P n)) ∧ Tendsto P atTop (𝓝 Q) ∧
      Tendsto (fun n => G.entropyRatePerCharge (P n) A s) atTop (𝓝 x)} =
      Set.Icc
        (𝓛.inf' hne fun C =>
          (∑ R, u C R * DerivationLaw.ruleEntropy G Q R) / ∑ R, u C R * G.chargePerNode A Q R)
        (𝓛.sup' hne fun C =>
          (∑ R, u C R * DerivationLaw.ruleEntropy G Q R) /
            ∑ R, u C R * G.chargePerNode A Q R) := by
  exact PricedGrammars.Skeleton.setOf_tendsto_entropyRatePerCharge_eq_Icc hprod hQp hQ hcrit h𝓛
    hne hu huC hA

open PathDependentWallWitness in
/-- **E-II-64(b), every value strictly between the rates of two critical classes of height one is a
limit** (II.64(b)). On `S → ⟨A⟩ | ⟨B⟩ | s`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b`, at a positive charge
`γ` and a charge `δ`, let `c` lie strictly between the exchange rates `δ_A/γ_A` and `δ_B/γ_B` of the
two critical classes, `δ_A` and `γ_A` the sums of the charges over the two productions of `A`, and
`δ_B`, `γ_B` those of `B`. For every `r` with `0 < r < 1/2` there is `κ > 0` such that, along the
laws below as `ε` decreases to `0`, the laws are eventually subcritical and the exchange rate at `S`
tends to `c`.

Reading: the grammar is `skeleton`, with `S`, `A`, `B` as `0`, `1`, `2`, and the laws are
`law r ε (κ * ε)`, whose row at `S` is `(r, r, 1 − 2r)` and whose stays at `A` and `B` have the
probabilities `1/2 − ε` and `1/2 − κε`; the exchange rate is `G.exchangeRate`. -/
theorem witness_pathDependentWall_exists_tendsto_exchangeRate
    {γ : PathDependentWallWitness.skeleton.ProdFun}
    (hγ : PathDependentWallWitness.skeleton.IsPositiveCharge γ)
    (δ : PathDependentWallWitness.skeleton.ProdFun) {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) {c : ℝ}
    (hc : (∑ q, δ 1 q) / ∑ q, γ 1 q < c ∧ c < (∑ q, δ 2 q) / ∑ q, γ 2 q ∨
      (∑ q, δ 2 q) / ∑ q, γ 2 q < c ∧ c < (∑ q, δ 1 q) / ∑ q, γ 1 q) :
    ∃ κ : ℝ, 0 < κ ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), skeleton.IsSubcriticalLaw (law r ε (κ * ε))) ∧
      Tendsto (fun ε => skeleton.exchangeRate (law r ε (κ * ε)) γ δ 0) (𝓝[>] 0) (𝓝 c) := by
  exact PricedGrammars.PathDependentWallWitness.exists_tendsto_exchangeRate_of_between hγ δ hr0 hr
    hc

end StatementsII64

section StatementsII65

open StoppedPath
open scoped NNReal

/-! ### II.65 — the share scale and the entropy -/

open ScaleEntropyWitness DerivationLaw in
/-- **E-II-65, the pricing output at a share scale** (II.65). On `S → ⟨A⟩ | b`, `A → a` at the unit
charge and the shares `u·(3/2, 1/2)` at `S`, `u` at `A`: at every `u > 0` the pricing output is
proper and subcritical, and it takes the reference with probability `3u/(1 + 4u)`.

Reading: the grammar is `refOrStop`, `S` is `false` and `A` is `true`, and the pricing output at the
scale `u` is `scaledLaw u`. -/
theorem witness_refOrStop_isSubcriticalLaw_scaledLaw {u : ℝ} (hu : 0 < u) :
    refOrStop.IsProperLaw (scaledLaw u) ∧ refOrStop.IsSubcriticalLaw (scaledLaw u) ∧
      scaledLaw u false (0 : Fin 2) = 3 * u / (1 + 4 * u) := by
  exact PricedGrammars.ScaleEntropyWitness.isSubcriticalLaw_scaledLaw hu

open ScaleEntropyWitness DerivationLaw in
/-- **E-II-65, raising the share scale can lower the entropy** (II.65). On `S → ⟨A⟩ | b`, `A → a` at
the unit charge and the shares `u·(3/2, 1/2)` at `S`, `u` at `A`: the entropy of the derivations
from `S` under the pricing output is `ln 2` at `u = 1/2` and strictly decreasing in `u` from there
on.

Reading: the grammar is `refOrStop`, `S` is `false` and `A` is `true`, and the pricing output at the
scale `u` is `scaledLaw u`; the entropy of the derivations from a rule is `logDiversity`. -/
theorem witness_refOrStop_strictAntiOn_logDiversity :
    logDiversity refOrStop (scaledLaw (1 / 2)) false = Real.log 2 ∧
      StrictAntiOn (fun u => logDiversity refOrStop (scaledLaw u) false) (Set.Ici (1 / 2)) := by
  exact PricedGrammars.ScaleEntropyWitness.strictAntiOn_logDiversity_scaledLaw

end StatementsII65

/-! ### II.161 — the total charge of a derivation, and what `N` draws show -/

/-- **E-II-161(a)** (II.161(a), the transform of the total charge). For every charge `γ ≥ 0` and
every rule `R` with `q_R > 0`, as `t ↓ 0`,
`(1 − (1/q_R) Σ_τ Q(τ) e^{−t Γ_γ(τ)}) / t^{2^{−height_cr(R)}} → c^γ_R`, the sum over the derivations
from `R`, `Γ_γ(τ)` the total charge of `τ`.

Reading: the sum over the derivations is `G.chargeTransform Q γ t R`. -/
theorem tendsto_one_sub_chargeTransform_div_rpow {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {γ : G.ProdFun}
    (hγ : ∀ R p, 0 ≤ γ R p) {R : V} (hR : 0 < G.extinctionVector Q R) :
    Tendsto (fun t => (1 - G.chargeTransform Q γ t R / G.extinctionVector Q R) /
      t ^ ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹) (𝓝[>] 0) (𝓝 (G.chargeConstant Q hQ γ R)) := by
  exact Skeleton.tendsto_one_sub_chargeTransform_div_rpow hQ hγ hR

/-- **E-II-161(b)** (II.161(b), the tail of the total charge at positive critical height). Let
`γ ≥ 0` and `k := height_cr(R) ≥ 1`. As the real `x` tends to infinity,
`x^{2^{−k}} Q_R(x < Γ_γ(τ) < ∞) → q_R c^γ_R / Γ(1 − 2^{−k})`.

Reading: `Q_R(x < Γ_γ(τ) < ∞)` is the sum of the probabilities of the finite derivations of total
charge above `x`. -/
theorem tendsto_rpow_mul_tail_pathStat {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {γ : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p) {R : V}
    (hR : 1 ≤ G.criticalHeight Q R) :
    Tendsto (fun x : ℝ => x ^ ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹ *
      ∑' τ : G.Derivation R, if x < τ.pathStat γ then τ.prob Q else 0) atTop
      (𝓝 (G.extinctionVector Q R * G.chargeConstant Q hQ γ R /
        Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹))) := by
  exact Skeleton.tendsto_rpow_mul_tail_pathStat hQ hγ hR

/-- **E-II-161(b)** (II.161(b), the tail at critical height zero). For every charge `γ` there are
`ε > 0` and `K` with `Q_R(x < Γ_γ(τ) < ∞) ≤ K e^{−ε x}` at every rule of critical height zero and
every real `x`.

Reading: as in the preceding statement; `γ` may take any real values. -/
theorem exists_exp_tail_pathStat {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (γ : G.ProdFun) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ K : ℝ, ∀ R, G.criticalHeight Q R = 0 → ∀ x : ℝ,
      (∑' τ : G.Derivation R, if x < τ.pathStat γ then τ.prob Q else 0) ≤
        K * Real.exp (-(ε * x)) := by
  exact Skeleton.exists_exp_tail_pathStat hQ γ

open ProbabilityTheory.Occupancy in
/-- **E-II-161(c)** (II.161(c), one critical height, three readings of a sample). Let
`k := height_cr(R) ≥ 1`, `a := 2^{−k}`, and draw independently from `Q_R` conditioned on finishing.
Then `q_R > 0`, and with `C := c^s_R / Γ(1 − a) > 0`, `s` the surprisal charge `−ln Q(p|R)`: the
largest size among `N` draws, over `N^{2^k}`, converges in law to the Fréchet law of shape `a` with
constant `c^size_R / Γ(1 − a) > 0`; the number of distinct derivations among `N` draws, times
`(ln N)^a / N`, tends to `C`, in mean and almost surely; and the probability that the next draw is a
derivation not drawn before, times `(ln N)^a`, tends to `C`.

Reading: the law of one draw is `G.conditionedDerivPMF Q hQ R hR`; convergence in law is that of the
distribution functions at every real; the last conjunct is `newValueProb`, the probability that draw
`N + 1` differs from the first `N`. -/
theorem draws_of_one_le_criticalHeight {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {R : V} (hk : 1 ≤ G.criticalHeight Q R) :
    ∃ hR : 0 < G.extinctionVector Q R, ∃ a C : ℝ, a = ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹ ∧
      C = G.chargeConstant Q hQ (G.codeStat Q) R / Real.Gamma (1 - a) ∧ 0 < C ∧
      0 < G.sizeConstant Q hQ R / Real.Gamma (1 - a) ∧
      (∀ x : ℝ, Tendsto (fun N : ℕ => cdf ((Measure.pi fun _ : Fin N =>
          (G.conditionedDerivPMF Q hQ R hR).toMeasure).map fun ω =>
            (sampleMax DerivationLaw.nodeCount N ω : ℝ) / (N : ℝ) ^ (2 ^ G.criticalHeight Q R)) x)
                atTop
        (𝓝 (cdf (frechetMeasure a (G.sizeConstant Q hQ R / Real.Gamma (1 - a))) x))) ∧
      Tendsto (fun N : ℕ => (∫ ω, ((distinctCount ω : ℕ) : ℝ)
          ∂(Measure.pi fun _ : Fin N => (G.conditionedDerivPMF Q hQ R hR).toMeasure)) *
        (Real.log N ^ a / N)) atTop (𝓝 C) ∧
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (G.conditionedDerivPMF Q hQ R hR).toMeasure),
        Tendsto (fun N : ℕ => distinctCountUpto N ω * (Real.log N ^ a / N)) atTop (𝓝 C)) ∧
      Tendsto (fun N : ℕ => Real.log N ^ a *
        newValueProb (G.conditionedDerivPMF Q hQ R hR).toMeasure N) atTop (𝓝 C) := by
  exact Skeleton.draws_of_one_le_criticalHeight hQ hk

/-- **E-II-161(d)** (II.161(d), the largest total charge). Let `k := height_cr(R) ≥ 1` and `γ ≥ 0` a
charge with `c^γ_R > 0`. The largest total charge among `N` independent draws from `Q_R` conditioned
on finishing, over `N^{2^k}`, converges in law to the Fréchet law of shape `2^{−k}` with constant
`c^γ_R / Γ(1 − 2^{−k})`.

Reading: `c^γ_R > 0` holds at a charge positive on the productions of positive probability
(`Skeleton.chargeConstant_pos`). -/
theorem tendsto_cdf_realSampleMax_pathStat {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {γ : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p) {R : V}
    (hk : 1 ≤ G.criticalHeight Q R) (hR : 0 < G.extinctionVector Q R)
    (hc : 0 < G.chargeConstant Q hQ γ R) (x : ℝ) :
    Tendsto (fun N : ℕ => cdf ((Measure.pi fun _ : Fin N =>
        (G.conditionedDerivPMF Q hQ R hR).toMeasure).map fun ω =>
      realSampleMax (fun τ => τ.pathStat γ) N ω / (N : ℝ) ^ (2 ^ G.criticalHeight Q R)) x)
      atTop (𝓝 (cdf (frechetMeasure ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹
        (G.chargeConstant Q hQ γ R / Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹))) x)) := by
  exact Skeleton.tendsto_cdf_realSampleMax_pathStat hQ hγ hk hR hc x

open ProbabilityTheory.Occupancy in
/-- **E-II-161(e)** (II.161(e), images and words, above). Let `k`, `a`, `C` be as at II.161(c) and
`b > C`. For every map `φ` of the derivations from `R` the number of distinct images among `N` draws
is at most `b N / (ln N)^a` from some `N` on, in mean and almost surely.

Reading: at the yield map the images are words. -/
theorem eventually_distinctCount_comp_le_conditionedDerivPMF {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {R : V} (hk : 1 ≤ G.criticalHeight Q R)
    (hR : 0 < G.extinctionVector Q R) {b : ℝ}
    (hb : G.chargeConstant Q hQ (G.codeStat Q) R /
      Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹) < b)
    {Y : Type*} (φ : G.Derivation R → Y) :
    (∀ᶠ N : ℕ in atTop, (∫ ω, ((distinctCount (φ ∘ ω) : ℕ) : ℝ)
        ∂(Measure.pi fun _ : Fin N => (G.conditionedDerivPMF Q hQ R hR).toMeasure)) ≤
          b * (N / Real.log N ^ ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹)) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (G.conditionedDerivPMF Q hQ R hR).toMeasure),
        ∀ᶠ N : ℕ in atTop, distinctCountUpto N (φ ∘ ω) ≤
          b * (N / Real.log N ^ ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹) := by
  exact Skeleton.eventually_distinctCount_comp_le_conditionedDerivPMF hQ hk hR hb φ

open ProbabilityTheory.Occupancy in
/-- **E-II-161(e)** (II.161(e), images and words, below). Let `b < C` and let at most `K ≥ 1`
derivations of positive probability share an image under `φ`. The number of distinct images among
`N` draws is at least `(b / K) N / (ln N)^a` from some `N` on, in mean and almost surely.

Reading: `BoundedFibers φ P K` is the hypothesis on `φ`, `P` the law of one draw. -/
theorem eventually_le_distinctCount_comp_conditionedDerivPMF {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {R : V} (hk : 1 ≤ G.criticalHeight Q R)
    (hR : 0 < G.extinctionVector Q R) {b : ℝ}
    (hb : b < G.chargeConstant Q hQ (G.codeStat Q) R /
      Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹))
    {Y : Type*} (φ : G.Derivation R → Y) {K : ℕ} (hK0 : 0 < K)
    (hK : BoundedFibers φ (G.conditionedDerivPMF Q hQ R hR).toMeasure K) :
    (∀ᶠ N : ℕ in atTop, b / K * (N / Real.log N ^ ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹) ≤
        ∫ ω, ((distinctCount (φ ∘ ω) : ℕ) : ℝ)
          ∂(Measure.pi fun _ : Fin N => (G.conditionedDerivPMF Q hQ R hR).toMeasure)) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (G.conditionedDerivPMF Q hQ R hR).toMeasure),
        ∀ᶠ N : ℕ in atTop, b / K * (N / Real.log N ^ ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹) ≤
          distinctCountUpto N (φ ∘ ω) := by
  exact Skeleton.eventually_le_distinctCount_comp_conditionedDerivPMF hQ hk hR hb φ hK0 hK

/-! ### Supporting mathematics (II.M1–II.M9, II.M100, II.M101, II.M160) -/

/-- **E-II-M1(a)** (II.M1(a), the Cauchy–Hadamard theorem in `[0, ∞]`: finite below the radius).
Let `a(z) := Σ_n a_n zⁿ` have coefficients `a_n ∈ [0, ∞]`, read at `z ∈ [0, ∞]` in `[0, ∞]`, and
let `x_a := (limsup_n a_n^{1/n})^{-1} ∈ [0, ∞]` be its radius of convergence. If every `a_n` is
finite and `z < x_a`, then `a(z) < ∞`.

Reading: the series is `a : PowerSeries ℝ≥0∞`, `a_n` is `PowerSeries.coeff n a`; `a(z)` is
`PowerSeries.evalENNReal a z = Σ' n, a_n * z ^ n`, computed in `[0, ∞]`; `x_a` is
`PowerSeries.radiusENNReal a`, the inverse in `[0, ∞]` of `PowerSeries.coeffGrowthRate a =
limsup_n a_n ^ (1 / n)`; "every `a_n` finite" is `a_n ≠ ⊤`, and `a(z) < ∞` is `a(z) ≠ ⊤`. -/
theorem evalENNReal_ne_top_of_lt_radiusENNReal {a : PowerSeries ℝ≥0∞}
    (ha : ∀ n, PowerSeries.coeff n a ≠ ⊤) {z : ℝ≥0∞} (hz : z < PowerSeries.radiusENNReal a) :
    PowerSeries.evalENNReal a z ≠ ⊤ := by
  exact PowerSeries.evalENNReal_ne_top_of_lt_radiusENNReal ha hz

/-- **E-II-M1(b)** (II.M1(b), the Cauchy–Hadamard theorem in `[0, ∞]`: infinite above the radius).
With `a(z)` and `x_a` as in (a): if `x_a < z`, then `a(z) = ∞`.

Reading: as in `evalENNReal_ne_top_of_lt_radiusENNReal`; no finiteness of the coefficients is
asked, as in the clause. -/
theorem evalENNReal_eq_top_of_radiusENNReal_lt {a : PowerSeries ℝ≥0∞} {z : ℝ≥0∞}
    (hz : PowerSeries.radiusENNReal a < z) : PowerSeries.evalENNReal a z = ⊤ := by
  exact PowerSeries.evalENNReal_eq_top_of_radiusENNReal_lt hz

/-- **E-II-M2, the slopes are bounded** (II.M2, superadditive functions on an additively closed
set of sizes: `L_f` is finite). Let `ℰ ⊆ ℕ` be closed under addition and hold a size other than
`0`, and let `f : ℕ → ℝ` satisfy `f(s) + f(s′) ≤ f(s + s′)` for `s, s′ ∈ ℰ` and `f(s) ≤ c₁ s + c₀`
on `ℰ` for real `c₁`, `c₀`. Then `L_f := sup{f(s)/s : s ∈ ℰ, s ≠ 0}` is finite (and `f(s)/s → L_f`
as `s → ∞` in `ℰ`: `fekete_exists_forall_abs_sub_le`).

Reading: `ℰ` is `S : Set ℕ`, `f` is `h`, `c₁` is `M` and `c₀` is `B`; the set of slopes
`{f(s)/s : s ∈ ℰ, s ≠ 0}` is `Fekete.slopes h S`, and "`L_f` is finite" is that this set is bounded
above (with the nonzero size of `ℰ` it is nonempty, so its supremum `Fekete.feketeLim h S` is a
real number).

Widened: only the affine bound `hub` is read; closure under addition,
superadditivity and the nonzero size are not (an empty set of slopes is bounded above). -/
theorem fekete_bddAbove_slopes {S : Set ℕ} {h : ℕ → ℝ} {M B : ℝ}
    (hub : ∀ s ∈ S, h s ≤ M * s + B) : BddAbove (Fekete.slopes h S) := by
  exact Fekete.bddAbove_slopes hub

/-- **E-II-M2, the limit** (II.M2, superadditive functions on an additively closed set of sizes:
`f(s)/s → L_f`). Under the hypotheses of `fekete_bddAbove_slopes`, `f(s)/s → L_f` as `s → ∞`
in `ℰ`, `L_f := sup{f(s)/s : s ∈ ℰ, s ≠ 0}`.

Reading: `ℰ`, `f`, `c₁`, `c₀` as in `fekete_bddAbove_slopes`; "closed under addition" is
`Fekete.AddClosed S`, the superadditivity on `ℰ` is `Fekete.SuperadditiveOn h S`, the size other
than `0` is `s₁ ∈ S`, `s₁ ≠ 0`; `L_f` is `Fekete.feketeLim h S`, the supremum of the slopes. The
limit is carried in its `ε`–`N` form: for every `ε > 0` there is `N` with `|f(s) − L_f s| ≤ ε s`
at every `s ∈ ℰ` with `s ≥ N`, that is `|f(s)/s − L_f| ≤ ε` at every nonzero such `s`; `ℰ` holds
every multiple of `s₁`, so it is infinite and this is the limit along `ℰ`. -/
theorem fekete_exists_forall_abs_sub_le {S : Set ℕ} {h : ℕ → ℝ} {M B : ℝ}
    (hS : Fekete.AddClosed S) (hsuper : Fekete.SuperadditiveOn h S)
    (hub : ∀ s ∈ S, h s ≤ M * s + B) {s₁ : ℕ} (hs₁ : s₁ ∈ S) (hs₁0 : s₁ ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s ∈ S, N ≤ s → |h s - Fekete.feketeLim h S * (s : ℝ)| ≤ ε * s := by
  exact Fekete.exists_forall_abs_sub_le hS hsuper hub hs₁ hs₁0 hε

/-- **E-II-M3** (II.M3, Kingman's theorem on a principal block). Let `t ↦ M(t)` map an interval
of reals to matrices `M(t) ≥ 0` on a finite nonempty set `V`, and `C ⊆ V`. Suppose that
`ρ(M(t)|_C) > 0` at every `t` of the interval, and that every entry of the block is log-convex:
`M(θt + (1 − θ)t′)_{ij} ≤ M(t)_{ij}^θ M(t′)_{ij}^{1−θ}` for `t, t′` in the interval, `θ ∈ (0, 1)`
and `i, j ∈ C`. Then `t ↦ ln ρ(M(t)|_C)` is convex on the interval.

Reading: the interval is a convex set `s ⊆ ℝ` (the convex subsets of `ℝ` are its intervals); `M` is
`F : ℝ → Matrix V V ℝ`, nonnegative at every point of `s`; `C` is `D : Finset V`; `ρ(M(t)|_C)` is
`Matrix.componentRadius (F t) D`, the spectral radius of the block of `F t` on `D` padded with
zeros (the padding adds only the eigenvalue `0`); the log-convexity is asked at weights `a, b > 0`
with `a + b = 1` (`θ = a`); `Real.rpow` is the power; `ln` is `Real.log`. -/
theorem convexOn_log_componentRadius {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {F : ℝ → Matrix V V ℝ} {D : Finset V} {s : Set ℝ} (hs : Convex ℝ s)
    (hF : ∀ x ∈ s, ∀ i j, 0 ≤ F x i j)
    (hmix : ∀ x ∈ s, ∀ y ∈ s, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      ∀ i ∈ D, ∀ j ∈ D, F (a * x + b * y) i j ≤ F x i j ^ a * F y i j ^ b)
    (hpos : ∀ x ∈ s, 0 < Matrix.componentRadius (F x) D) :
    ConvexOn ℝ s (fun x => Real.log (Matrix.componentRadius (F x) D)) := by
  exact Matrix.convexOn_log_componentRadius hs hF hmix hpos

/-- **E-II-M4(a)** (II.M4(a), Gibbs' inequality with counts). A term `0 · ln 0` reads `0`. Let `P`
be a strictly positive probability vector on a finite set and `N_i ≥ 0` counts on it with total
`|N| := Σ_i N_i > 0`. Then `Σ_i N_i (ln(N_i/|N|) − ln P_i) ≥ 0`, with equality only if
`P_i = N_i/|N|` at every `i`.

Reading: the finite set is a `Fintype ι`; `P` is `q`, the counts are `N : ι → ℝ`; `ln` is
`Real.log`, whose value `log 0 = 0` makes a term with `N_i = 0` read `0`; "equality only if" is
carried as "the sum `≤ 0` implies `q i = N i / Σ_j N j` at every `i`", which with the first
conjunct is the equality case. -/
theorem sum_mul_log_div_sum_sub_nonneg_and_eq {ι : Type*} [Fintype ι] {q N : ι → ℝ}
    (hq : ∀ i, 0 < q i) (hqs : ∑ i, q i = 1) (hN : ∀ i, 0 ≤ N i) (hS : 0 < ∑ j, N j) :
    0 ≤ ∑ i, N i * (Real.log (N i / ∑ j, N j) - Real.log (q i)) ∧
      (∑ i, N i * (Real.log (N i / ∑ j, N j) - Real.log (q i)) ≤ 0 →
        ∀ i, q i = N i / ∑ j, N j) := by
  exact Real.sum_mul_log_div_sum_sub_nonneg_and_eq hq hqs hN hS

/-- **E-II-M4(b)** (II.M4(b), Gibbs' inequality on a countable set). A term `0 · ln 0` reads `0`.
Let `P > 0` and `P′ ≥ 0` be probability vectors on a countable set, with `Σ_i P′_i ln P_i`
convergent. Then `Σ_i −P′_i ln P′_i` converges and `Σ_i −P′_i ln P′_i ≤ −Σ_i P′_i ln P_i`, with
equality iff `P′ = P`.

Reading: `P` is `p`, `P′` is `q`, families of reals on `ι`; "probability vector" is
`HasSum · 1` with the sign condition; "convergent" is `Summable` (unconditional, which for these
real families is absolute convergence); `−x ln x` is `Real.negMulLog x`, `0` at `x = 0`.

Widened: the index type `ι` is any type, not only a countable one. -/
theorem gibbs_comparison {ι : Type*} {q p : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq : HasSum q 1)
    (hp0 : ∀ i, 0 < p i) (hp : HasSum p 1)
    (hqp : Summable fun i => q i * Real.log (p i)) :
    Summable (fun i => Real.negMulLog (q i)) ∧
      ∑' i, Real.negMulLog (q i) ≤ -∑' i, q i * Real.log (p i) ∧
      (∑' i, Real.negMulLog (q i) = -∑' i, q i * Real.log (p i) ↔ ∀ i, q i = p i) := by
  exact InformationTheory.gibbs_comparison hq0 hq hp0 hp hqp

/-- **E-II-M4(c), the bound** (II.M4(c), Gibbs' inequality against positive masses). A term
`0 · ln 0` reads `0`. Let `P′ ≥ 0` be a probability vector on a finite set and `w_i > 0` numbers
on it. Then `Σ_i −P′_i ln P′_i + Σ_i P′_i ln w_i ≤ ln Σ_i w_i`.

Reading: the finite set is a `Fintype ι`; `P′` is `q` (`hq0`, total `hq1`) and `w` is `b`
(`hb`); `−x ln x` is `Real.negMulLog x`, `0` at `x = 0`; `ln` is `Real.log`. -/
theorem sum_negMulLog_add_le_log_sum {ι : Type*} [Fintype ι] (q b : ι → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (hb : ∀ i, 0 < b i) :
    ∑ i, Real.negMulLog (q i) + ∑ i, q i * Real.log (b i) ≤ Real.log (∑ i, b i) := by
  exact Real.sum_negMulLog_add_le_log_sum q b hq0 hq1 hb

/-- **E-II-M4(c), the equality case** (II.M4(c), Gibbs' inequality against positive masses). A
term `0 · ln 0` reads `0`. Let `P′ ≥ 0` be a probability vector on a finite set and `w_i > 0`
numbers on it. Then `Σ_i −P′_i ln P′_i + Σ_i P′_i ln w_i = ln Σ_i w_i` iff
`P′_i = w_i / Σ_j w_j` at every `i`.

Reading: as in `sum_negMulLog_add_le_log_sum`. -/
theorem sum_negMulLog_add_eq_log_sum_iff {ι : Type*} [Fintype ι] (q b : ι → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (hb : ∀ i, 0 < b i) :
    ∑ i, Real.negMulLog (q i) + ∑ i, q i * Real.log (b i) = Real.log (∑ i, b i)
      ↔ ∀ i, q i = b i / ∑ j, b j := by
  exact Real.sum_negMulLog_add_eq_log_sum_iff q b hq0 hq1 hb

/-- **E-II-M5** (II.M5, completely additive functions with vanishing differences). Let `f` on the
positive integers satisfy `f(nn′) = f(n) + f(n′)` for all positive `n, n′`, and
`f(n + 1) − f(n) → 0`. Then `f` is a real multiple of `ln`.

Reading: `f : ℕ → ℝ`, read only at positive integers by the hypotheses (`hmul` at positive
arguments; the differences tend to `0` along `n → ∞`, which does not depend on the value at
`0`) and by the conclusion (`f n = c ln n` at every `n > 0`). -/
theorem exists_eq_mul_log_of_mul_add_of_tendsto_sub {f : ℕ → ℝ}
    (hmul : ∀ m n, 0 < m → 0 < n → f (m * n) = f m + f n)
    (hlim : Tendsto (fun n : ℕ => f (n + 1) - f n) atTop (𝓝 0)) :
    ∃ c : ℝ, ∀ n, 0 < n → f n = c * Real.log n := by
  exact ErdosAdditive.exists_eq_mul_log_of_mul_add_of_tendsto_sub hmul hlim

/-- **E-II-M6** (II.M6, McDiarmid's inequality). Let `μ_1, …, μ_n` be probability laws on
measurable spaces, `μ` their product, `f` real and measurable on the product, and
`a_1, …, a_n ≥ 0` with `Σ_i a_i² > 0` and `|f(x) − f(x′)| ≤ a_i` whenever the points `x`, `x′`
of the product differ only in the `i`-th coordinate. For every `t ≥ 0`,
`μ{|f − ∫ f dμ| ≥ t} ≤ 2 exp(−2t²/Σ_i a_i²)`.

Reading: the coordinates are indexed by `Fin n`, the spaces are `α i`, the laws `μ i`, the product
law is `Measure.pi μ`; `a_i` is `c i`; "differ only in the `i`-th coordinate" is the pair
`ω`, `Function.update ω i s`; the bound is read in `[0, ∞]` through `ENNReal.ofReal`.

Widened: neither `a_i ≥ 0` nor `Σ_i a_i² > 0` is asked; at `Σ_i a_i² = 0` the
exponent reads `0` (Lean's `x / 0 = 0`) and the bound `2` holds trivially. -/
theorem measure_abs_sub_integral_ge_le_of_boundedDifferences {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hfm : Measurable f) {c : Fin n → ℝ}
    (hbd : ∀ (ω : ∀ i, α i) (i : Fin n) (s : α i), |f ω - f (Function.update ω i s)| ≤ c i)
    {t : ℝ} (ht : 0 ≤ t) :
    Measure.pi μ {ω | t ≤ |f ω - ∫ x, f x ∂(Measure.pi μ)|}
      ≤ ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2)) := by
  exact ProbabilityTheory.measure_abs_sub_integral_ge_le_of_boundedDifferences μ hfm hbd ht

/-- **E-II-M7** (II.M7, Karlin's law for the number of distinct values). Let `P` be a law on a
countable set, `ν(x)` the number of its points of mass at least `1/x` for `x > 0`, and let `ν` be
regularly varying of index `β ∈ (0, 1)`: `ν(yx)/ν(x) → y^β` as `x → ∞`, for every `y > 0`. Let
`U(N)` be the number of distinct values among the first `N` of a sequence of independent draws
from `P`. Almost surely `U(N)/ν(N) → Γ(1 − β)`, `Γ` Euler's Gamma function.

Reading: the countable set is `T` with measurable points; `P` is a probability measure on it;
`β` is `γ`; `ν` is `ProbabilityTheory.Occupancy.nuR (atomMass P)`, the number of points `τ` with
`P{τ} ≥ 1/x` at `x > 0` (finite: at most `x` such points), set to `0` at `x ≤ 0`, where
neither the regular variation (a limit as `x → ∞`) nor the limit in `N` reads it; regular
variation is `RegularVariation.RegularlyVarying` with the real power `y ^ γ`; the sequence of
independent draws is a point `ω` of `ℕ → T` under `Measure.infinitePi fun _ => P`, and `U(N)` is
`ProbabilityTheory.Occupancy.distinctCountUpto N ω`; `Γ` is `Real.Gamma`. -/
theorem ae_tendsto_distinctCountUpto_div_nuR {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (P : Measure T) [IsProbabilityMeasure P]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hRV : RegularVariation.RegularlyVarying
      (ProbabilityTheory.Occupancy.nuR (ProbabilityTheory.Occupancy.atomMass P)) γ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun N : ℕ => ProbabilityTheory.Occupancy.distinctCountUpto N ω /
        ProbabilityTheory.Occupancy.nuR (ProbabilityTheory.Occupancy.atomMass P) (N : ℝ))
        atTop (𝓝 (Real.Gamma (1 - γ))) := by
  exact ProbabilityTheory.Occupancy.ae_tendsto_distinctCountUpto_div_nuR P hγ0 hγ1 hRV

/-- **E-II-M8** (II.M8, the spectral radius rises strictly with an entry of an irreducible matrix).
Let `M` be irreducible and `M′` a matrix with `M ≤ M′` entrywise and `M_{ij} < M′_{ij}` at some
`i, j`. Then `ρ(M) < ρ(M′)`.

Reading: `M` is `A` and `M′` is `B`, real matrices on a finite index type `n`; "irreducible" is
`Matrix.IsIrreducible A`: `A ≥ 0` and every ordered pair of indices, `i = j` included, joined by a
path of positive length along positive entries; `M ≤ M′` entrywise is `hAB` and the strict entry is
`(i₀, j₀)`; the spectral radius `ρ(·)` of a real matrix read as a complex matrix is
`spectralRadius ℂ (A.map Complex.ofReal)` in `[0, ∞]`. Nothing further is asked of `B`; the index
type carries no `Nonempty`, the strict entry making it nonempty. -/
theorem spectralRadius_lt_of_entrywise_lt {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hirr : Matrix.IsIrreducible A) (hAB : ∀ i j, A i j ≤ B i j)
    {i₀ j₀ : n} (hstrict : A i₀ j₀ < B i₀ j₀) :
    spectralRadius ℂ (A.map Complex.ofReal) < spectralRadius ℂ (B.map Complex.ofReal) := by
  exact Matrix.spectralRadius_lt_of_entrywise_lt hirr hAB hstrict

/-- **E-II-M9(a)** (II.M9(a), Chebyshev's inequality and the first Borel–Cantelli lemma at a
fraction of the mean). Let `Y₀, Y₁, …` be square-integrable real random variables on one
probability space with `Var Y_k ≤ 𝔼 Y_k` and `𝔼 Y_k > 0` for every `k`, and let `ε > 0` with
`Σ_k 1/(ε² 𝔼 Y_k)` finite. Then almost surely `|Y_k − 𝔼 Y_k| < ε 𝔼 Y_k` for all large `k`.

Reading: the probability space is `Ω` with the probability measure `Q`; `Y : ℕ → Ω → ℝ`;
"square-integrable" is `MemLp (Y k) 2 Q`; `Var Y_k` is `ProbabilityTheory.variance (Y k) Q` and
`𝔼 Y_k` is the Bochner integral `∫ x, Y k x ∂Q` (for a square-integrable `Y_k` the integral exists
and is the mean); "`Σ_k 1/(ε² 𝔼 Y_k)` finite" is the sum in `[0, ∞]`,
`∑' k, ENNReal.ofReal (1 / (ε ^ 2 * 𝔼 Y_k))`, being `≠ ⊤`, which for these nonnegative terms is
the convergence of the series; "almost surely, for all large `k`" is `∀ᵐ ω ∂Q, ∀ᶠ k in atTop`. -/
theorem ae_eventually_abs_sub_lt {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {Y : ℕ → Ω → ℝ} (hmem : ∀ k, MemLp (Y k) 2 Q)
    (hvar : ∀ k, ProbabilityTheory.variance (Y k) Q ≤ ∫ x, Y k x ∂Q)
    (hpos : ∀ k, 0 < ∫ x, Y k x ∂Q) {ε : ℝ} (hε : 0 < ε)
    (hsum : ∑' k, ENNReal.ofReal (1 / (ε ^ 2 * ∫ x, Y k x ∂Q)) ≠ ⊤) :
    ∀ᵐ ω ∂Q, ∀ᶠ k in atTop, |Y k ω - ∫ x, Y k x ∂Q| < ε * ∫ x, Y k x ∂Q := by
  exact ProbabilityTheory.Occupancy.ae_eventually_abs_sub_lt hmem hvar hpos hε hsum

/-- **E-II-M9(b)** (II.M9(b), above half the mean). Let `Y₀, Y₁, …` be square-integrable real
random variables on one probability space with `Var Y_k ≤ 𝔼 Y_k` and `𝔼 Y_k > 0` for every `k`,
and `Σ_k 4/𝔼 Y_k` finite. Then almost surely `Y_k > ½ 𝔼 Y_k` for all large `k`.

Reading: as (a), with the probability measure `P`; "`Σ_k 4/𝔼 Y_k` finite" is
`∑' k, ENNReal.ofReal (4 / ∫ ω, Y k ω ∂P) ≠ ⊤`, the sum in `[0, ∞]` of nonnegative terms; the
conclusion is `∀ᵐ ω ∂P, ∀ᶠ k in atTop, (∫ ω, Y k ω ∂P) / 2 < Y k ω`. -/
theorem ae_eventually_half_integral_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hmem : ∀ k, MemLp (Y k) 2 P)
    (hvar : ∀ k, ProbabilityTheory.variance (Y k) P ≤ ∫ ω, Y k ω ∂P)
    (hpos : ∀ k, 0 < ∫ ω, Y k ω ∂P)
    (hsum : ∑' k, ENNReal.ofReal (4 / ∫ ω, Y k ω ∂P) ≠ ⊤) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, (∫ ω, Y k ω ∂P) / 2 < Y k ω := by
  exact ProbabilityTheory.Occupancy.ae_eventually_half_integral_lt hmem hvar hpos hsum

/-- **E-II-M100(a)** (II.M100(a), a law on `ℕ` from its generating function at one: the mass).
Let `t_n` be real numbers with `Σ_n t_n` absolutely convergent, `a > 0`, and suppose that
`(1 − Σ_n t_n s^n)/(1 − s)^a` converges to a real number as `s ↑ 1`. Then `Σ_n t_n = 1`.

Reading: `t : ℕ → ℝ` with `hts : Summable t`, and `s ↑ 1` is `𝓝[<] 1`. -/
theorem tsum_eq_one_of_tendsto_one_sub_div_rpow {t : ℕ → ℝ} (hts : Summable t) {a c : ℝ}
    (ha : 0 < a)
    (h : Tendsto (fun s : ℝ => (1 - ∑' n, t n * s ^ n) / (1 - s) ^ a) (𝓝[<] 1) (𝓝 c)) :
    ∑' n, t n = 1 := by
  exact Tauberian.tsum_eq_one_of_tendsto_one_sub_div_rpow hts ha h

/-- **E-II-M100(b)** (II.M100(b), a law on `ℕ` from its generating function at one: the tail).
Let `t_n ≥ 0` be summable, `0 < a < 1`, and `(1 − Σ_n t_n s^n)/(1 − s)^a → c` as `s ↑ 1`. Then
`n^a · Σ_{k > n} t_k → c/Γ(1 − a)`.

Reading: as in (a); the tail `Σ_{k > n} t_k` is `∑' k, t (k + (n + 1))`, and `Γ` is `Real.Gamma`. -/
theorem tendsto_rpow_mul_tsum_tail {t : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n) (hts : Summable t) {a c : ℝ}
    (ha : 0 < a) (ha1 : a < 1)
    (h : Tendsto (fun s : ℝ => (1 - ∑' n, t n * s ^ n) / (1 - s) ^ a) (𝓝[<] 1) (𝓝 c)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ a * ∑' k, t (k + (n + 1))) atTop
      (𝓝 (c / Real.Gamma (1 - a))) := by
  exact Tauberian.tendsto_rpow_mul_tsum_tail ht hts ha ha1 h

/-- **E-II-M101(a)** (II.M101(a), the largest of `N` independent values at an exponential rate).
Let `f` be a function with values in `ℕ` on a probability space whose every set is measurable, and
`r > 0`. Suppose that for every `ε > 0` some `t > 0` with `t(1/r + ε) > 1` has `𝔼 e^{tf} < ∞`; and
that on a set `A ⊆ ℕ` of bounded gaps, for every `δ > 0`, `P(f = n) ≥ e^{−(r+δ)n}` at all large
`n ∈ A`. Then almost surely the largest of the first `N` values of `f` along independent draws,
divided by `ln N`, tends to `1/r`.

Reading: the space is `T` with `DiscreteMeasurableSpace T`; the moment is a lower integral in
`[0, ∞]`; "bounded gaps" is `hA`, a `K` such that every `n` has an element of `A` in `[n, n + K]`;
the draws are a point `ω` of the infinite product, and the largest of the first `N` values is
`prefixMax (fun i => f (ω i)) N`. -/
theorem ae_tendsto_prefixMax_div_log {T : Type*} [MeasurableSpace T] [DiscreteMeasurableSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ] (f : T → ℕ) {r : ℝ} (hr : 0 < r)
    (hup : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ 1 < t * (1 / r + ε) ∧
      ∫⁻ τ, ENNReal.ofReal (Real.exp (t * f τ)) ∂μ ≠ ⊤)
    {A : Set ℕ} (hA : ∃ K : ℕ, ∀ n : ℕ, ∃ m ∈ A, n ≤ m ∧ m ≤ n + K)
    (hfl : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal A,
      Real.exp (-((r + δ) * n)) ≤ μ.real {τ | f τ = n}) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => μ),
      Tendsto (fun N : ℕ => (prefixMax (fun i => f (ω i)) N : ℝ) / Real.log N) atTop
        (𝓝 (1 / r)) := by
  exact ProbabilityTheory.ae_tendsto_prefixMax_div_log μ f hr hup hA hfl

/-- **E-II-M101(b)** (II.M101(b), every exponential moment finite). Let `f` be as in (a) with
`𝔼 e^{tf} < ∞` for every real `t`. Then almost surely the largest of the first `N` values, divided
by `ln N`, tends to `0`.

Reading: as in (a). -/
theorem ae_tendsto_prefixMax_div_log_zero {T : Type*} [MeasurableSpace T]
    [DiscreteMeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ] (f : T → ℕ)
    (hall : ∀ t : ℝ, ∫⁻ τ, ENNReal.ofReal (Real.exp (t * f τ)) ∂μ ≠ ⊤) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => μ),
      Tendsto (fun N : ℕ => (prefixMax (fun i => f (ω i)) N : ℝ) / Real.log N) atTop
        (𝓝 0) := by
  exact ProbabilityTheory.ae_tendsto_prefixMax_div_log_zero μ f hall

/-- **E-II-M101(c)** (II.M101(c), a tail `c n^{−a}`: the distribution function). Let `f` be as in
(a), `a > 0`, and `n^a · P(f > n) → c`. For every `x > 0` the probability that the largest of `N`
independent values of `f` is at most `x N^{1/a}` tends to `exp(−c x^{−a})`.

Reading: the `N` draws are a point of the `N`-fold product, and the largest value is
`sampleMax f N ω`, which is `0` at `N = 0`. The limit `c` may be `0`. -/
theorem tendsto_measureReal_sampleMax_le {T : Type*} [MeasurableSpace T]
    [DiscreteMeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ] (f : T → ℕ) {a c : ℝ}
    (ha : 0 < a) (hc : Tendsto (fun n : ℕ => (n : ℝ) ^ a * μ.real {t | n < f t}) atTop (𝓝 c))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ => (Measure.pi fun _ : Fin N => μ).real
      {ω | (sampleMax f N ω : ℝ) ≤ x * (N : ℝ) ^ (1 / a)}) atTop
      (𝓝 (Real.exp (-(c * x ^ (-a))))) := by
  exact ProbabilityTheory.tendsto_measureReal_sampleMax_le μ f ha hc hx

/-- **E-II-M101(d)** (II.M101(d), a tail `c n^{−a}`: the Fréchet limit). Under the hypotheses of
(c) with `c > 0`, the largest of `N` independent values, divided by `N^{1/a}`, converges in law to
the Fréchet law of shape `a` with constant `c`; the distribution function of that law is
`exp(−c x^{−a})` for `x > 0` and `0` for `x ≤ 0`, and at `x > 0` it is `exp(−(x/σ)^{−a})` with the
scale `σ = c^{1/a}`.

Reading: as in (c); the Fréchet law is `frechetMeasure a c`, the law of `(c/E)^{1/a}` for `E`
exponential of rate one; convergence in law is the convergence of the distribution functions at
every real `x`. The three claims are the three conjuncts. -/
theorem tendsto_cdf_sampleMax_frechetMeasure {T : Type*} [MeasurableSpace T]
    [DiscreteMeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ] (f : T → ℕ) {a c : ℝ}
    (ha : 0 < a) (hc0 : 0 < c)
    (hc : Tendsto (fun n : ℕ => (n : ℝ) ^ a * μ.real {t | n < f t}) atTop (𝓝 c)) :
    (∀ x : ℝ, Tendsto (fun N : ℕ => cdf ((Measure.pi fun _ : Fin N => μ).map
      fun ω => (sampleMax f N ω : ℝ) / (N : ℝ) ^ (1 / a)) x) atTop
      (𝓝 (cdf (frechetMeasure a c) x))) ∧
    (∀ x : ℝ, cdf (frechetMeasure a c) x
      = if 0 < x then Real.exp (-(c * x ^ (-a))) else 0) ∧
    ∀ x : ℝ, 0 < x → cdf (frechetMeasure a c) x
      = Real.exp (-((x / c ^ (1 / a)) ^ (-a))) := by
  exact ⟨ProbabilityTheory.tendsto_cdf_sampleMax μ f ha hc0 hc, cdf_frechetMeasure ha hc0,
    fun _ hx => cdf_frechetMeasure_eq_scale ha hc0 hx⟩

/-- **E-II-M101(e)** (II.M101(e), a tail `c n^{−a}`: below the order). Under the hypotheses of (c)
with `c > 0`, if `y_N/N^{1/a} → 0`, then the probability that the largest of `N` independent values
is at most `y_N` tends to `0`.

Reading: as in (c). -/
theorem tendsto_measureReal_sampleMax_le_zero {T : Type*} [MeasurableSpace T]
    [DiscreteMeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ] (f : T → ℕ) {a c : ℝ}
    (ha : 0 < a) (hc0 : 0 < c)
    (hc : Tendsto (fun n : ℕ => (n : ℝ) ^ a * μ.real {t | n < f t}) atTop (𝓝 c)) {y : ℕ → ℝ}
    (hy : Tendsto (fun N : ℕ => y N / (N : ℝ) ^ (1 / a)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (Measure.pi fun _ : Fin N => μ).real
      {ω | (sampleMax f N ω : ℝ) ≤ y N}) atTop (𝓝 0) := by
  exact ProbabilityTheory.tendsto_measureReal_sampleMax_le_zero μ f ha hc0 hc hy

/-- **E-II-M120** (II.M120, the derivative of the Perron root along a curve of irreducible
matrices). Let `M(x)` be real matrices on a finite nonempty index set, irreducible for every `x`
near `β`, whose entries have derivatives `D_{ij}` at `β`. Let `u > 0` and `v > 0` satisfy `uᵀM(β) =
ρ(M(β)) uᵀ`, `M(β)v = ρ(M(β)) v` and `Σ_i u_i v_i = 1`. Then `x ↦ ρ(M(x))` has the derivative `uᵀDv
= Σ_{ij} u_i D_{ij} v_j` at `β`.

Reading: "near `β`" is `∀ᶠ x in 𝓝 β`; `ρ` is `Matrix.realRadius`, the spectral radius of the matrix
read as a complex matrix, as a real number; "irreducible" is `Matrix.IsIrreducible`: `M ≥ 0` and
every ordered pair of indices, `i = j` included, joined by a path of positive length along positive
entries. -/
theorem hasDerivAt_realRadius {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {M : ℝ → Matrix V V ℝ} {D : Matrix V V ℝ} {β : ℝ}
    (hirr : ∀ᶠ x in 𝓝 β, (M x).IsIrreducible)
    (hM : ∀ i j, HasDerivAt (fun x => M x i j) (D i j) β)
    {u v : V → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hul : Matrix.vecMul u (M β) = (M β).realRadius • u)
    (hvr : Matrix.mulVec (M β) v = (M β).realRadius • v) (huv : ∑ i, u i * v i = 1) :
    HasDerivAt (fun x => (M x).realRadius) (dotProduct u (Matrix.mulVec D v)) β := by
  exact Matrix.hasDerivAt_realRadius hirr hM hu hv hul hvr huv

open ProbabilityTheory.Occupancy in
/-- **E-II-M160(a)** (II.M160(a), the mean number of distinct values against a threshold on the
probabilities). Let `P` be a probability law on a countable set whose points are measurable, and let
`U(N)` be the number of distinct values among `N` independent draws from `P`. For every `M > 0`,
`𝔼 U(N) ≤ M + N · P{τ : P{τ} ≤ 1/M}`; and for every `s ≥ 0`,
`N (1 − N s) · P{τ : P{τ} ≤ s} ≤ 𝔼 U(N)`.

Reading: `U(N)` is `distinctCount ω` at a point `ω` of the `N`-fold product, and the probability of
one value is `atomMass P τ`. -/
theorem integral_distinctCount_between_threshold {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (P : Measure T) [IsProbabilityMeasure P] (N : ℕ) :
    (∀ M : ℝ, 0 < M → ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)
      ≤ M + N * P.real {τ | atomMass P τ ≤ 1 / M}) ∧
    ∀ s : ℝ, 0 ≤ s → N * (1 - N * s) * P.real {τ | atomMass P τ ≤ s}
      ≤ ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P) := by
  exact ⟨fun _ hM => integral_distinctCount_le_add_mul_measureReal P N hM,
    fun _ hs => mul_measureReal_le_integral_distinctCount P N hs⟩

open ProbabilityTheory.Occupancy in
/-- **E-II-M160(b)** (II.M160(b), a power tail of the size: the upper bound). Let `P` be as in (a),
`f` a function with values in `ℕ`, and `n^a · P(f > n) → c` for real `a`, `c`. Let `0 < q < 1`, and
let every value `τ` of positive probability have `P{τ} ≥ q^{f(τ)}`. Then for every
`b > c (−ln q)^a`, from some `N` on `𝔼 U(N) ≤ b N / (ln N)^a`; and almost surely, from some `N` on,
the number of distinct values among the first `N` of a sequence of independent draws is at most
`b N / (ln N)^a`.

Reading: as in (a); the sequence of draws is a point `ω` of the infinite product, and the number of
distinct values among its first `N` entries is `distinctCountUpto N ω`. The signs of `a` and `c` are
not asked. -/
theorem eventually_distinctCount_le_of_tail {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (P : Measure T) [IsProbabilityMeasure P]
    {f : T → ℕ} {a c : ℝ}
    (ht : Tendsto (fun n : ℕ => (n : ℝ) ^ a * P.real {τ | n < f τ}) atTop (𝓝 c)) {q : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hlo : ∀ τ, atomMass P τ ≠ 0 → q ^ f τ ≤ atomMass P τ) {b : ℝ}
    (hb : c * (-Real.log q) ^ a < b) :
    (∀ᶠ N : ℕ in atTop, ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)
      ≤ b * (N / Real.log N ^ a)) ∧
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ᶠ N : ℕ in atTop,
      distinctCountUpto N ω ≤ b * (N / Real.log N ^ a) := by
  exact ProbabilityTheory.Occupancy.eventually_distinctCount_le_of_tail ht hq hq1 hlo hb

open ProbabilityTheory.Occupancy in
/-- **E-II-M160(c)** (II.M160(c), a power tail of the size: the lower bound). Let `P`, `f`, `a`, `c`
be as in (b). Let `B > 0`, `0 < η < 1`, and let every value `τ` have `P{τ} ≤ B η^{f(τ)}`. Then for
every `b < c (−ln η)^a`, from some `N` on `b N / (ln N)^a ≤ 𝔼 U(N)`; and almost surely, from some
`N` on, the number of distinct values among the first `N` draws is at least `b N / (ln N)^a`.

Reading: as in (b). -/
theorem eventually_le_distinctCount_of_tail {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (P : Measure T) [IsProbabilityMeasure P]
    {f : T → ℕ} {a c : ℝ}
    (ht : Tendsto (fun n : ℕ => (n : ℝ) ^ a * P.real {τ | n < f τ}) atTop (𝓝 c)) {B η : ℝ}
    (hB : 0 < B) (hη : 0 < η) (hη1 : η < 1) (hup : ∀ τ, atomMass P τ ≤ B * η ^ f τ) {b : ℝ}
    (hb : b < c * (-Real.log η) ^ a) :
    (∀ᶠ N : ℕ in atTop, b * (N / Real.log N ^ a)
      ≤ ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)) ∧
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ᶠ N : ℕ in atTop,
      b * (N / Real.log N ^ a) ≤ distinctCountUpto N ω := by
  exact ProbabilityTheory.Occupancy.eventually_le_distinctCount_of_tail ht hB hη hη1 hup hb

open ProbabilityTheory.Occupancy in
/-- **E-II-M160(d)** (II.M160(d), a power tail of the size: the limit at one rate). Let `P`, `f`,
`a`, `c` be as in (b). Let `0 < q < 1`, and let every value `τ` of positive probability have
`P{τ} = q^{f(τ)}`. Then the number of distinct values among `N` draws, times `(ln N)^a / N`, tends
to `c (−ln q)^a`: in mean, and almost surely.

Reading: as in (b). -/
theorem tendsto_distinctCount_mul_of_tail {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (P : Measure T) [IsProbabilityMeasure P]
    {f : T → ℕ} {a c : ℝ}
    (ht : Tendsto (fun n : ℕ => (n : ℝ) ^ a * P.real {τ | n < f τ}) atTop (𝓝 c)) {q : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (heq : ∀ τ, atomMass P τ ≠ 0 → atomMass P τ = q ^ f τ) :
    Tendsto (fun N : ℕ => (∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P))
      * (Real.log N ^ a / N)) atTop (𝓝 (c * (-Real.log q) ^ a)) ∧
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun N : ℕ => distinctCountUpto N ω * (Real.log N ^ a / N)) atTop
        (𝓝 (c * (-Real.log q) ^ a)) := by
  exact ProbabilityTheory.Occupancy.tendsto_distinctCount_mul_of_tail ht hq hq1 heq

open ProbabilityTheory.Occupancy in
/-- **E-II-M160(e)** (II.M160(e), few values to an image). Let `P` be as in (a), and let `φ` be a
map under which at most `K` values of positive probability share an image. Then the mean number of
distinct values among `N` draws is at most `K` times the mean number of their distinct images, at
every `N`; and almost surely, at every `N`, the number of distinct values among the first `N` draws
is at most `K` times the number of their distinct images.

Reading: as in (b); the images of the draws are `φ ∘ ω`, and "at most `K` values of positive
probability share an image" is `BoundedFibers φ P K`. The set of images carries no structure. -/
theorem distinctCount_le_mul_distinctCount_comp {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (P : Measure T) [IsProbabilityMeasure P]
    {Y : Type*} {φ : T → Y} {K : ℕ} (hK : BoundedFibers φ P K) :
    (∀ N : ℕ, ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)
      ≤ K * ∫ ω, ((distinctCount (φ ∘ ω) : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)) ∧
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ N : ℕ,
      distinctCountUpto N ω ≤ K * distinctCountUpto N (φ ∘ ω) := by
  exact hK.distinctCount_le_mul_distinctCount_comp

open ProbabilityTheory.Occupancy in
/-- **E-II-M160(f)** (II.M160(f), few images at a bounded size). Let `P`, `f`, `c` be as in (b) with
`0 < a < 1`, and let `φ` be a map that gives the values with `f ≤ M` at most `D (M + 1)` images, for
every `M`. Then there is `C > 0` such that from some `N` on the mean number of distinct images of
`N` draws is at most `C N^{1/(1+a)}`; and almost surely, from some `N` on, the number of distinct
images of the first `N` draws is at most `C N^{1/(1+a)}`.

Reading: as in (e); the number of images is an extended natural number, and `D` a natural
number. -/
theorem exists_distinctCount_comp_le_rpow {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (P : Measure T) [IsProbabilityMeasure P]
    {f : T → ℕ} {a c : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (ht : Tendsto (fun n : ℕ => (n : ℝ) ^ a * P.real {τ | n < f τ}) atTop (𝓝 c)) {Y : Type*}
    (φ : T → Y) {D : ℕ} (hD : ∀ M : ℕ, (φ '' {τ | f τ ≤ M}).encard ≤ D * (M + 1)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ᶠ N : ℕ in atTop, ∫ ω, ((distinctCount (φ ∘ ω) : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)
        ≤ C * (N : ℝ) ^ (1 / (1 + a))) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ᶠ N : ℕ in atTop,
        distinctCountUpto N (φ ∘ ω) ≤ C * (N : ℝ) ^ (1 / (1 + a)) := by
  exact eventually_distinctCount_comp_le_rpow ha ha1 ht φ hD

open ProbabilityTheory.Occupancy in
/-- **E-II-M160(g)** (II.M160(g), images of small probability). Let `P`, `f`, `a`, `c` be as in (f)
with `c > 0`, and let `φ` be a map such that, for one real `C` and every value `τ`, the probability
of the values with the image of `τ` is at most `C / f(τ)^{1+a}`. Then there is `b > 0` such that
from some `N` on the mean number of distinct images of `N` draws is at least `b N^{1/(1+a)}`; and
almost surely, from some `N` on, the number of distinct images of the first `N` draws is at least `b
N^{1/(1+a)}`.

Reading: as in (e); the bound on the probability is written as a bound on its product with
`f(τ)^{1+a}`, which says nothing where `f(τ) = 0`. -/
theorem exists_rpow_le_distinctCount_comp {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (P : Measure T) [IsProbabilityMeasure P]
    {f : T → ℕ} {a c C : ℝ} (ha : 0 < a) (ha1 : a < 1) (hc : 0 < c)
    (ht : Tendsto (fun n : ℕ => (n : ℝ) ^ a * P.real {τ | n < f τ}) atTop (𝓝 c)) {Y : Type*}
    (φ : T → Y) (hφ : ∀ τ, P.real (φ ⁻¹' {φ τ}) * (f τ : ℝ) ^ (1 + a) ≤ C) :
    ∃ b : ℝ, 0 < b ∧
      (∀ᶠ N : ℕ in atTop, b * (N : ℝ) ^ (1 / (1 + a))
        ≤ ∫ ω, ((distinctCount (φ ∘ ω) : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ᶠ N : ℕ in atTop,
        b * (N : ℝ) ^ (1 / (1 + a)) ≤ distinctCountUpto N (φ ∘ ω) := by
  exact eventually_rpow_le_distinctCount_comp ha ha1 hc ht φ hφ

/-! ### II.M161 — the occupancy theorem at a slowly varying mass of the rare values -/

open ProbabilityTheory.Occupancy in
/-- **E-II-M161** (II.M161, the occupancy theorem at a slowly varying mass). Let `P` be a law on a
countable set and `ℓ(x)` the probability of the values of probability at most `1/x`. If `ℓ` is
slowly varying, `ℓ(y x)/ℓ(x) → 1` as `x → ∞` for every `y > 0`, then for independent draws from `P`
the number of distinct values among the first `N`, over `N ℓ(N)`, tends to one, in mean and almost
surely; and the probability that the draw after the first `N` shows a value not seen before, over
`ℓ(N)`, tends to one.

Reading: `ℓ` is `rareMass P`, and slow variation is regular variation of index zero. -/
theorem tendsto_distinctCount_and_newValueProb_div_rareMass {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T]
    [Countable T] {P : Measure T} [IsProbabilityMeasure P]
    (hRV : RegularVariation.RegularlyVarying (rareMass P) 0) :
    Tendsto (fun N : ℕ => (∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)) /
      (N * rareMass P N)) atTop (𝓝 1) ∧
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun N : ℕ => distinctCountUpto N ω / (N * rareMass P N)) atTop (𝓝 1)) ∧
    Tendsto (fun N : ℕ => newValueProb P N / rareMass P N) atTop (𝓝 1) := by
  exact ⟨tendsto_integral_distinctCount_div_rareMass hRV,
    ae_tendsto_distinctCountUpto_div_rareMass hRV, tendsto_newValueProb_div_rareMass hRV⟩

end PricedGrammars.Book.ChapterII

# The two halves and the main theorems

The folders of the library and, for each subject, its headline theorem with the signature copied from the source.
The folders are mapped in `ARCHITECTURE.md`; the words are defined in `GLOSSARY.md`.

## The two halves

### The general mathematics — `PricedGrammars.Classical`

`PricedGrammars/Classical/` is general mathematics stated for mathlib's objects, mostly in mathlib's namespaces
(`Matrix`, `Complex`, `ProbabilityTheory`, `Real`, `InformationTheory`, `MeasureTheory`, …). It imports nothing from
the grammar theory, only mathlib and itself. The statements of the named theorems are the literature's: the sources are
in the modules' `## References`, a variant of a named theorem says that it is one, and a module without references
states elementary or auxiliary facts or follows a module that has them. Every proof is this library's own. (`Classical`
names the folder and its module prefix; it is unrelated to Lean's `Classical` namespace of `Classical.choice`.) One
module (under `PricedGrammars.Classical.`) and one headline declaration per subject, with the hypotheses that matter:

- Perron–Frobenius for an *irreducible* matrix (`Matrix.IsIrreducible`), with the Perron root algebraically simple —
  `NonnegMatrix.PerronSimplicity`: `Matrix.exists_perron_algebraically_simple`
- every irreducible principal block of a nonnegative matrix (an index set on which the block is
  irreducible; it need not be a whole strongly connected component): an eigenvector of the zero-padded block
  (not of the matrix), positive on the block and zero off it, with an eigenvalue `r > 0` no smaller than the block's
  spectral radius, hence equal to it — `NonnegMatrix.BlockClass`: `Matrix.exists_blockOn_eigenvector`
- a nonnegative matrix, reducible or not: its spectral radius is the largest of those of its blocks on the strongly
  connected classes — `NonnegMatrix.FrobeniusNormalForm`:
  `Matrix.spectralRadius_eq_iSup_sccClass`
- Wielandt's exponent: a nonnegative `n × n` matrix is primitive exactly when its power `(n − 1)² + 1` is entrywise
  positive (that no smaller exponent serves is not proved) — `NonnegMatrix.WielandtSharp`:
  `Matrix.isPrimitive_iff_pow_wielandt_pos`
- the affine Neumann certificate (`W = d + M·W` with `M, d, W ≥ 0`, every entry of `d` either `0` or at least `1`,
  and the rows of `M` vanishing where `d` does, gives `ρ(M) < 1`; the threshold `1` is the normalisation of `d`)
  — `NonnegMatrix.AffineNeumann`:
  `Matrix.spectralRadius_lt_one_of_affine_gap`
- Cauchy's theorem on open star-shaped sets — `ContourIntegral.Cauchy`: `Complex.contourIntegral_eq_zero_of_starConvex`
- the Hankel representation on a slit disc — `ContourIntegral.HankelLimit`: `Complex.hankel_representation_limit`
- the Δ-domain `O`-transfer at every exponent `α ≥ 0` — `SingularityAnalysis.DeltaTransferGeneral`:
  `Complex.norm_seriesCoeff_le_of_deltaDomain`
- the transfer for a function equal near `0` to a multiple of `(1 − z/ρ)^{−a}`, `a` not one of `0, −1, −2, …`, plus a
  function holomorphic on a larger disc — `SingularityAnalysis.SingularTransfer`:
  `Complex.isEquivalent_seriesCoeff_of_decomposition`
- Berry–Esseen for i.i.d. summands with a finite third moment, with the explicit constant `21/4`
  (smaller constants are known in the literature and are not proved here) —
  `Probability.EsseenSharpened`:
  `ProbabilityTheory.BerryEsseen.kolmogorovDist_inv_sqrt_mul_sum_le_21_div_4`
- Esseen's smoothing inequality, with the constants `2/π` and `24/π` — `Probability.EsseenSharpened`:
  `ProbabilityTheory.Esseen.kolmogorovDist_le_esseen_24_div_pi`
- the multivariate central limit theorem by Cramér–Wold — `Probability.CramerWold`:
  `ProbabilityTheory.tendstoInDistribution_clt`
- the delta method — `Probability.DeltaMethod`: `ProbabilityTheory.tendstoInDistribution_deltaMethod`
- Hájek's convolution theorem — `Probability.HajekConvolution`:
  `ProbabilityTheory.IsLocallyAsymptoticallyNormal.exists_eq_conv`
- McDiarmid's bounded-differences inequality — `Probability.McDiarmid`:
  `ProbabilityTheory.measure_abs_sub_integral_ge_le_of_boundedDifferences`
- Ville's inequality — `Probability.Ville`: `MeasureTheory.Supermartingale.measure_exists_le_le`
- Karlin's occupancy asymptotic, almost surely, when the count of atoms
  of mass at least `1/x` varies regularly with an index in `(0, 1)` —
  `Probability.KarlinAlmostSure`:
  `ProbabilityTheory.Occupancy.ae_tendsto_distinctCountUpto_div_nuR`
- Brouwer's fixed-point theorem for nonempty compact convex sets in finite dimension — `Topology.BrouwerConvex`:
  `Convex.fixedPointProperty_of_isCompact`
- Kuhn's cubical lemma — `Topology.KuhnCubicalLemma`: `KuhnSimplex.odd_card_isComplete`
- Pinsker's inequality on a countable set — `InformationTheory.DiscretePinsker`:
  `InformationTheory.abs_sub_le_sqrt_of_discreteRelEntropy_le`
- Faddeev's theorem — a symmetric index of finite probability vectors obeying the grouping recursion,
  with `ψ_2` continuous and `ψ_2(½, ½) = log 2`, is the Shannon entropy at every arity —
  `InformationTheory.FaddeevTheorem`: `Faddeev.eq_sum_negMulLog_of_two_outcome`
  (its instance calibrated at every arity, `InformationTheory.FaddeevCharacterization`:
  `Faddeev.entropy_eq_of_faddeevAxioms`)
- Erdős's lemma on additive functions — a completely additive `f : ℕ → ℝ` with `f(n+1) − f(n) → 0` is
  `c · log n` for `n ≥ 1` — `NumberTheory.ErdosAdditive`: `ErdosAdditive.eq_mul_log_of_mul_add_of_tendsto_sub`
- the analytic implicit function theorem — `Calculus.ImplicitAnalytic`: `AnalyticAt.analyticAt_implicitFunction`
- Farkas' lemma over an ordered field — `Convex.Farkas`: `LinearMap.exists_nonneg_eq_sum_of_forall_nonneg`
- moments and cumulants through set partitions — `Combinatorics.SetPartitionCumulants`: `SetPartition.expSum_logSum`
- the field `ℚ(√p : p ∈ S)`, `S` a finite set of primes, has degree `2^|S|` — `FieldTheory.Multiquadratic`:
  `IntermediateField.finrank_adjoin_sqrt_primes`
- Kleene iteration reaches the least fixed point in finite height — `Order.FiniteHeightFixedPoint`:
  `OrderHom.iterate_bot_eq_lfp_of_krullDim_le`
- Hölder's inequality for a countable sum of exponentials — `Convex.LogSumExpConvex`:
  `Real.summable_and_tsum_exp_add_mul_le`

The hub `PricedGrammars/Classical.lean` imports every module of the folder, and its docstring lists a
selection of them in reading order. The folder's
witnesses (controls, sharpness and refutations for the analytic layer) are in `Classical/Counterexamples/`, in the
namespace `Counterexample`.

### The theory of priced grammars

The library has thirteen folders: eleven of grammar theory, `Witness/`, and `Classical/` above. Each folder has a hub,
`PricedGrammars/<Folder>.lean`, that imports the folder and whose docstring is its map: what the folder
establishes, the reading order, the entry declarations with their hypotheses, and what it does not claim. In reading
order:

- `Skeleton/` (hub `PricedGrammars.Skeleton`) — the grammar read as its skeleton: derivations
  and their size, productivity, reach and preconditioning, masks, the condensation into components with their stays
  and exits, maps and isomorphisms.
- `ChargedOperator/` (hub `PricedGrammars.ChargedOperator`) — the charged operator and its fixed point
  `Γ̄` at every positive charge and share vector: existence iff productive, uniqueness, fair schedules, divergence off
  the productive rules, the affine identity, subcriticality and the spectral radius.
- `Charge/` (hub `PricedGrammars.Charge`) — charges, the accumulated charge of a derivation, cost families
  and their contract, the component-supplied route, admissible grammars.
- `Pricing/` (hub `PricedGrammars.Pricing`) — share vectors and the chart, the pricing output, softmax
  shares, closed faces and masks at the pricing, external and named laws, the unit and flat bases, re-charging, and
  a caller's table read at a size target (the size-tilted reading behind RECAST and the exact IMPORT, the law of its
  expected size closest to the table in relative entropy), and the natural domain in log-weights.
- `DerivationLaw/` (hub `PricedGrammars.DerivationLaw`) — the derivation law, first as a multitype
  branching process (`BranchingProcess/`), then its measurements: `Visitation/` (with the charge-pointed law and its
  spine), `Moments/`, `Entropy/`, `Divergence/`, `Collision/`, `Census/`, `Enumeration/`.
- `Solver/` (hub `PricedGrammars.Solver`) — computing and certifying `Γ̄`: the Newton–policy step, tangent
  calculus, brackets and enclosures, layered solves, re-solving after a change.
- `Diversity/` (hub `PricedGrammars.Diversity`) — the Diversity family, one component-supplied cost family:
  its export vector, contract, pricing and certificates.
- `Sweep/` (hub `PricedGrammars.Sweep`) — drawing ever longer and more varied derivations against a repeat
  budget (proved kept by the ramp; for Laps, only what a stage search adopts is proved): the shared objects at the
  folder root (repeat measures, the stage clock, discovery), `Laps/` (the decorated skeleton, the stay row and the
  forced law, a draw law whose table agrees with the decorated skeleton copy by copy), `Ramp/` (the size-invariant
  family, the ramp, its stage laws as draw laws, the counter skeleton, isomorphic to the live part of the stage table).
- `Estimation/` (hub `PricedGrammars.Estimation`) — reading shares off data and tuning them: corpora,
  estimators and their efficiency, expectation-maximisation in shares (the plain round, the MAP round of a prior read
  as counts, and the check any candidate share vector passes or fails), the counting bridge (expected counts carried
  through an injective forgetting, one linear solve), split–merge training in shares (the refined shares lose no
  fit; the merge back is the closest pricing to the forgotten law, its loss at most the spread of the copies),
  the annealed and Viterbi rounds at counts the program hands back, priors and safe moves, tuning, count targets and
  count conditions.
- `StructureChange/` (hub `PricedGrammars.StructureChange`) — duplication, merge, lift, union, composition,
  constraint by a tree automaton (a nondeterministic one determinised by the subset construction; conditions on the
  words among them, by the yield automaton of a token checker, and the span form of a sentence, a kept set of the state
  synchroniser), parsing by theorem (the parses at their posterior odds, their enumeration, surprisal and perplexity,
  the counting bridge, the tempered counts and the best parse, prefixes), the conditional law of a kept set with unique
  runs, depth limits, factoring, grouping, inlining, products, masks; refinements (forgetting onto a grammar, fibres and
  fibre observations, the uniform refinement and the refined shares, exact forgetting when the copies agree); the change
  record and the round trips; the drawing layer's general object, the rooted labelled copy and its draw law, one
  object with the state synchroniser's copies, and the finite-machine weightings whose images are its draw laws; and
  maps of the derivations: discovery through a map, and what strings keep of a derivation.
- `Countable/` (hub `PricedGrammars.Countable`) — the pricing theory on countable skeletons: the charged operator
  on `[0, ∞]` vectors and its least fixed point, solved charges and their uniqueness, the pricing output, the chart on
  exact share profiles, rule truncations and cuts, the wall, computable presentations, and the reading of a finite
  skeleton as a countable one.
- `Witness/` (hub `PricedGrammars.Witness`) — witness grammars that show a hypothesis is needed, a bound
  is attained, or a case is inhabited; outside the folder only its hub and the roll-up import its modules.
- `Classical/` (hub `PricedGrammars.Classical`) — the general mathematics, the other half above.

## Main theorems

Signatures are copied from the source and shortened to the statement; `…` marks conjuncts left out (the source has
them all). They read under the source's section variables — `{V : Type*} [Fintype V]`, `[DecidableEq V]` where the
statement needs it, `G : Skeleton V`, and where free `γ m : G.ProdFun` (a charge and a share vector or unnormalised
shares, `G.ProdFun = ∀ R, G.Production R → ℝ`) — and `open Filter Topology`. Most theorems of `StructureChange/`,
many of `Sweep/` and a few elsewhere fix the rule type in `Type` rather than `Type*`; their signatures show `{V : Type}`.
The comment above each names its module and the hypotheses a reader would otherwise assume away.
`G.IsUnnormalizedShares m` asks only that every entry be positive; `G.IsShareVector m` adds that the entries of each
rule sum to its number of productions `n_R`.

Several statements carry a flag `cut : Bool` choosing the skeleton a pricing is read on: `G.cutIf cut` is the cut
skeleton (every reference leaving a rule's component deleted) when `cut` holds and `G` otherwise, with the same
productions. At a charge `γ` and shares `m`, `G.drawnChart cut γ m` are the rows that pricing draws (the chart of
that skeleton), `G.shareLaw cut γ m s` their derivation law from `s` (the priced law; on the cut arm, the cut
law), and `G.drawnUses cut γ m s` the expected number of applications of each production (visitation times row).
The cut skeleton serves the charges of `Charge/ComponentSupplied/` and `Diversity/`, which read each cyclic
component's pricing on its own; the flag has nothing to do with the sweep;
`docs/GLOSSARY.md` lists these and every other word.

### `Skeleton/`

```lean
-- Skeleton.Derivations — no hypothesis on the skeleton
theorem PricedGrammars.Skeleton.nonempty_derivation_iff (R : V) :
    Nonempty (G.Derivation R) ↔ G.IsProductive R

-- Skeleton.ReachAcyclicDerivations — finitely many derivations when everything reached is acyclic
theorem PricedGrammars.DerivationCount.finite_derivation_of_forall_reach_isAcyclicComponent
    {G : Skeleton V} {R : V}
    (h : ∀ S, G.Reach R S → Condensation.IsAcyclicComponent G S) : Finite (G.Derivation R)
```

### `ChargedOperator/`

```lean
-- ChargedOperator.ChargedSolveDynamics — general positive charge, share vector. On a productive skeleton the two
-- conjuncts give exactly one nonnegative fixed point
theorem PricedGrammars.ChargedSolveDynamics.exists_isNonnegFixedPoint_iff_and_unique
    (G : Skeleton V)
    (γ m : G.ProdFun) (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) :
    ((∃ Γ, G.IsNonnegFixedPoint γ m Γ) ↔ G.Productive) ∧
    ∀ Γ Γ', G.IsNonnegFixedPoint γ m Γ → G.IsNonnegFixedPoint γ m Γ' → Γ = Γ'

-- ChargedOperator.ChargedSolveDynamics — a fixed point is assumed; every fair schedule, every start ≥ 0
theorem PricedGrammars.ChargedSolveDynamics.tendsto_chargedIter [DecidableEq V]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ)
    {U : ℕ → Finset V} (hU : IsFair U) {x₀ : V → ℝ} (hx₀ : ∀ S, 0 ≤ x₀ S) :
    Tendsto (G.chargedIter γ m U x₀) atTop (𝓝 Γ)

-- ChargedOperator.ChargedUnproductiveDivergence — positive charge, share vector
theorem PricedGrammars.Skeleton.tendsto_chargedIter_atTop_of_not_isProductive [DecidableEq V]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {U : ℕ → Finset V} (hU : IsFair U) {x₀ : V → ℝ}
    (hx₀ : ∀ S, 0 ≤ x₀ S) {R : V} (hR : ¬ G.IsProductive R) :
    Tendsto (fun t => G.chargedIter γ m U x₀ t R) atTop atTop

-- ChargedOperator.Divergence — the special case of the step charge `1 + cost` and equal shares (`G.Φ`)
theorem PricedGrammars.Skeleton.productive_iff_forall_exists_lim :
    G.Productive ↔ ∀ R, ∃ L : ℝ,
      Filter.Tendsto (fun k => (G.Φ^[k] (0 : V → ℝ)) R) Filter.atTop (𝓝 L)

-- ChargedOperator.ConcaveUniqueness — the step charge, unnormalised shares; no productivity hypothesis
theorem PricedGrammars.Skeleton.fixedPointAtShares_unique (hm : ∀ R p, 0 < m R p)
    {x y : V → ℝ} (hx : ∀ S, 0 ≤ x S) (hy : ∀ S, 0 ≤ y S)
    (hxfix : ∀ R, G.PhiAtShares m x R = x R) (hyfix : ∀ R, G.PhiAtShares m y R = y R) :
    x = y

-- ChargedOperator.CondensationRadius — any nonnegative row; no irreducibility
theorem PricedGrammars.Skeleton.spectralRadius_meanMatrix_lt_one_iff [Nonempty V]
    {P : ∀ R, G.Production R → ℝ} (hP : ∀ R (p : G.Production R), 0 ≤ P R p) :
    spectralRadius ℂ ((G.meanMatrix P).map Complex.ofReal) < 1 ↔
      ∀ x : V, spectralRadius ℂ ((blockOn (G.meanMatrix P)
        (condensationClass (G.meanMatrix P) x)).map Complex.ofReal) < 1
```

### `Charge/`

```lean
-- Charge.DerivationChargeLinearity — every skeleton, every real charge, every complete derivation
theorem PricedGrammars.BlockLift.derivCharge_eq_sum_prodCount (H : Skeleton V)
    (f : H.ProdFun) {R : V} (w : H.Derivation R) :
    derivCharge f w =
      ∑ e : Σ R : V, H.Production R, (ResidualLedger.prodCount H e.2 w : ℝ) * f e.1 e.2

-- Charge.PreconditionAdmissible — productive on the reach of `s`; charge positive where active
theorem PricedGrammars.Skeleton.isAdmissibleGrammar_precondition (s : V) {γ : G.ProdFun}
    (hG : ∀ R, G.Reach s R → G.IsProductive R)
    (hγ : G.IsActiveCharge s γ) :
    (G.precondition s).IsAdmissibleGrammar (G.reachStart s) (G.restrictProdFun s γ)
```

### `Pricing/`

```lean
-- Pricing.PricedRadiusMargin — a priced grammar (positive charge, share vector, nonnegative fixed point) on a
-- skeleton with at least one rule: proper, positive, the pricing identity, the radius bound, a floor under every
-- row, and the solved charge as the expected accumulated charge
-- (subcriticality itself is `isSubcriticalLaw_output`)
theorem PricedGrammars.Skeleton.PricedGrammar.safe_pricing [DecidableEq V]
    [Nonempty ((R : V) × G.Production R)] (P : G.PricedGrammar) :
    (G.IsProperLaw P.output ∧ G.IsPositiveLaw P.output ∧ …) ∧
    ((∀ R, P.solvedCharge R = P.chargePerNode R + (P.meanMat *ᵥ P.solvedCharge) R) ∧ …) ∧
    (Matrix.realRadius P.meanMat ≤ 1 - ⨅ R, P.chargePerNode R / P.solvedCharge R ∧ … ∧
      1 - G.leastCharge P.charge / ⨆ R, P.solvedCharge R < 1) ∧
    (∀ R (p : G.Production R),
      P.shares R p * G.leastCharge P.charge / ((G.n R : ℝ) * ⨆ q : G.Production R,
          P.prodSolvedCharge R q)
        ≤ P.output R p) ∧
    (∀ R, ∫⁻ τ, G.accumulatedCharge P.charge R τ ∂(P.derivationMeasure R) =
      ENNReal.ofReal (P.solvedCharge R))

-- Pricing.PricingOutput — positive charge, unnormalised shares, a fixed point
theorem PricedGrammars.UnnormalizedSharePricing.isProperLaw_pricingOutput (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    G.IsProperLaw (G.pricingOutput γ m Γ)

-- Pricing.ChargedChartBijection — productive, positive charge
theorem PricedGrammars.ChargedChartBijection.chart_bijection (G : Skeleton V)
    (hG : G.Productive) (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) :
    Set.BijOn (G.chart γ) {m | G.IsShareVector m}
      {Q | G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ G.IsSubcriticalLaw Q} ∧
    (∀ Q : G.ProdFun, G.IsProperLaw Q → G.IsPositiveLaw Q → G.IsSubcriticalLaw Q →
      G.IsShareVector (G.chartInv γ Q) ∧ G.chart γ (G.chartInv γ Q) = Q ∧
        G.IsNonnegFixedPoint γ (G.chartInv γ Q) (G.expectedCharge γ Q)) ∧ …

-- Pricing.PricedOutputCharacterization — `P` a priced grammar
theorem PricedGrammars.PricedOutputCharacterization.ratio_iff_eq_output
    (P : G.PricedGrammar) (Q : G.ProdFun) :
    (G.IsProperLaw Q ∧ G.IsSubcriticalLaw Q ∧
      ∀ R (p q : G.Production R),
        Q R p * G.prodChargeAtExpected P.charge Q R p * P.shares R q =
          Q R q * G.prodChargeAtExpected P.charge Q R q * P.shares R p) ↔
      Q = P.output
```

**A caller's table: IMPORT and RECAST.** Throughout, the *size* of a derivation is its number of nodes
(`DerivationLaw.nodeCount`). IMPORT reads a *safe* table exactly and nothing else: a proper, strictly positive,
subcritical law enters by the chart (`Skeleton.chartInv`, the theorem above). RECAST takes any caller's grammar or
weight file `ω ≥ 0` — subcritical, critical (a law of spectral radius one: from some rule the expected size is
infinite, and when the law is strictly positive on a productive skeleton every derivation still finishes with
probability one),
supercritical or unnormalisable — to a safe table: the rows of its **size-tilted reading** at a **size target**, the
**recast table**, which IMPORT then reads exactly; it is the law of its expected size closest to the caller's table in
relative entropy, and the only one. The reading at a scale `x` gives a derivation `τ` the mass `x^{|τ|}·Π_τ ω / Z^x_s`
(`Skeleton.sizeTiltRows`); the **radius of convergence** `x_ω` of the size series is the supremum of the scales at
which the size transform `Z^x_s` is finite (`Skeleton.sizeWall`). The theorems, all for `ω ≥ 0`:

- `Skeleton.sizeWall_pos` (`Pricing/SizeTargetReading`) — the radius of convergence is positive.
- `Skeleton.sizeTiltRows_liveTable_door` (`Pricing/SizeTargetReading`) — with a derivation of positive weight from the
  start, below the radius of convergence: the reading is a probability law and, on the table's live support
  (`Skeleton.liveTableSkeleton`), a proper, strictly positive, subcritical law priced at every positive charge by
  exactly one share vector, the one the chart reads off it. `Skeleton.sizeTiltRows_odds_and_sizeLaw`: within a size
  every odds is the caller's; across sizes the odds move by `x^{n−n′}` alone (at a scale below one, the larger
  derivations lose weight against the smaller); the size law is `x^n·W_n / Z^x_s`, `W_n` the total weight of the
  derivations of size `n`.
- `Skeleton.existsUnique_sizeTiltExpectedSize_eq` (`Pricing/SizeTargetParameter`) — every target strictly between the
  least size of positive weight and the supremum of the expected sizes below the radius of convergence is met by exactly
  one scale below that radius; `Skeleton.sizeTiltRows_liveTable_install` adds that the chart reads the recast table at
  that scale as a share vector at every positive charge of the live support. `Skeleton.sizeTiltRows_one_exact`: when the
  radius of convergence lies beyond one, the scale `1` gives the table's named-law reading;
  `Skeleton.sizeTilt_defaultTarget`: otherwise (the critical law of the witness below is a case) the expected size of
  the unit base on the live support is a target.
- `Skeleton.sizeTiltRows_closest` (`Pricing/SizeTargetClosest`) — the recast table is the nearest law:
  below the radius of convergence, among the laws on the derivations from the start of the reading's own
  expected size `n̄_ω(x)` that charge only derivations of positive weight, the reading is closest to the table in
  relative entropy `D(R ‖ ω) = Σ_τ R(τ) ln (R(τ)/Π_τ ω)`, and `Skeleton.sizeTiltRows_closest_unique` makes it the only
  one at that distance — the Gibbs variational principle for the size tilt, with only `ω ≥ 0` assumed; the
  relative entropy is a real series whose negative part is summable, compared where it is summable, and
  `Skeleton.hasSum_prob_sizeTiltRows_mul_log_div` gives its value at the reading, `n̄_ω(x) ln x − ln Z^x_s`.
- `Skeleton.liveTable_forget_theory` (`Pricing/SizeTargetLiveSupport`) — a table with zero entries or dead rules is
  read back on the caller's grammar: at every rule of the live support, forgetting the support is injective onto the
  derivations of positive weight and keeps size and weight; the size transform at every real scale and the size-tilt
  rows agree on the two (`Skeleton.sizeTransform_liveTableRead_of_treeTotal_ne_zero`,
  `Skeleton.sizeTiltRows_liveTableSkeleton`).
- `Skeleton.not_exists_isSubcriticalLaw_odds` (`Pricing/SizeTargetImport`) — when a proper law's law
  conditioned on finishing is not subcritical, no proper law subcritical on its support keeps every odds of it; when
  it is, `Skeleton.conditioned_keepsOdds` gives the odds-keeping law, the recast table at scale one.
- `Witness/SizeTargetWitness` — the critical even-odds law on `S → ⟨S⟩⟨S⟩ | ε` recast at `x = 4/5` (rows
  `(1/5, 4/5)`, expected size `5/3`; `SizeTargetWitness.criticalWitness_sizeTarget`) and a supercritical law recast
  at scale one to its law conditioned on finishing (`SizeTargetWitness.conditionedWitness_sizeTarget`).

The report RECAST hands back beside the rows — the scale, the radius of convergence, the expected sizes before and
after, the finishing probability when below one, the dead rules and productions dropped — consists of objects named in
these statements; no output channel is modelled. The one input with no reading is a table under which no derivation
from the start has positive weight (`NamedLaw.treeTotal ω s = 0`).

**Log-weights: a second convexification.** The first is the pricing's: every convex combination of share vectors is a
share vector, and so prices to a safe law. The second is in log-weights.
A table of log-weights `θ`, a real number on every production, gives a
derivation the weight `e^{Σ_u θ(p_u)}`; its tree total `Z_s(θ)` from the start is the tree total of the weight table
`e^θ`. The *natural domain* `D_s`, the tables of finite tree total, is convex and `log Z_s` is convex on it
(`NaturalDomain.convex_natDomain`, `NaturalDomain.convexOn_logTreeTotal`, in `Pricing/NaturalDomain`). A *rule
potential* shifts a table without changing the law it names; on a productive skeleton preconditioned at the start, two
tables of `D_s` name one law exactly when they differ by a rule potential, and the tables modulo the potentials have
dimension `Σ_R (n_R − 1)`, that of the share simplices (`NaturalDomain.logLinearLaw_eq_iff_differByPotential`,
`NaturalDomain.natDomain_gauge_dim`, in `Pricing/NaturalDomainGauge`). On a productive skeleton preconditioned at the
start, the tables in the interior of `D_s` name exactly the safe laws and the rest of `D_s` exactly the strictly
positive critical laws, while the log table of a strictly positive supercritical law names that law conditioned on
finishing (`NaturalDomain.interior_natDomain_eq_safe`, `NaturalDomain.natDomain_diff_interior_eq_critical`,
`NaturalDomain.shareLogits_of_one_lt_realRadius`, in `Pricing/NaturalDomainInterior`). The geometric mixture of two safe
laws, the escort, the size tilt and the maximum-entropy rows are lines in log-weights (`NaturalDomain.natDomain_line`,
`NaturalDomain.natDomain_geometricMixture`, `NaturalDomain.natDomain_escort`, `NaturalDomain.natDomain_sizeTilt`,
`NaturalDomain.natDomain_maxEntropy`, in `Pricing/NaturalDomainLines`), and the law of proper subcritical rows that
vanish on some productions is a limit of laws named by interior tables (`NaturalDomain.faceTable_limit`, in
`Pricing/NaturalDomainFace`). In probability coordinates the safe laws are not convex: two safe row assignments can have
a row midpoint of radius `3/2` (`NaturalDomainWitness.not_convex_rows_witness`, in `Witness/NaturalDomainWitness`).

**The wall.** A proper law `Q` is inside the wall at a share scale `𝔰 > 0` when the spectral radius `ρ(M_Q)` of its
mean matrix is below `𝔰`, and on the wall at `𝔰` when it equals `𝔰`. At share scale one the proper laws inside are the
subcritical ones. The size wall of a table, its radius of convergence above, is another quantity: it bounds the
scale `x` of that table's size tilts, which is neither a size nor the share scale `𝔰`.

```lean
-- Pricing.FinishingFrontier — productive; `Q` runs over the proper, strictly positive laws. `extinctionVector Q R` is
-- the probability that a derivation from `R` finishes. The other conjuncts: these laws form a closed set, its interior
-- is radius below one, and the set is open exactly when no rule lies in a branching component
theorem PricedGrammars.Skeleton.finishing_positiveLaws_frontier [DecidableEq V] (hG : G.Productive) :
    {Q : {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q} | ∀ R, G.extinctionVector Q.1 R = 1} =
      {Q | (G.meanMatrix Q.1).realRadius ≤ 1} ∧ … ∧
    frontier {Q : {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q} | ∀ R, G.extinctionVector Q.1 R = 1} =
      {Q | (G.meanMatrix Q.1).realRadius = 1} ∧
    ((frontier {Q : {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q} |
        ∀ R, G.extinctionVector Q.1 R = 1}).Nonempty ↔ ∃ R, Condensation.IsBranchingComponent G R) ∧ …

-- Pricing.WallAnyApproach — positive charge; proper laws `Q t`, each inside the wall at its share scale `s t`. The
-- total over the rules; at a strictly positive limit `Skeleton.discountedExpectedCharge_wall_dichotomy` (same module)
-- says at which rules the discounted expected charge leaves every bound
theorem PricedGrammars.Skeleton.tendsto_sum_discountedExpectedCharge_atTop_iff [DecidableEq V]
    (hγ : G.IsPositiveCharge γ) {Q : ℕ → G.ProdFun} {s : ℕ → ℝ} (hQ : ∀ t, G.IsProperLaw (Q t))
    (hρ : ∀ t, (G.meanMatrix (Q t)).realRadius < s t) {Qlim : G.ProdFun} {slim : ℝ}
    (hQl : Tendsto Q atTop (𝓝 Qlim)) (hsl : Tendsto s atTop (𝓝 slim)) (hs0 : 0 < slim) :
    Tendsto (fun t => ∑ R, G.discountedExpectedCharge γ (Q t) (s t) R) atTop atTop ↔
      (G.meanMatrix Qlim).realRadius = slim
```

### `DerivationLaw/`

```lean
-- DerivationLaw.Moments.SizeExponentialMoment — a proper, subcritical row assignment
lemma PricedGrammars.Skeleton.isProbabilityMeasure_derivationMeasure {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (R : V) :
    IsProbabilityMeasure (G.derivationMeasure Q hQ R)

-- DerivationLaw.Moments.PricedAccumulatedCharge — at a priced grammar:
-- the solved charge is the expected accumulated charge
theorem PricedGrammars.Skeleton.PricedGrammar.statMean_charge_eq_solvedCharge [DecidableEq V]
    (P : G.PricedGrammar) :
    P.statMean P.charge = P.solvedCharge

-- DerivationLaw.Entropy.DerivationEntropyLedger — proper, subcritical law
theorem PricedGrammars.EntropyLedger.derivationEntropy_eq_sum_visits_mul
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (s : V) :
    G.derivationEntropy Q s =
      ∑ R, CriticalVisits.visits G Q s R * DerivationLaw.ruleEntropy G Q R

-- DerivationLaw.Entropy.DerivationEntropyLedger — at a priced grammar: the pricing form, visits times the row
-- entropy `ln(n_R/Γ̄(R)) + Σ_p P ln Γ̄(p) − Σ_p P ln m_p` (`Skeleton.PricedGrammar.rowEntropy`, which is the row's
-- Shannon entropy by `SolvedChargeEntropy.rowEntropy_eq_ruleEntropy`)
theorem PricedGrammars.EntropyLedger.derivationEntropy_eq_sum_meanTreeLawVisitation_mul (s : V) :
    P.derivationEntropy s =
      ∑ R, G.meanTreeLawVisitation P.charge P.shares s R * P.rowEntropy R

-- DerivationLaw.Divergence.VisitWeightedLedger — first law proper and subcritical, second strictly positive
theorem PricedGrammars.Skeleton.treeDivergence_eq_sum_treeLawVisitation {P Q : G.ProdFun}
    (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P) (hQ : G.IsPositiveLaw Q) (s : V) :
    VisitKL.treeDivergence G s P Q = ∑ R, G.treeLawVisitation P s R * VisitKL.rowKL G P Q R
```

**A unit of charge traced to its root: the spine.** Mark one node `u` of a derivation `τ` and give the marked
derivation the mass `P(τ)·γ(p_u)`, its probability times the charge of the production at the mark. At every priced
grammar these masses add up to the solved charge `Γ̄(s)`, and the root applies `p` with mass `m_p·Γ̄(s)/n_s`, a
share `m_p/n_s` of the total: the share vector is the root's choice of a unit of charge
(`Skeleton.PricedGrammar.rootApplies_chargePointed`, in `DerivationLaw/Visitation/ChargePointedSpine`). Normalised by
`Γ̄(s)` this is the charge-pointed law (`Skeleton.PricedGrammar.chargePointedLaw`, in
`DerivationLaw/Visitation/ChargePointedMeasure`), read through the split of a marked derivation along the path from
the root to the mark (`DerivationLaw/Visitation/MarkedDerivation`). The path is the *spine*, a killed chain on rules:
at a node of rule `R` it applies `p` with probability `m_p/n_R`, then stops with probability `γ(p)/Γ̄(p)` or moves to
a reference to rule `S` with probability `Γ̄(S)/Γ̄(p)` per reference; given the path, the derivations at the references off
it are independent, each with the derivation law of the pricing output from its rule
(`Skeleton.PricedGrammar.map_chargePointedLaw_stop`, `Skeleton.PricedGrammar.map_chargePointedLaw_step`, in
`DerivationLaw/Visitation/SpinalDecomposition`). The mark applies `p` with probability `t_s(p)·γ(p)/Γ̄(s)`,
`t_s(p)` the expected uses of `p` in a derivation from `s`
(`Skeleton.PricedGrammar.chargePointedLaw_markStopping`), and for every statistic `F ≥ 0` of a marked derivation,
`𝔼[Σ_u γ(p_u)·F(τ, u)] = Γ̄(s)·𝔼[F]` under the charge-pointed law
(`Skeleton.PricedGrammar.manyToOne_chargePointedLaw`). The shares are the equal shares exactly when every production
of every rule `R` holds the root mass `Γ̄(R)/n_R` (`Skeleton.PricedGrammar.equalShares_iff_rootApplies`).
`Witness/ChargePointedSpineWitness` shows that the spine's expected occupation and its stopping law are different
readings (`PointedNodeWitness.spine_witness`).

### `Solver/`

```lean
-- Solver.ChargedNewton — a fixed point assumed, start at a supersolution; the rate is the next theorem
theorem PricedGrammars.Skeleton.tendsto_newtonIter
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ x : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hx : G.IsSupersolution γ m x) :
    Tendsto (G.newtonIter γ m x) atTop (𝓝 Γ)

-- Solver.ChargedOneBitEnvelope — one step from a supersolution: the relative error ξ = `errorNorm Γ x`
-- (the Γ-weighted sup-norm of `x − Γ`) ↦ ≤ ξ²/(2ξ + 1)
theorem PricedGrammars.Skeleton.errorNorm_newtonStep_le_and_le_min [DecidableEq V]
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {x : V → ℝ} (hx : G.IsSupersolution γ m x) :
    errorNorm Γ (G.newtonStep γ m x) ≤ errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1) ∧
      errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1)
        ≤ min (errorNorm Γ x / 2) (errorNorm Γ x ^ 2) ∧
      (0 < errorNorm Γ x →
        errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1) < errorNorm Γ x / 2)
```

### `Diversity/`

```lean
-- Diversity.DiversityTicket — every `m`, a share vector or not; no productivity hypothesis
theorem PricedGrammars.Skeleton.existsUnique_isDiversityExportVector (m : G.ProdFun) :
    ∃! pool : V → ℝ, G.IsDiversityExportVector m pool

-- Diversity.DiversityPricingTheory — productive, a positive value `pool` at every rule, a share vector
theorem PricedGrammars.Skeleton.diversityPricing_certificate (hG : G.Productive)
    (pool : V → ℝ) (hpool : ∀ S, 0 < pool S) (m : G.ProdFun)
    (hm : G.IsShareVector m) :
    (∀ R (p : G.Production R), 0 < Condensation.charge G pool R p) ∧
    (Condensation.cutGraph G).Productive ∧
    (∃! W : V → ℝ,
      (Condensation.cutGraph G).IsNonnegFixedPoint (Condensation.charge G pool) m W) ∧
    … ∧ G.IsProperLaw (G.diversityRows pool m) ∧ G.IsPositiveLaw (G.diversityRows pool m) ∧
    … ∧ G.IsSubcriticalLaw (G.diversityRows pool m) ∧ … ∧ Matrix.realRadius (G.diversityMean pool m) < 1
```

### `Sweep/`

```lean
-- Sweep.Laps.DecoratedLaw — `σ : DecoratedSkeleton G`; positive charge, strictly positive law, and the
-- decorated rows subcritical (`hsub`, which `Laps.DecoratedSkeleton.isSubcriticalLaw_maskedRows` gives for a
-- proper subcritical law). The share vector that prices Laps' rows on the decorated skeleton; Laps draws from the
-- rows and never reads it
theorem PricedGrammars.Laps.DecoratedSkeleton.chart_installedShares
    {γ : ∀ R, G.Production R → ℝ} (hγ : G.IsPositiveCharge γ) {P : G.ProdFun} (hP : G.IsPositiveLaw P)
    (hsub : σ.skeleton.IsSubcriticalLaw (σ.maskedRows P)) :
    σ.skeleton.chart (σ.liftedCharge γ) (σ.installedShares γ P) = σ.maskedRows P

-- Sweep.Laps.ForcedEntryDetour — proper, strictly positive, subcritical law; entries into cyclic
-- components bounded by `K`
theorem PricedGrammars.Laps.lawCriticalOrder_derivationMeasure_le_forcedLaw {V : Type}
    [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V) (P : G.ProdFun) (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) (σ : DecoratedSkeleton G) (K : ℕ)
    (hK : EntriesAtMost σ s K) :
    StageClock.lawCriticalOrder (G.derivationMeasure P hPp s) ≤
      StageClock.lawCriticalOrder (σ.forcedLaw P hPp s)

-- Sweep.Ramp.SizeCapExponent — productive, a proper, strictly positive, subcritical base law, a cyclic component
-- reachable from `s`, 0 < δ < 1, η > 0, checkpoints with slack, every ratio cap and every repeat measure
theorem PricedGrammars.CappedRamp.stageLaws_discovery_rate_of_derivations (hG : G.Productive)
    {s : V} {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (C : RatioCap.{0} (G.Derivation s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s)) (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ) {δ η : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hη : 0 < η) :
    … ∧
    ∀ᵐ ω ∂sweepMeasure N (stageLaws C Pm nodeCount R δ η N),
      Tendsto (fun n : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto n ω) / Real.log n)
        atTop (𝓝 1)
```

The live parts of the sweeps' tables are identified with their skeletons (see *The copies are one copy* in
`DRAWING_LAYER.md`): `Sweep/Ramp/CounterSkeletonIdentification` (`Skeleton.stage_liveRows_skeletonIso`) and
`Sweep/Laps/ForcedIdentification` (`Laps.DecoratedSkeleton.forced_liveRows_reachAgreement`).

### `Estimation/`

```lean
-- Estimation.PlugInEstimator — admissible grammar, either skeleton (`cut`), independent draws at share vector `mstar`
theorem PricedGrammars.Skeleton.ae_tendsto_plugIn (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar) (hm0 : G.IsShareVector m0)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : ℕ → Ω → G.Derivation s) (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    ∀ᵐ ω ∂P, ∀ R (p : G.Production R),
      Tendsto (fun n => cond cut
          ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).cutPlugInEstimate γ m0)
          ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).plugInEstimate γ m0)
          R p) atTop (𝓝 (mstar R p))

-- Estimation.CountConditionsClosest — admissible grammar; some share vector meets the count conditions
theorem PricedGrammars.Skeleton.countConditions_closest_theory (G : Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut cutb : Bool) (γb mb : G.ProdFun)
    (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) (k : ℕ) (a : Fin k → G.ProdFun)
    (abar : Fin k → ℝ)
    (hA : ∃ m : G.ProdFun, G.IsShareVector m ∧
      G.MeetsCountConditions a abar (G.drawnUses cut γ m s)) :
    ∃ mstar : G.ProdFun,
      (G.IsShareVector mstar ∧ G.MeetsCountConditions a abar (G.drawnUses cut γ mstar s)) ∧
      (∀ m : G.ProdFun, G.IsShareVector m →
        G.MeetsCountConditions a abar (G.drawnUses cut γ m s) →
        InformationTheory.discreteRelEntropy (G.shareLaw cut γ mstar s) (G.shareLaw cutb γb mb s) ≤
          InformationTheory.discreteRelEntropy (G.shareLaw cut γ m s) (G.shareLaw cutb γb mb s)) ∧
      … -- uniqueness, positivity of the counts, the count system, the same law on every arm and charge
```

**Priors read as counts: the MAP round.** A prior enters as counts, never as a smoothing of probabilities: its
pseudo-counts, on an admissible grammar, are `N^pr` derivations' worth of a base pricing's expected uses, `N^pr·t⁰_s` at
a base share vector `m⁰` and a strength `N^pr > 0` (`Skeleton.priorCounts`). At a closed share vector `m` fed by
the observation data (it passes the gate, the productivity test, and under its law every observation has positive
mass; `Skeleton.IsFed`), the augmented counts — the posterior expected counts `N_m` plus the pseudo-counts —
are strictly positive, conserve flow with root mass `1 + N^pr` at the start (the weights of the observations sum to
one) and are anchored; the MAP round installs
their count-system shares on the priced skeleton, a share vector whose drawn rows (the rows its pricing gives, on either arm) are the augmented count ratios and, at
a rule the posterior counts never reach, the base's drawn rows (`Skeleton.augmentedCounts_round`,
`Skeleton.mapRound_spec`, in `Estimation/MapEMRounds`). Every round after a fed start is a fed share vector with proper,
strictly positive, subcritical drawn rows (`Skeleton.mapRound_iterate_safe`). The augmented fit `e^{LL^pr}`, the
observed fit times `Π_R Π_p P_m(p|R)^{N^pr t⁰_s(p)}` with `P_m` the re-priced output, never falls across a round and is
at most one, so it rises to a limit along the rounds (`Skeleton.augFit_le_mapRound`, `Skeleton.augFit_le_one`,
`Skeleton.monotone_augFit_mapIterate`); the MAP round is the unique maximiser of the augmented expected complete-data
fit among the gated closed share vectors (`Skeleton.mapQ_le_mapRound_and_eq`). Both arms of the cut flag are covered
throughout.

When the sizes of the observed derivations are bounded by `B` (finite observations give a bound), every round's drawn
rows are at least `N^pr t⁰_s(p)/(N^pr v⁰_s(R) + B)`, `v⁰_s(R) = Σ_{p ∈ R} t⁰_s(p)` the base's expected visits to `R`
(`Skeleton.le_drawnChart_mapRound`), and one compact set of share
vectors holds every round after the start (`Skeleton.exists_isCompact_mapIterate_mem`). With finite observations a limit
point exists; every limit point is a share vector fixed by the round and stationary for the augmented fit in the local
share coordinates, the augmented fit tends to its value there, and a limit point with no other fixed share vector nearby
is the limit of the rounds (`Skeleton.mapIterate_limit_of_finite`, in `Estimation/MapEMConvergence`). A share vector is
fixed exactly when the augmented counts times the solved charges through the productions are proportional to it within
every rule (`Skeleton.mapRound_eq_self_iff`). No rate is stated, a fixed point is not shown to be a local maximum, and
where the fixed points near a limit point form a continuum nothing is claimed about the convergence of the shares.
`Witness/MapEMWitness` shows the difference on `S → ⟨S⟩⟨S⟩⟨S⟩ | a`, at the unit charge and equal base shares, with every
observation the one-node derivation: a uniform pseudo-count `c` on both productions, read as frequencies — exactly the
edit the program does not make — gives the stay the probability `c/(2c + T)` (`T` the number of observations), critical
at `c = T` and from there on the drawn rows of no share vector at any positive charge
(`MapEMWitness.uniform_not_prior`); the flow-conserving prior never tips the grammar, its MAP row at the stay being at
most the base row `P⁰(stay) = Γ̄/(2(1 + 3Γ̄))`, `Γ̄ = (2 + √10)/3`, in `(0.139, 0.140)`
(`MapEMWitness.prior_never_tips`).

**Generalised rounds: a check on any candidate.** Write `Q_m(m′) = Π_R Π_p P_{m′}(p|R)^{N_m(p)}` for the expected
complete-data fit of a candidate share vector `m′` at the posterior counts of a fed `m`, read through its exponential. A
damped, averaged, smoothed or partial round is a candidate share vector, and a theorem decides it: for every gated
closed share vector `m′` of the priced skeleton, `Q_m(m) ≤ Q_m(m′)` implies that the fit at `m′` is at least the fit at
`m` (`Skeleton.arm_emLikelihood_le_of_prod_rpow_le`), so a fit drop forces a `Q_m` drop
(`Skeleton.prod_rpow_lt_of_arm_emLikelihood_lt`); the plain round maximises `Q_m`
(`Skeleton.prod_rpow_le_prod_rpow_arm_emStep`), and a share mixture of it passing the check ascends
(`Skeleton.arm_emLikelihood_le_mix_of_prod_rpow_le`). Underneath is the expectation-maximisation inequality for any
proper subcritical candidate positive on the counted productions
(`Skeleton.sum_mul_log_sub_le_log_observationLikelihood_sub_of_pos`, in `Estimation/ShareEMFit`). Candidates are share
vectors, never rows: on either arm a proper law is the re-priced output of a gated closed share vector of the priced
skeleton exactly when it is subcritical, the share vector the chart reads off it being one
(`Skeleton.exists_isGatedClosedShare_cutIf_repricedOutput_eq_iff`). A **partial round** — the count ratios on a chosen
set `C` of counted rules, the current re-priced output elsewhere — lowers no rule's factor of `Q_m`, is a re-priced
output exactly when it is subcritical, and then does not lower the fit (`Skeleton.partial_round`; all in
`Estimation/GeneralizedEMRounds`). `Witness/GeneralizedEMWitness` shows both checks bite: a damped round
`(9/10)m + (1/10)m⁺` with a lower `Q_m` than its start, which the check rejects — share mixing is not row mixing
(`GeneralizedEMWitness.damped_round_fails_check`); and the splice of two subcritical laws, each of radius `√0.18`,
taking one rule's row from each, of radius `√1.62 ∈ (1.27, 1.28)`: not subcritical, and the drawn rows of no share
vector at any positive charge on either arm (`GeneralizedEMWitness.splice_not_subcritical`).

**The counting bridge.** When a law `ν` on the derivations of `G` is the derivation measure of a proper, strictly
positive, subcritical law `Q` of a second skeleton `H`, productive and preconditioned at its start, carried by an
injective forgetting, the expected count of a production of `G` under `ν` is a weighted sum of expected uses on `H` at
the share vector the chart reads off `Q`, one linear solve on `H` at any positive charge
(`Skeleton.expectedCountsUnder_eq_sum_drawnUses_of_injective`, in `Estimation/CountingBridgeForget`). Read at a
constrained grammar it is the E-step of expectation-maximisation in shares on sentences (see *Parsing by theorem* in
`DRAWING_LAYER.md`).

#### Split–merge training in shares

A **refinement** of `G` (start `s`) is a grammar `G′` (start `s′`) with a forgetting map: rules onto rules, each copy's
productions onto its rule's, references matched, `s′` the only copy of `s` (`GrammarCoarsening.Refinement`, in
`StructureChange/Refinement`); the rules over `R` are its *copies*. Forgetting relabels a derivation node by node; it is
onto and keeps the node count (`GrammarCoarsening.Refinement.forgetDerivation_surjective`,
`GrammarCoarsening.Refinement.nodeCount_forgetDerivation`). The *fibre observation* of an observation is its preimage;
fibre data keep the provenance weights (`GrammarCoarsening.Refinement.fiberData`). The annotation by values (one value
at the start) and a rule other than the start copied whole are refinements (`ReplicatingAnnotation.eraseRefinement`,
`Skeleton.duplicationRefinement`).

**Forgetting is exact when the copies agree.** The forgotten row at a copy sums the fine rows over the productions above
each production; the copies *agree* when all copies of a rule have the same forgotten row
(`GrammarCoarsening.Coarsening.forgetRows`, `GrammarCoarsening.Coarsening.AgreesAt`). Then the forgotten rows of a
proper subcritical fine law are proper and subcritical, and forgetting carries the fine law onto theirs, the fibre of
`τ` having mass `Π_{u∈τ} f(p_u|R_u)` (`GrammarCoarsening.Refinement.forgetRows_law`; for the re-priced output of a gated
closed share vector, either arm, `GrammarCoarsening.Refinement.forgetRows_repricedOutput_law`). At the charge carried
along forgetting, copies given the same row of shares agree: the annotation by values on either arm, a rule copied whole
on the full arm (`ReplicatingAnnotation.agreesAt_repricedOutput_of_row_eq`,
`Skeleton.agreesAt_duplicate_repricedOutput`, in `StructureChange/RefinementCarriedCharge`).

**A split loses no fit.** The *uniform refinement* of rows `Q` gives a production of a copy over `p` the mass
`Q(p|R)/k`, `k` the copy's productions over `p` (`GrammarCoarsening.Coarsening.spreadRows`): proper and subcritical with
`Q`, its copies agreeing, its forgotten rows `Q` (`GrammarCoarsening.Refinement.spreadRows_theory`). It names a target;
what is carried is a share vector. For a gated closed share vector `m` of an admissible `G`, at every admissible charge
of `G′` and either arm of each, exactly one gated closed share vector `m♯` of `G′` re-prices to the uniform refinement
of `m`'s output: the *refined shares* (a share vector when `m` is). The law at `m♯` gives every fibre observation the
mass `m`'s law gives the observation, so `m` is fed exactly when `m♯` is fed by the fibre data, with equal fits
(`GrammarCoarsening.Refinement.refinedShares_theory`, in `StructureChange/RefinementSplit`), and the best fit over the
share vectors of `G′` is never below that over `G` (`GrammarCoarsening.Refinement.sSup_arm_emLikelihood_le`). At the
carried charge the refined shares are `m_p·n_{R′}/(n_R·k)`, *the refined shares at the carried charge*
(`GrammarCoarsening.Coarsening.repricedOutput_tiedShareLift`, full arm; `ReplicatingAnnotation.tiedShareLift_theory`,
either arm, for the annotation by values).

**EM on the fibre data.** Fibre data are observation data of `G′`: every EM round on `G′` keeps or raises the fit on
them, and every iterate from the refined shares of a fed `m` has fit at least that of `m`
(`GrammarCoarsening.Refinement.le_arm_emLikelihood_emIterate`). For the annotation by values, EM from the refined
shares keeps the copies identical by symmetry (they start alike, and the fibre data cannot tell the values apart). The
caller breaks the symmetry, for instance with a share mixture of the refined shares and a share vector of `G′` that
treats the copies differently; the library proves the fit clauses either way.

**The merge back, measured.** For a gated closed share vector `m′` of `G′`, the forgotten law `μ` (its law pushed
forward along forgetting) is measured, never installed: a probability law of finite mean size whose expected uses are
the fibre totals of the fine ones (`GrammarCoarsening.Refinement.forgotten_theory`; for the posterior given fibre data,
`GrammarCoarsening.Refinement.forgottenPosterior_theory`). The *merge back* is the M-step of `G`'s priced skeleton at
`μ` (the share map at `μ`'s expected uses), base shares on the rules `μ` never visits (`Skeleton.mStep`,
`Skeleton.cutMStep`; `Skeleton.arm_mStep_theory`); that share vector is what is installed. It is the
closest pricing of `G` to `μ` in relative entropy (`GrammarCoarsening.Refinement.mergeBack_closest`, in
`Estimation/MergeBack`); exact when the copies the fine law visits agree, its law then `μ` and its fit on the data the
fine fit on the fibre data (`GrammarCoarsening.Refinement.mergeBack_exact`); and in general its divergence from `μ` is
at most the **spread of the copies**, the visits-weighted divergences of the visited copies' forgotten rows from the
merged row, zero exactly when the visited copies agree (`GrammarCoarsening.Refinement.mergeBack_spread`; an upper bound
only). A share mixture of the copies' rows of shares is a closed share vector, a share vector when `m′` is, and when
gated never closer to `μ` than the merge back (`GrammarCoarsening.Refinement.copyMixture_theory`).

`Witness/SplitMergeWitness`: copies that disagree forget to no pricing. On `s → ⟨A⟩⟨A⟩`, `A → a | a′` with `A` annotated
by two values (rows `(9/10, 1/10)`, `(1/10, 9/10)`, start row `(2/5, 1/10, 1/10, 2/5)`), forgetting gives `173/500` to
each derivation whose children agree and `77/500` to the others; every pricing of the skeleton draws the children
independently, and `173² ≠ 77²`. The merge back gives `A` the rows `(1/2, 1/2)`, at a divergence in `(0.075, 0.076)`
under the spread in `(0.73, 0.74)` (`SplitMergeWitness.split_merge_witness`).

### `StructureChange/`

```lean
-- StructureChange.UnionMixtureLaw — `G : ι → Skeleton _`, each admissible at a share vector;
-- positive start charges, mixture weights in the open simplex
theorem PricedGrammars.Skeleton.unionGraph_modelAverage_law [Nonempty ι]
    (γ m : ∀ i, (G i).ProdFun) (hadm : ∀ i, (G i).IsAdmissibleGrammar (s i) (γ i))
    (hm : ∀ i, (G i).IsShareVector (m i)) (γ₀ : ι → ℝ) (hγ₀ : ∀ i : ι, 0 < γ₀ i) (ν : ι → ℝ)
    (hν : ∀ i : ι, 0 < ν i) (hν1 : ∑ i, ν i = 1) :
    ∃ (hU : (unionGraph G s).IsProperLaw
        ((unionGraph G s).chart (unionProdFun G s γ γ₀) (modelAverageShares G s γ m γ₀ ν)))
      (hi : ∀ i, (G i).IsProperLaw ((G i).chart (γ i) (m i))),
      (unionGraph G s).derivationMeasure _ hU none =
        ∑ i, ENNReal.ofReal (ν i) •
          Measure.map (unionEmbed G s i) ((G i).derivationMeasure _ (hi i) (s i))

-- StructureChange.RecordedChange — a naming-invariant family; admissible at the family's charge. The round trip
-- `h` already returns the shares along `C.undo` (that is how `RoundTrip` is defined): the theorem says that if
-- the shares return, the solved charges and the pricing output return. It is not an undo theorem: the
-- contract's inverse is any function of the record whose value at the change's own record is isomorphic to `G`,
-- and each change is undone by its own skeleton operations (hub `PricedGrammars.StructureChange`)
theorem PricedGrammars.Skeleton.RecordedChange.roundTrip_pricing [DecidableEq V]
    [DecidableEq V''] (C : RecordedChange G s G' s' G'' s'' Rec SRec) {π' : SharePolicy G'}
    {π'' : SharePolicy G''} (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) {m : G.ProdFun}
    {γ' : G'.ProdFun} {γ'' : G''.ProdFun}
    (h : C.RoundTrip π' π'' ((𝓕.family V).charge G) m γ' γ'') :
    ∃ k'' : G''.ProdFun, … ∧
      (∀ (R : V) (p : G.Production R),
        k'' (C.undo.ruleEquiv R) (C.undo.productionEquiv R p) = m R p) ∧
      (∀ R : V, G''.chargedLfp ((𝓕.family V'').charge G'') k'' (C.undo.ruleEquiv R) =
        G.chargedLfp ((𝓕.family V).charge G) m R) ∧
      ∀ (R : V) (p : G.Production R),
        G''.chart ((𝓕.family V'').charge G'') k'' (C.undo.ruleEquiv R) (C.undo.productionEquiv R p) =
          G.chart ((𝓕.family V).charge G) m R p
```

The span form of a sentence and the pair-label kept set of a token checker, with their run lemmas, are in
`StructureChange/PairLabelSynchronizer` (see *The span form* in `DRAWING_LAYER.md`); what it prices, in
`StructureChange/SpanFormConditional` and `StructureChange/SpanFormConstituents`, on the general unique-run statements
of `StructureChange/UniqueRunConditional` and `StructureChange/UniqueRunDrawLaw`. Parsing by theorem
(`DRAWING_LAYER.md`) is in `StructureChange/SentenceParsing`, `StructureChange/PosteriorForest`,
`StructureChange/ForestTempering`, `StructureChange/ConstrainedCountingBridge`, `StructureChange/TemperedCounts` and
`StructureChange/BestParse` (the rounds they feed, `Estimation/AnnealedRound` and `Estimation/ViterbiRound`). The
subset construction is `StructureChange/AutomatonDeterminisation`; the rooted labelled copy identified with the state
synchroniser's skeleton, `StructureChange/LabeledCopyIdentification`; the window at the caller's own odds read back
from a table's live support, `StructureChange/WindowLiveSupport`. Refinements, fibres and the uniform refinement are
`StructureChange/Refinement`; forgetting a law whose copies agree, `StructureChange/RefinementForgetting`; the refined
shares and "a split loses no fit", `StructureChange/RefinementSplit`; copies given the same row of shares at the
carried charge, `StructureChange/RefinementCarriedCharge` (see *Split–merge training in shares* above).

### `Countable/`

A `CountableSkeleton` has rules of any type and at each rule a countable nonempty type of productions. Shares and vectors
on the rules are in `ℝ≥0∞`, a charge is a function to `ℝ≥0`, and a **solved charge** is any fixed point
of the charged operator finite and positive at every rule: there may be none, one or many
(`CountableSkeleton.IsSolvedCharge`). The signatures read under `{V : Type*}`, `G : CountableSkeleton V`,
`γ : ∀ R, G.Production R → ℝ≥0`, `m : ∀ R, G.Production R → ℝ≥0∞` and `y : V → ℝ≥0∞`. The *share scale* of the
shares at a rule is their sum there. A share profile is a strictly positive probability row at every rule: its share
scale is one, where the shares of a finite skeleton sum to `n_R`. It is exact when the harmonic part of its least fixed point is zero, and then,
on a productive skeleton with a charge floor, that fixed point is the expected charge of the law the profile prices.
These words are defined in `GLOSSARY.md`, under *Countable*.

```lean
-- Countable.SolvedChargeUniqueness — productive, unnormalised shares of share scale at most one at every rule, a
-- charge floor
theorem PricedGrammars.CountableSkeleton.isSolvedCharge_iff_eq_chargedLfp_of_hasChargeFloor (hG : G.Productive)
    (hm : G.IsUnnormalizedShares m) (hγ : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) :
    G.IsSolvedCharge γ m y ↔ y = G.chargedLfp γ m

-- Countable.GreatestFixedPoint — productive, a positive rule floor: a solved charge is unique exactly when the iterates
-- from `0` and from `⊤` have the same limit
theorem PricedGrammars.CountableSkeleton.existsUnique_isSolvedCharge_iff (hG : G.Productive)
    (hm : G.IsUnnormalizedShares m) (hRF : G.HasPositiveRuleFloor γ m) :
    (∃! x, G.IsSolvedCharge γ m x) ↔
      ∀ R, ⨆ n, (G.chargedPhiAtShares γ m)^[n] 0 R = ⨅ n, (G.chargedPhiAtShares γ m)^[n] ⊤ R

-- Countable.Chart — productive, a charge floor; from the exact share profiles onto the strictly positive laws whose
-- expected charge is finite at every rule
theorem PricedGrammars.CountableSkeleton.bijOn_chart (hG : G.Productive) (hfl : G.HasChargeFloor γ) :
    Set.BijOn (G.chart γ) {m | G.IsShareProfile m ∧ G.IsExactProfile γ m}
      (ProperLaw.rows '' G.lawsOfFiniteExpectedCharge γ)

-- Countable.FiniteSkeleton — a finite productive skeleton read as a countable one has the same solve
theorem PricedGrammars.Skeleton.chargedLfp_toCountableSkeleton (hprod : G.Productive)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) :
    (G.toCountableSkeleton).chargedLfp (G.toCountableCharge γ) (G.toCountableShares m) =
      fun R => ENNReal.ofReal (G.chargedLfp γ m R)
```

The hub `PricedGrammars/Countable.lean` is the map of the folder: with finitely many rules, the chart with harmonic
vectors, the bounded-charge profiles, and what is not treated.

### `Witness/`

```lean
-- Witness.ShareMixingWitness — a two-rule grammar at the unit charge: two subcritical priced laws whose
-- entrywise midpoint is supercritical; no share vector at any positive charge prices the midpoint
theorem PricedGrammars.ShareMixingWitness.mixing_witness :
    Matrix.realRadius (graph.meanMatrix (graph.chart graph.unitCharge sharesA)) = Real.sqrt 0.72 ∧
    Matrix.realRadius (graph.meanMatrix (graph.chart graph.unitCharge sharesB)) = Real.sqrt 0.72 ∧
    Matrix.realRadius (graph.meanMatrix (fun R p =>
        (graph.chart graph.unitCharge sharesA R p +
          graph.chart graph.unitCharge sharesB R p) / 2)) = 1.1 ∧ …
```

`Witness/SentenceParsingWitness` (`YieldAutomatonWitness.letter_posterior_theory`: two parses at the odds
`1/2 : 1/4`, posterior `2/3 : 1/3`) and `Witness/SpanFormWitness` (`SpanFormWitness.witness_theory`: the six copies
of the span grammar of `a a a` and the mark that keeps one of its two parses) illustrate parsing by theorem.
`Witness/MapEMWitness` (`MapEMWitness.uniform_not_prior`, `MapEMWitness.prior_never_tips`) and
`Witness/GeneralizedEMWitness` (`GeneralizedEMWitness.damped_round_fails_check`,
`GeneralizedEMWitness.splice_not_subcritical`) guard expectation-maximisation in shares (see the MAP and
generalised rounds under `Estimation/` above). `Witness/SplitMergeWitness`
(`SplitMergeWitness.arm_repricedMeasure_ne_forgotten`, `SplitMergeWitness.split_merge_witness`) shows copies that
disagree forgetting to no pricing, with the merge back's divergence and the spread of the copies measured.
`Witness/AnnealedRoundWitness` (`YieldAutomatonWitness.letter_tempered_theory`) tempers the two parses of `a` at
`θ = 2` (masses `4/5` and `1/5`) and names the best parse.

Each hub's `## Main results` carries more entry declarations with their hypotheses.

## Witnesses

A witness is a small grammar (a witness grammar) or object that settles one fact: that a theorem fails without one of
its hypotheses, that a bound is attained or approached, or that a case is inhabited. Its statements are theorems about
that grammar, at a stated charge, share vector or law, proved by exact computation — mathematics, not tests. Every
witness module carries the tag `witness` under `## Tags`, and its docstring states the fact it settles, most with a
pointer to the theorem it guards. Pure witnesses live in `Witness/`, whose modules only its hub
and the roll-up import from outside the folder, and nearly all
their file names end in `Witness` or `Witnesses` (`Witness/ExplicitWitnessForms` is one that does not); a witness that a
theorem module imports lives beside that theorem, and its file name need not say so (the tag, not the name, is the
filter). The general layer's witnesses are in `Classical/Counterexamples/`. To list them all:

```sh
grep -rlE '^(.*, )?witness(,|$)' --include='*.lean' PricedGrammars
```

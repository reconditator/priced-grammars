# The derivation law: the branching-process layer (`DerivationLaw/BranchingProcess/`)

The probabilistic semantics of a row assignment (any proper table of production probabilities, in practice the pricing
output, the rows of a cut pricing read on the full grammar, or the rows a draw law is read from): when the assignment
is subcritical, the complete derivations carry a genuine probability law, and the expected census of generation `k`
against it is the `k`-th power of the mean matrix. The layer is the first subfolder of `DerivationLaw/`; the hub
`PricedGrammars/DerivationLaw.lean` lists all of its modules in reading order. Its declarations live in the namespace
`PricedGrammars.DerivationLaw` (names below are relative to it unless written in full), with the readings at a row
assignment or a priced grammar in `PricedGrammars.Skeleton`. Module paths are relative to `PricedGrammars/`.

This page is about finite skeletons. On a countable skeleton the law of the derivation tree of a proper law is built
as a marked branching process in `Countable/DerivationTreeLaw`.

## The core modules

* `DerivationLaw/BranchingProcess/Census` — `ProperLaw` (an offspring law at every rule), `Census`, `countAt`,
  `lawMeanMatrix`, the expected multiplicity
* `DerivationLaw/BranchingProcess/RealTransfer` — `prodProb`, `ofAssignment` — the offspring law of any nonnegative
  normalised real assignment; **`meanMatrix_ofAssignment`** (its real mean matrix is `Skeleton.meanMatrix` of
  the assignment), **`lawMeanMatrix_eq_map`** (the `ℝ≥0∞` mean matrix is the image of an `ℝ≥0` one)
* `DerivationLaw/BranchingProcess/Derivation` — `derivCensus` — the generation census of a
  `Skeleton.Derivation`
* `DerivationLaw/BranchingProcess/DerivationMass` — `derivMass`, `mass`; **`mass_recursion`** (the
  branching fixed-point equation for the total mass)
* `DerivationLaw/BranchingProcess/Extinction` — `IsSubcritical`, `height`, `truncMass`; **`mass_eq_one`**
  (almost-sure termination of a subcritical law) and **`derivPMF`** (the law, `derivPMF_apply`)
* `DerivationLaw/BranchingProcess/DerivationMoment` — `tsum_weight_step` (the shared induction), `tsum_weight_pair` (two
  distinct children factor); **`derivMoment_eq`** (census moment), **`depthStat_eq`** (reward moment);
  **`expect_derivTotalCensus`**, **`expect_derivSize`**, **`expect_derivVisits`**, **`expect_derivTotalStat`**
  (totals over all generations)
* `DerivationLaw/BranchingProcess/NeumannVisits` — `tsum_mulVec_ofReal` (an `ℝ≥0∞` Neumann total from a real one);
  **`expect_derivVisits_ofReal`**
* `DerivationLaw/BranchingProcess/Tail` — `nodeCount`, `mgf` (`E[z^{|τ|}]`), `mgfAt`, `IsTiltSupersolution`;
  **`mgf_le`** / **`mgf_ne_top`** (subinvariance, probabilistically), **`mgf_one`** (`z = 1` gives the total mass)
* `DerivationLaw/BranchingProcess/SubcriticalExpectedSize` — **`spectralRadius_lt_one_iff_tsum_ne_top`** — a proper
  assignment is subcritical exactly when the expected size is finite at every rule
* `DerivationLaw/BranchingProcess/Fringe` — `derivFringeAt`, `derivFringeTotal`; **`expect_derivFringeTotal`** — the
  expected total of a subtree statistic over the `S`-nodes is `v_R(S) · E_S[χ]`
* `DerivationLaw/BranchingProcess/Corpus` — countability of the derivation type (**`instCountableDerivation`**, via
  `height_le_finite`) and the discrete σ-algebra; `derivProductionCount`,
  **`expect_derivProductionCount`**; `Reaches` and **`expect_derivVisits_ne_zero_of_reaches`**
* `DerivationLaw/BranchingProcess/GradedStrata` — `gradedSum` (the total `β`-power mass of the derivations of total
  progeny `n`), `gradedPressure` (its exponential growth rate, **`gradedPressure_eq_limsup`**),
  **`gradedSum_one_le_mass`**; the one-rule witness `unitAcyclic` with its unique derivation and only law
  (**`unitAcyclic_mgf`**)
* `DerivationLaw/BranchingProcess/Acyclic` — `Skeleton.RankDecreasing`, `Skeleton.IsAcyclic`,
  `Skeleton.sizeBound`; **`nodeCount_le_sizeBound`** — on an acyclic skeleton every complete derivation has
  boundedly many nodes
* `DerivationLaw/BranchingProcess/PricedLaw` — the readings at a row assignment and a priced grammar:
  `Skeleton.rowsLaw` (with **`Skeleton.rowsLaw_eq_ofAssignment`**), the measure
  `Skeleton.derivationMeasure`, `Skeleton.PricedGrammar.law`, the likelihood
  `Skeleton.Derivation.prob` and the use and visit counts of a derivation
* `DerivationLaw/BranchingProcess/OffspringMeasureDecomposition` — **`Skeleton.derivationMeasure_eq_sum_map`** —
  the law splits at the root into independent offspring
* `DerivationLaw/BranchingProcess/SiblingIndependenceMasses` —
  **`Skeleton.map_selectedOffspring_cond_of_singleton_eq_prob`** — given that a node applies a production, its
  offspring is distributed as the product of the laws at its references, each given that its derivation finishes, so
  siblings are independent; at every proper law, subcritical or not

The general-purpose tools the layer stands on are in `Classical/`: the `ℝ≥0∞`-valued expectation `PMF.expect`
with `PMF.expect_add`, `PMF.expect_const`, `PMF.expect_pure` (`Classical/Probability/Expectation`); the
factorisation of a tsum over a finite dependent product, `ENNReal.tsum_pi_prod` with
`ENNReal.tsum_pi_prod_graded` and `ENNReal.tsum_pi_prod_le` (`Classical/Topology/PiTsum`); and the `PMF`
integration bridge `PMF.lintegral_toMeasure`, `PMF.integrable_toReal`, `PMF.integral_toReal`
(`Classical/Probability/PMFIntegral`).

## The statements, at increasing strength

Cite whichever is actually needed: the weaker ones carry fewer hypotheses.

**Per generation.** `derivMoment_eq`: for any `ProperLaw` satisfying `IsSubcritical`, the expected
generation-`k` census of type `S` in the derivation from `R` is `(Mᵏ)(R,S)`; `depthStat_eq` is the same for a
per-production reward. Against the derivation law of proper rows `Q` whose mean matrix has spectral radius below
one, `Skeleton.lintegral_derivCensus_eq_ofReal` (`DerivationLaw/Moments/GenerationCensusMean`) reads the same
expectation as `ENNReal.ofReal` of the real entry `(M_Qᵏ)(R,S)`, so it is finite.

**Summed over all generations.** These are the totals a reader most often needs, each an identity in `ℝ≥0∞`
under `IsSubcritical L`:

1. `expect_derivTotalCensus` — against an arbitrary vector `y` on the rules, the expected total census is
   `Σ_k (Mᵏ·y)(R)`.
2. `expect_derivSize` — the expected number of expansions is `Σ_k (Mᵏ·u)(R)`, `u` the constant vector one.
3. `expect_derivVisits` — the expected number of type-`T` nodes in the derivation from `s`, across all
   generations, is the visitation count `v_s(T) = Σ_k (Mᵏ)(s,T)`; `expect_derivVisits_ofReal` reads it as
   `ENNReal.ofReal x` when the real Neumann series converges to `x`.
4. `expect_derivTotalStat` — the expected accumulated per-production reward is `Σ_k (Mᵏ·r̄)(R)`, `r̄` the mean
   reward at a rule.

Readings (2)–(4) are different functionals of the same random tree: size sums
over the nodes at each depth, visitation fixes a rule and sums over depth, and the reward scores each
expansion by its production. Size and visitation are instances of (1) (`y` the constant vector one,
`y = Pi.single T 1`), and (2) is (3) summed over the rules `T`; the reward
reading is a statement of its own, since a per-production reward is not a function of the
census, though its mean is the value of (1) at `y = r̄`.

**Subcriticality as finite size.** `spectralRadius_lt_one_iff_tsum_ne_top` turns the spectral condition into
finiteness of the expected size (the generation series) and back; that the spectral condition gives `IsSubcritical`,
for any proper law, is `SubcriticalCertificate.isSubcritical_of_spectralRadius_lt_one` in
`ChargedOperator/SubcriticalCertificate`.

The identification of the fixed point of a priced grammar with an expectation over its derivations is made
outside this layer, in `DerivationLaw/Moments/PricedAccumulatedCharge` and
`DerivationLaw/Moments/PricedStatisticMean`, and at the unit charge in
`DerivationLaw/Moments/UnitChargeExpectedSize`. The strong law for one corpus statistic of finite mean,
`tendsto_derivStat_ae`, is in `Estimation/CorpusCounts`.

## Second moments

The second moments are built on this layer in `DerivationLaw/Moments/`. `derivAccum r w` is the total reward
collected along a derivation (`X_R`), defined by structural recursion on the tree rather than as a sum over
generations, so it can be squared (`DerivationLaw/Moments/Variance`, with `firstMoment` and `secondMoment`).
`firstMoment_recursion` proves the affine system `m = r̄ + M·m` that `Skeleton.meanVector_eq`
(`ChargedOperator/Moments`) solves algebraically; `derivVar_eq_varSource_add_sum`
(`DerivationLaw/Moments/VarianceReal`, source `Skeleton.varSource`) and
`derivCov_eq_covSource_add_sum` (`DerivationLaw/Moments/Covariance`, source `Skeleton.covSource`) give
the affine systems of the variance and the covariance.

The cross terms of a second moment are where independence of distinct subtrees enters, and that is
`tsum_weight_pair` in `DerivationLaw/BranchingProcess/DerivationMoment`: for two distinct children of a node, the
weighted offspring sum factors into the two single-child expectations. It is the two-coordinate analogue of
`tsum_weight_step`, and it makes `E[X²]` reachable against `derivPMF` with no new probability space: the law on
trees already carries everything.

## The generating function

`mgf L z R = E[z^{|τ|}]` is the generating function of the total progeny, the sum
`∑' w, derivMass L w * z ^ nodeCount w`. Its finite-depth truncations `mgfAt` satisfy the tilted recursion
(`mgfAt_succ`). `mgf_le` says that any supersolution of the tilted system (`IsTiltSupersolution`) dominates `mgf`, so a
finite supersolution makes the generating function finite (`mgf_ne_top`). At `z = 1`, `mgf_one` identifies it with the
total mass, which is `1` under subcriticality (`mass_eq_one`).

## Offspring laws from assignments

`ofAssignment P hP hnorm` turns any nonnegative, normalised real assignment of probabilities to productions
into a `ProperLaw`, with `meanMatrix_ofAssignment` identifying its mean matrix as `G.meanMatrix P`. The rows of
a priced grammar enter this way: `Skeleton.rowsLaw_eq_ofAssignment`.

## One induction, two moments

`derivMoment` (count by type) and `depthStat` (sum a per-production reward) are different functionals but
share their entire induction step. That step is `tsum_weight_step`, stated for an arbitrary pair of
depth-adjacent functionals `φ`, `ψ` related by "`ψ` at a node is the sum of `φ` over the offspring". Both moments
instantiate it; only their base cases differ.

## The spine: a unit of charge traced to its root

The size-biased reading of the branching process is built on this layer in `DerivationLaw/Visitation/`, biased by
the charge. A *marked derivation* is a derivation from `s` with one marked node `u` (`Skeleton.MarkedDerivation`, in
`DerivationLaw/Visitation/MarkedDerivation`, a countable type with the discrete σ-algebra); the *charge-pointed
measure* gives it the mass `P(τ)·γ(p_u)`, the derivation's probability times the charge of the production at the
mark (`Skeleton.chargePointedMeasure`, in `DerivationLaw/Visitation/ChargePointedMeasure`). Its masses are lower
integrals of sums over the nodes, so the fringe and accumulated-reward identities of the layer compute them
(`DerivationNodes.Node.tsum_ite_rule_eq_derivFringeTotal`, `Skeleton.PricedGrammar.lintegral_tsum_node_ite_rule`, in
`DerivationLaw/Visitation/ChargePointedSpine`).

**The spine reading of the chart.** At every priced grammar, that is, at a positive charge and a share vector with
their solved charge (which exists exactly on a productive skeleton), the charge-pointed masses add up to the expected
charge `Γ̄(s)` (`Skeleton.PricedGrammar.lintegral_tsum_node_charge`), and the root applies `p` with mass
`P(p|s)·Γ̄(p) = m_p·Γ̄(s)/n_s`, a share `m_p/n_s` of the total (`Skeleton.PricedGrammar.rootApplies_chargePointed`): the
pricing formula read backwards says that the share vector is the root's choice of a unit of charge. The shares are the
equal shares exactly when every production of every rule `R` holds the root mass `Γ̄(R)/n_R`, and then `Γ̄(R)` is the
harmonic mean `n_R/Σ_p Γ̄(p)⁻¹` (`Skeleton.PricedGrammar.equalShares_iff_rootApplies`). Reading the marked node from the
root gives the *spine*, the chain on rules with kernel `K(R, S) = M(R, S)·Γ̄(S)/Γ̄(R)` and killing `d(R)/Γ̄(R)`, `d(R)`
the mean charge of a production at `R` (`Skeleton.PricedGrammar.spineKernel`, `Skeleton.PricedGrammar.spineKilling`,
`Skeleton.PricedGrammar.spineKernel_spec`): its Green function is `Σ_k K^k(s, R) = v_s(R)·Γ̄(R)/Γ̄(s)`, the Neumann
series of the mean matrix transformed by `Γ̄` (`Skeleton.PricedGrammar.spine_occupation`), and its stopping law is
`v_s(R)·d(R)/Γ̄(s)` on rules and `t_s(p)·γ(p)/Γ̄(s)` on productions, `t_s(p)` the expected uses of `p`
(`Skeleton.PricedGrammar.spine_stopping`).

**The spinal decomposition.** Normalised by `Γ̄(s)`, the charge-pointed measure is the charge-pointed law
(`Skeleton.PricedGrammar.chargePointedLaw`), a probability law. Each marked derivation splits along the path from
the root to the mark into the productions and references on the path, the complete derivations at the references off
it, and the derivation hanging from the mark; the split is a measurable bijection (`Skeleton.markedSplitMeasurableEquiv`,
`DerivationNodes.Node.glue_spineSplit`). Read through it, at every priced grammar, the charge-pointed law is a run of
the spine: at a
node of rule `R` it applies `p` with probability `m_p/n_R`, then stops with probability `γ(p)/Γ̄(p)` or moves to a
reference to rule `S` with probability `Γ̄(S)/Γ̄(p)` per reference, and given the path the derivations off it and at the
mark's references are independent, each with the derivation law of the pricing output from its rule
(`Skeleton.PricedGrammar.map_chargePointedLaw_stop`, `Skeleton.PricedGrammar.map_chargePointedLaw_step`,
`Skeleton.PricedGrammar.map_chargePointedLaw_path`, in `DerivationLaw/Visitation/SpinalDecomposition`). The mark is
the chain's stopping node (`Skeleton.PricedGrammar.chargePointedLaw_markStopping`), its depth the chain's lifetime,
with mean `Σ_R v_s(R)·Γ̄(R)/Γ̄(s) − 1` (`Skeleton.PricedGrammar.lintegral_depth_chargePointedLaw`), and the rules
along the path the chain's trajectory (`Skeleton.PricedGrammar.chargePointedLaw_trajectory`). The many-to-one
identity: for every statistic `F ≥ 0` of a marked derivation, `𝔼[Σ_u γ(p_u)·F(τ, u)] = Γ̄(s)·𝔼[F]`, the right mean
under the charge-pointed law (`Skeleton.PricedGrammar.manyToOne_chargePointedLaw`). The charge-pointed law is a
measurement of the pricing output: nothing is drawn from it or installed. On `s → e | ⟨A⟩`, `A → a` at the unit
charge and equal shares the spine occupies `A` with expectation `1/4` and stops there with probability `1/4`, but
occupies `s` with expectation `1` and stops there with probability `3/4` (`PointedNodeWitness.spine_witness`, in
`Witness/ChargePointedSpineWitness`).

## Modeling notes

**A mass function rather than a pushforward.** The common route to a law on random trees in a proof assistant
measures a path space and pushes forward, which suits coinductive trees. `Skeleton.Derivation` is
inductive, so almost-sure finiteness cannot be avoided, only relocated: to total mass one here, to totality of
a decoder in a pushforward, to losslessness in a fixpoint semantics. The mass-function shape puts it in the
most tractable place, because `PMF α` is `{f // HasSum f 1}`: no `MeasurableSpace` and no topology are needed
to define the law. Where measure theory is wanted (the strong law, the derivation measure),
`DerivationLaw/BranchingProcess/Corpus` proves the derivation type countable (`instCountableDerivation`) and
equips it with the discrete σ-algebra.

**Namespaces.** The layer lives in `PricedGrammars.DerivationLaw`, with the readings at row
assignments and priced grammars in `PricedGrammars.Skeleton`; its general-purpose tools are in
mathlib's `PMF` and `ENNReal` namespaces, in `Classical/`.

## Scope of this layer

**No differentiation here.** The modules of `DerivationLaw/BranchingProcess/` state no differentiability result, so
nothing of the form `d/dz ln (mgf ...)` is available in this layer. Derivatives are taken elsewhere: for series
indexed by sizes in `Classical/Combinatorics/SizeSeriesCalculus`, for monomial systems along a curve in
`Classical/Calculus/RowFunctionals`, and for the solve and the chart in `Pricing/ChargedSolveAnalytic`.

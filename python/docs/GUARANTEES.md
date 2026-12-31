# The guarantees

What the software of the book *Stochastic Context-Free Grammars and the Harmonic Mean* keeps,
one guarantee per number, each resting on the statements cited beside it. The page is generated from the book's sources (not regenerable from this repository).
It names the book's material by its Parts (Part I, Part II, …) and its statements by their registry keys, the keys
this package cites (I.17; with a `D` for a definition, I.D4, and an `M` for a supporting theorem, IX.M170);
`docs/BOOK_LABELS.tsv` gives the number and the volume the book prints each one under. A symbol that an entry does
not explain is defined in the statement cited beside it. *Either arm* means a pricing of the whole grammar or a cut
pricing (solved on the skeleton without the references that leave a rule's strongly connected component); *the
extension* is the charge families whose charge on a component reads the pricing below it, and its reference
instance is the Diversity charge.

The package has a test file `tests/guarantees/test_gNN_*.py` for each of G1–G105, G109, G117, G121, G126, G130, G132–G135 (a range passes over numbers
that name no guarantee). Each quotes, word for word, the passages that it checks. An elision `…` in a quote stands for a passage
that the file does not check, and the file's docstring says which and why; a universal claim ("at every base",
"every share vector") is checked on instances, many of them seeded and random, and proved in the Lean library. A
passage no file quotes is not checked by this package under that guarantee. The other guarantees, most of the ones for
countable grammars among them, are stated by the book and not implemented by this package.

## The guarantees, G1–G137

Each for every admissible grammar (a finite skeleton) at the general charge unless the line says otherwise. Guarantee numbers are permanent labels: a number once used is never reassigned, and a number this list skips names no guarantee.

**Pricing and solving**
- **G1.** The charged operator at any share vector has exactly one nonnegative fixed point; it is strictly positive
  and every fair iteration from any nonnegative start converges to it; off the productive set the iteration from zero
  diverges, and the stopping rule at any tolerance in `(0, γ_min)` never falsely stops. The gate computes stage by
  stage, in one pass that reads each reference at most once,
  the productive rules, the productive depth of each and a witness production for each; on a productive skeleton
  the recursion along those witness productions evaluates the structural bound, finite and positive at every charge
  and unnormalised shares, at most the largest charge times its value at the unit charge, and multiplied by `λ` when
  the charge is multiplied by `λ > 0` (I.2).
- **G2.** The pricing output is proper, strictly positive and subcritical.
- **G3.** The solved charge `Γ̄` is the expected charge of a derivation under the pricing output, and visitation is the
  Neumann series of its mean matrix; for a cut pricing drawn on the full grammar, `Γ̄` is the expectation over the piece
  inside each component, and the full-grammar expectation is read through the re-chart. Visitation is one object at
  every proper law, read at its true value (infinite included); where a derivation finishes with probability one,
  expected uses are visits times the row and the expectation of every nonnegative additive path statistic is visits
  times the row expectations, and at a subcritical law the same holds for every signed statistic. The visitation and the
  additive contract are enclosed from any solver bracket (II.44): a subsolution and a supersolution give row bounds read
  from charge, shares and bracket and never installed; the spectral radius is at most the upper rows' and the
  visitation at least the lower rows', and, where a checkable vector puts the upper rows' mean matrix below one, at
  most the upper rows' (and affine checks bound the visitation from either side); every visit-weighted row functional
  is enclosed from enclosures of its rows; a narrower bracket gives narrower row and visitation bounds, and they close
  on the true values as the bracket closes. The instances are every statistic's mean, entropy, the divergence to a
  second pricing in both directions (as the reference where the bracket's lower end is positive), the cross expected
  charges, pointing, and the variance and covariance, at a pricing and at the drawn rows of a cut pricing.
  Charge-pointing is the spine (II.51, II.52): at every priced grammar and start `s`, a derivation with one node
  marked, given its probability times the marked node's charge, has total mass `Γ̄(s)`; those whose marked node
  applies `p` have mass the expected uses of `p` times `γ(p)`, those whose marked node is labelled `R` the expected
  visits to `R` times its charge per node, and under the normalised mass the root applies `p` with probability
  `m_p/n_s`: the share vector is the root choice of a unit of charge drawn from the derivation's accumulated charge,
  and it is the equal shares exactly when every production holds an equal part of its rule's charge-pointed mass.
  Under that charge-pointed law, a measurement formed and installed nowhere, the path from the root to the mark is the
  spine — the killed chain on rules that applies `p` with probability `m_p/n_R`, stops with probability `γ(p)/Γ̄(p)`
  and otherwise moves to each reference of rule `S` with probability `Γ̄(S)/Γ̄(p)`, killed at every rule with
  probability at least `γ_min/max_R Γ̄(R)` — and, given the path, the derivations at the other references are
  independent, each with the pricing output's derivation law; the chain's Green function from `s` is `v_s(R)Γ̄(R)/Γ̄(s)`, its
  stopping law is the law of the mark, the depth of the mark is its lifetime, with mean `Σ_R v_s(R)Γ̄(R)/Γ̄(s) − 1`,
  and for every nonnegative statistic `F` of a marked derivation `𝔼[Σ_u γ(p_u)F(τ, u)] = Γ̄(s)·𝔼[F]` under the
  charge-pointed law. At a strictly positive proper law `Q` and a share scale `𝔰` above its spectral radius, the
  read-off's share `m′_p/n_R` is a root choice, read and never installed (II.57): where the spectral radius is at most
  one, a derivation with one node marked, given its probability times the marked node's charge times `𝔰^{−depth}`, has
  total mass `𝔰` times the discounted expected charge, and under the normalised mass the root applies `p` with
  probability `m′_p/n_R`; at every such law and `𝔰` above one it is the probability that the root of a charge-pointed
  derivation of the grammar thinned to retention `1/𝔰` applies a production over `p`; as `𝔰` grows it tends to the
  charge paid at the root, `Q(p|R)γ(p)/d^γ_Q(R)` with `d^γ_Q(R) = Σ_p Q(p|R)γ(p)` the charge per node of `Q`, and as
  `𝔰` falls to the spectral radius, at a rule of a cyclic component of that spectral radius, to the size-biased
  production law.
- **G4.** Canonicity: the equal-share pricing — the charge-balanced pricing — is the unique proper subcritical
  law under which every production of every rule carries an equal share of the rule's solved charge (at the
  unit charge, size-balanced: each production contributes equally to the expected derivation size); each rule's solved
  charge is the Itakura–Saito centroid of the solved charges through its productions, weighted by the shares. Why this
  mean and no other: every fixed point of every mean shape is coherent (every rung below zero has one, and a rung at
  or above zero can have none: stated witness, I.17(h)), but only the reciprocal makes each production's
  share-weighted contribution equal, is the one monotone mean shape under the `n·min` bound, and is the one rung whose
  operator is monotone and bounded — the harmonic mean is forced, not chosen (I.17). At every charge a rule's solved
  charge lies between its bottleneck charge (the least possible dearest step of a derivation) and a factor of the
  skeleton and the shares times it, so at steep charges the pricing avoids the dearest single step where the
  maximum-entropy law avoids the dearest total (II.60).
- **G5.** Rescaling the charge by `c > 0` rescales `Γ̄` and every solver iterate by `c` (tolerances alike) and leaves
  the pricing output, the mean matrix and the chart unchanged; every positive charge can be written as a step charge up
  to scale (one family's accounting among those a caller may bring).
- **G6.** Charge ceiling: at every fixed share vector, over all positive charges, the spectral radius of the pricing
  of a productive skeleton is bounded by a constant of the skeleton and the shares strictly below one. Charges alone
  cannot approach criticality.
- **G7.** Every share vector prices to a proper, strictly positive, subcritical grammar with `Γ̄` its solved charge,
  which is its expected charge.
- **G8.** The chart is a bijection from share vectors onto the proper, strictly positive, subcritical laws, with the
  explicit read-off of I.D12 and equal shares at the pricing.
- **G9.** A mask whose preconditioned surviving support is productive keeps G1–G8 on it; keeping the original production
  count instead (when the restriction is productive), at any share vector, over-reports the expected charge of its law
  exactly at the rules that can reach a masked production. A closed share vector prices as the mask of its support (the
  charged operators agree): along unnormalised shares tending to it, where the support is productive the solved charges
  and the pricing outputs converge to the mask's, extended by zero, so both extend continuously, and even
  real-analytically, to every closed share vector with productive support, and where it is not productive the largest
  solved charge diverges (I.24). On a productive grammar these closed share vectors are exactly the wall points (I.D28,
  I.57(f)), and VI.36–VI.38 read the pricing at them.
- **G10.** Fair iteration converges at the global linear rate `1 − υ_min` (III.D8; warm starts included); Newton and policy
  iteration from any supersolution converge to `Γ̄` with their rate and one-bit-per-iteration bounds; the Newton step from
  below climbs to `Γ̄` from every subsolution, from a positive one with the largest error seen from the state at least
  halved at each step, and closes a bracket with the iteration from above (III.25); the supersolution
  certificate bounds `Γ̄`; no certificate of bounded depth can certify the one-bit bound on every admissible grammar;
  the stopping rule with tolerance in `(0, γ_min)` is sound; a Newton step from any trial state with `ρ(D_x) < 1` gives
  a supersolution. At the fixed point the solver Jacobian `J` has `ρ(J) ≤ 1 − γ_min/Γ̄_max`, `Γ̄_max` the largest solved
  charge (III.2) and is bounded entrywise through the mean matrix, `J(R,S)(γ_min + Γ̄(S)) ≤ Γ̄(R)M(R,S)`, so `ρ(J) ≤
  (Γ̄_max/(γ_min + Γ̄_max))ρ(M)`, a constant that cannot be improved (a stated witness, at `Γ̄_max/γ_min` arbitrarily
  large; III.3). A Newton step from a supersolution with an inner solve of defect `v` lands exactly `(I − D_x)^{-1}v`
  from the exact step, stays a supersolution when `v ≥ 0`, and keeps its bit, or its quadratic bound within a factor
  two, under stated bounds on `v` (III.12). A solve by layers keeps the rate on each layer (on a component system with
  the effective charge's modulus); values priced in from the layers below to a relative accuracy `ε < 1` keep the
  layer's fixed point within the same relative accuracy, with no spectral condition, the factors multiplying along a
  chain of layers; the certificates apply layer by layer; and a layer's charge supplied to a relative accuracy `ε < 1`
  together with such values keeps its fixed point within the same factors (III.18).
- **G11.** The bottom-up component solve through the condensation equals the global solve.
- **G85.** Monotonicity in a production's charge: make one production cheaper, every other charge and every share
  held, and re-solve; the production is then drawn strictly more often from its rule and every other production of
  that rule strictly less (a rule with one production draws it always, before and after), at every admissible grammar,
  every positive charge and every share vector, with no side condition on the shape of recursion, on how often the
  production references its own rule, or on the size of the change. Every solved charge falls or stays: it falls
  exactly at the rules from which the production's rule can be reached, and falls proportionally most at that rule
  itself. A re-charge of several productions at once is read by self-compensation (I.36): for any two charges, within
  every rule the probabilities move inversely to the growth factors of the solved charges through the productions, the
  rule's own growth factor is the harmonic mean of its productions' weighted by their probabilities under the first
  charge, a production whose solved charge through it grew less than its rule's gains and one that grew more loses,
  growth is bounded by the charge ratios reached and is one where nothing re-charged is reachable — so raising the
  charge of a lower component lowers the probability of the productions upstairs whose solved charge grows most with
  it, at every rule some production of which leans on no production whose charge rose (I.36(f)). Every
  probability of a rule changes, up or down, by a factor of at most the ratio of the greatest to the least charge
  ratio reached (I.61). The same for a share
  (I.39): transfer share from one production of a rule to another, every charge and every other share held, and
  re-solve; the receiver is drawn strictly more often and the giver strictly less; every solved charge moves one way —
  down when the receiver was the cheaper of the two, up when it was the dearer, exactly at the rules from which the
  rule can be reached and proportionally most at that rule — the other rows follow by self-compensation with no edit,
  and the two productions keep the order of their solved charges through them along the whole transfer. Change any
  number of shares of one rule: every solved charge again moves one way, against the sign of the sum of the changes,
  each divided by the solved charge through its production (I.39(f)). Between two positive unnormalised shares of equal
  totals, at most the production count at every rule, the solved charge of a rule changes by at most a factor,
  the product over the rules it reaches of the spreads of the two rows of shares, the greatest over the least ratio of
  their shares, and no smaller multiple of that product serves in general (I.64). Where every rule
  chooses its row from its own nonempty compact set of rows of positive shares, some choice is cheapest at every rule at
  once and some choice is dearest (I.65). At fixed shares the solved charge is concave and
  homogeneous in the charge, so one adjoint solve bounds it at every re-charge (I.48).

**Measurement**
- **G12.** Every moment of accumulated charge is finite; mean, variance and covariance solve one linear system in
  visitation; the variance is a visit-weighted sum of row variances, each the solved charge times its gap to the
  share-weighted arithmetic mean of the solved charges through the productions, zero only when the solved charges
  through the rule's productions are equal. Every cumulant of order `k ≥ 2` of a statistic solves one nonsingular
  linear system `(I − M)cum_k = b_k`, its source read from the rows' joint moments; for the accumulated charge the
  sources of orders two and three are share gaps, zero at rules whose solved charges through the productions are
  equal, and no source of order four or more is one (stated witnesses); against
  every left Perron vector `u^pf` of `M`, `(1 − ρ(M))⟨u^pf, cum_k⟩ = ⟨u^pf, b_k⟩` at every order, so for the
  accumulated charge `⟨u^pf, σ²⟩⟨u^pf, d⟩ = ⟨u^pf, b_2⟩⟨u^pf, Γ̄⟩` (II.7).
- **G13.** Derivation entropy is the visit-weighted sum of row entropies, with the row entropy in the pricing form of
  II.D6; diversity is its exponential; the powered system is finite at every order `≥ 1`; the Rényi entropies of a row
  are power means of the solved charges through its productions, so the comparisons between the orders are the power-mean inequalities; the
  pressure of the counting sequence (the number of derivations of each size) is the derivation law's thermodynamic
  formalism — the sequence's growth rate at order zero, minus its slope at order one,
  where it has one, the surprisal per node of a large derivation (at a corner the surprisal per node lies between
  minus the two one-sided slopes), the collision probability at order two, the discovery exponent its root where the
  counting sequence grows, its tangent intercept minus the Legendre transform at the conjugate slope — and, where a cyclic
  component is reachable and the pressure is differentiable at order one, equipartition of the surprisal per node
  along the sizes of an occupied residue class; the pressure at a rule with infinitely many derivations is the
  maximum, over the flow tables, of a flow value (II.61).
- **G14.** The expected number of coinciding pairs among `N` independent draws is exactly `N(N−1)/2` times the collision
  probability, at every `N`; repeats never exceed collisions in every batch. For the laws of two pricings on one
  skeleton the cross collision system has a least solution in `[0, 1]` at every rule, its value at the start is the
  probability that independent draws of the two laws coincide, and its tangent there has spectral radius below one
  whenever both laws are proper and subcritical (II.45).
- **G15.** The number of distinct derivations among the first `N` draws of a priced grammar grows with the discovery
  exponent (the root of the pressure of the counting sequence), with no hypothesis beyond admissibility: the growth law of the
  counting sequence holds at every priced grammar, and with it the sequence's regularity, in the form Part II defines,
  at every priced grammar whose counting sequence
  grows (`b > 0` with a cyclic component reachable; where none does, the exponent is zero and discovery is
  polylogarithmic); the certificate of Part II is tight at every priced grammar. At every priced grammar whose
  counting sequence grows, the discovery exponent is at least `h_−/(h_− + r)`, with `𝒫` that pressure and `r = −𝒫(1)` and `h_−` the
  left tangent intercept of the pressure at order one, which is nonnegative; along any family of priced grammars with `r
  → 0` and `h_−` bounded away from zero it tends to one, and the uniform bound cannot be dropped (a stated witness)
  (II.20). The same objects are read at proper laws (II.59): at a strictly positive critical law the pressure vanishes
  at order one, the discovery exponent is one and the pressure is at least a positive multiple of `1 − β` on `[0, 1]`,
  so the left tangent intercept `h_−` is positive; the size tilt of a strictly positive law at `x` below its radius of
  convergence, or at the radius where the size series is finite there, adds `β ln x` to the pressure and keeps `h_−`; a
  safe law with infinitely many derivations whose size series is finite at its radius has `h_−` positive, and where its
  counting sequence grows the discovery exponent is at least `h_−/(h_− + r)` (II.20(b)); where that series is infinite at the
  radius `h_−` can be zero (a stated witness, every component linear); and a law that finishes with probability strictly
  between zero and one has the pressure, discovery exponent and tangent intercepts of its law conditioned on finishing.
  The largest of `N` derivations drawn at a safe law from a start that reaches a cyclic component is `(1/r + o(1)) ln N`
  nodes almost surely; from a rule of critical height `k ≥ 1`, among derivations conditioned on finishing, it is of order
  `N^{2^k}`, with a Fréchet limit whose constant is read from the critical classes, and `k = 1` where no critical class
  reaches another (II.100). From the same rule, among the same draws, for one constant `C > 0` read from the critical
  classes, the number of distinct derivations is `~ C N/(ln N)^{2^{−k}}`, the chance that the next draw is new is
  `~ C/(ln N)^{2^{−k}}`, and the number of distinct words is of the order of the first where a bounded number of derivations
  share one (II.160, II.161). The chance that a charge positive on every production exceeds `x` falls as `x^{−2^{−k}}`,
  whatever the charge, with a constant that carries it (II.161).
- **G16.** Pricing-coordinate divergence criterion: with `M_β(R,S) = Σ_p P(p|R)^β c_p(S)`, a component radius `ρ(M_β|C)
  ≥ 1` forces the discovery exponent to be at least `β`; on the path class it equals the largest such order, and at a
  branching component of radius one it is strictly above `β`.
- **G61.** The divergence between two pricings on one skeleton is the visit-weighted sum of row divergences, each in
  pricing form, finite, zero exactly when the rows agree on the reachable rules; the surprisal shift is its pointwise
  reading; the two-law powered system exists at every order in `[0, 1]` and gives the Rényi divergences below a critical
  order, which one spectral radius per cyclic component bounds and, on the path class, equals. A strictly positive
  proper law `Q` read against a safe target `P` named for it — its law conditioned on finishing where that is
  subcritical, or its size-tilted reading at a size target — is priced, at the target's expected charges `Γ̄_P`, by
  unnormalised shares whose solved charge is the target's expected charge; the move per production from them to the
  target's shares is `n_R` times the difference of the two rows times the target's expected charge through the
  production over that of the rule, the excess `exc` of their share scale over one satisfies `exc ⊙ Γ̄_P = (M_Q − M_P)
  Γ̄_P + (d^γ_Q − d^γ_P)` (on one rule at the unit charge, the difference of the spectral radii), and a safe law read
  against itself moves nothing; the divergence of the target from the law is the target's visit-weighted sum of row
  divergences, finite with every term nonnegative, equal at the size-tilted reading at `x` to `n̄_Q(x) ln x − ln Z^x_s`
  (`Z^x_s` the size series of `Q` from the start at `x`, `n̄_Q(x)` the expected size of that reading), the closest-law
  total, and at the conditioned law to `−ln q_s`, `q_s` the probability that a derivation from the start finishes under
  `Q` (II.58). The report reads and installs nothing.
- **G62.** One law priced in a second accounting: the cross expected charges are one linear solve and the cross shares
  are the law's unique share vector at the second charge; the cross shares are all equal exactly when the law is the
  equal-share pricing at the second charge — so for the equal-share pricing at the first charge, exactly when the two
  accountings' equal-share pricings coincide, and then symmetrically; the cross shares and the residuals depend only
  on the directions of the two charges; the agreement residual is the visit-weighted divergence of the work
  distribution from the uniform row.
- **G70.** Charge inference: the charges at which a given strictly positive subcritical law is the equal-share pricing
  are exactly the candidate charges of the solved-charge vectors that keep them positive — a convex cone with one
  dimension per rule, parametrised by the solved charges one wants the grammar to have; it is nonempty exactly when
  every one-production-per-rule selection is transient (always on an acyclic skeleton), and a selection that is not is a
  finite certificate that no charge explains the law as balanced.
- **G73.** The counting sequence graded by any positive charge has its own pressure, between the node-graded pressure divided by
  the largest and by the least charge; the discovery exponent and the discovery law do not depend on the grading; the
  entropy rate per unit of a charge is the entropy over that charge's expected accumulated value.
- **G74.** One law read in two accountings has an exchange rate — the ratio of its expected charges, one linear solve
  each — multiplicative across three accountings; with the code-length charge of a second law the same solve gives the
  cross-entropy plus the expected base charge (the code-length charge on any positive charge, the step charge the
  instance), and the description length of a corpus's law, read on the productions the law uses (its support,
  preconditioned), exceeds its entropy by a divergence that vanishes exactly on the charges charge inference returns
  on that support. As proper subcritical laws tend to a law at which the start reaches, through productions of positive
  probability, a critical class to which every critical class it reaches leads, the exchange rate has one limit,
  whatever the approach; on a productive skeleton, at a strictly positive critical law with several critical classes
  that the start reaches and that reach no other, its limits along safe laws are exactly a closed interval (II.64).
- **G81.** Maximum entropy at a fixed expected charge: at every admissible grammar and positive charge, for every
  expected charge strictly between the cheapest derivation's and the supremum over derivations there is exactly one law
  of greatest entropy — each derivation weighted by the exponential of minus a multiple of its accumulated charge, a law
  on the same rules, subcritical, the pricing output of one share vector at every charge; criticality is reached only at
  infinite expected charge, and the cheapest end is the mask of the cheapest derivations. At the unit charge it is the
  derivation law of the flat law, so the flat base's derivation law is the one of greatest entropy at the unit base's expected size. Holding one component's
  occupancy or radius fixed instead can admit no maximum (a stated witness); holding the whole grammar's radius at a
  value below one that some law attains admits one. Entropy over expected charge has a least upper bound among the probability laws of
  finite expected charge; it is attained at exactly one of them, or at none (II.37(g)).
- **G82.** Solved-charge targets: a target of solved charges is attainable exactly when, at every rule, it lies strictly
  between the least and the largest production charge at the target (or equals their common value); the attainable share
  vectors are the slices of the share simplices by the target's hyperplanes, a per-rule interval check with no solve,
  and every member prices safely.
- **G83.** The escort: at every priced grammar the derivation law raised to a power `β` and renormalised is, for every `β` above
  the discovery exponent, the derivation law of a proper, strictly positive, subcritical law — the pricing at exactly one share
  vector at every charge, installable — and the exponent is the abscissa of convergence of its normaliser; a checked
  supersolution of the powered system at a positive order with a margin above one certifies that order as above the
  exponent, and every order above the exponent has one; it is not in general the row-wise renormalised power.
- **G89.** Geometric mixing: for two pricings on one skeleton and every order in `[0, 1]` (in `(0, 1]` when the first is
  the pricing output of a mask, II.D21), the normalised geometric mean of their derivation laws is the derivation law of a
  proper, subcritical law, strictly positive on the productions the first law uses (everywhere when both are strictly
  positive) — the pricing at exactly one share vector at every charge, on the grammar when both are strictly positive
  and else on the part of it the first law uses, installable — and it is not in general the row-by-row geometric mean;
  beyond `[0, 1]` it is so at every order inside the interval where its normaliser is finite.

**Laps**
- **G90.** The forced law of Laps: at every base, every ranges and switch, and every family, what the generator draws
  — each entry into a cyclic component taking a drawn minimum number of forced stays at its exit rules, the caller's
  rows everywhere, one child carrying the count on and the others drawing smaller ones — is the image under
  label-forgetting of the derivation law of a proper, strictly positive, subcritical law on a finite decorated skeleton (the
  pricing at the lifted charge, at exactly one share vector), proper and of finite expected size on the derivations;
  below the forced prefix it is the caller's law exactly, down to the next entry into a cyclic component; every entry's
  chain has exactly its drawn number of forced stays and no path has more; at zero minimums and unit widths, with the
  reach switch off, it is the base.
- **G91.** The lap sweep's budget: the head-exact measure — heavy derivations exact, the tail by pairs, the head
  cumulative — dominates the exact repeat fraction at every probability law on the derivations, zeros included (every per-derivation
  clause of a repeat measure, the stage clause as an inequality), so a stage certified under it meets the exact repeat
  fraction; along the sweep, with a cyclic component reachable and every earlier stage met, the budget is attainable by
  turning the switch on and widening every reachable component's range; a stage reporting `met` carries a certificate
  and a held stage carries none and says so; the stage law is a function of the base, the budget, the clock and the caps
  alone, so a pause and a resume are the same sweep and the call size never enters.
- **G92.** What a forced stay does: on a cyclic component every round of whose exit rules passes a choice or a side
  reference (a further child inside the component), the mass of every derivation that enters it falls at least geometrically in the minimum, at every width,
  at one rate whatever the ranges of the other components and the switch;
  on a component with one derivation per number of forced stays the minimum moves no mass (one exit rule) or can
  concentrate or spread it (several exit rules), and the width spreads it, at the birthday rate `g/W` with `g` the exit rules on
  the cycle; on a grammar without a reachable cyclic component the Diversity base is the uniform probability law on its finitely
  many derivations, the one of least collision, and no probability law drawn i.i.d. repeats less.

**What the structure limits**
- **G84.** The lift budget's ceiling: every lifted skeleton has its own charge ceiling below one at every share vector
  (at equal shares G6's), one ceiling serves every lift within a finite budget of blocks, whatever their orders, at
  equal shares and at the shares kept from any one share vector of the grammar, and no ceiling below one need serve all lifts (VII.40(c)), nor, on a
  grammar with a cyclic component, is one uniform over share vectors.
- **G71.** Siblings are independent under every priced grammar: a probability law with positive sibling mutual information is the
  law of no charge and no share vector on the skeleton — a structural obstruction annotation can remove (witness
  VII.31).

**Laws on derivations, read and drawn**
- **G95.** The labelled-copy door: a weight table on a labelled copy of the grammar with a start law and a finite
  size-weighted total, not every weight zero, names a proper, strictly positive, subcritical pricing of the copy's
  live part at exactly one share vector at every positive charge on it, and its forgotten image is a probability law on the caller's derivations of
  finite expected size with an explicit mass (VII.45); the stage law, the forced law and the conditional law given
  acceptance are instances (VII.46); conditioning on acceptance diverges from the base by exactly `−ln P(A)`, and
  rejection costs `e^{D}` draws (VII.47); three more draw laws (the reach label, the windows, the quota law, VII.48),
  coverage conditioning (VII.49), the regular mixture as the stage law's general form (VII.50), and the density
  reading with the importance identity (VII.51). Among the probability laws on the derivations from the start with a given probability law `q`
  of an automaton's states (positive only where the pricing `P` reaches the state), the regular mixture of the pricing
  at the factor `q(k)/P_𝒜(s, k)`, `P_𝒜(s, k)` the mass `P` gives the derivations from the start that evaluate to `k`,
  is the unique probability law closest to the pricing in relative entropy, at `Σ_k q(k) ln(q(k)/P_𝒜(s, k))`, every other such probability law
  `μ` exceeding it by `Σ_k q(k)·KL(μ(·|k) ‖ P(·|k))`; within each state it keeps the pricing's odds, and it is a draw
  law with its door share vector, installed nowhere. For an event an automaton checks, of probability strictly between
  zero and one, the closest probability law with the event's probability in a closed interval is the mixture at the point of the
  interval nearest that probability; two automata act through their product; the quota law and the conditional law
  given acceptance are instances; and on a countable set partitioned into cells, where some probability law with prescribed cell
  masses is at finite relative entropy from a reference law, the closest such probability law is unique and keeps the reference's
  conditional law within every cell of positive mass (VII.60).
- **G96.** Every regular condition on the words is a constraint automaton: the yield automaton of a token checker
  (VII.D29) evaluates a derivation to the effect of its ordered yield on the checker and accepts exactly the derivations
  whose yield the checker accepts (VII.53(a)); hence CONSTRAIN, the conditional draw law, the conditioning cost, the
  product and the windows apply verbatim to conditions on the words — one sentence (its posterior over parses, its
  surprisal `−ln P(𝐰)`), a prefix, a token-length window, a regular pattern (VII.53(b)) — with the checker's size stated
  per instance and never carried across instances (VII.53(c)).
- **G98.** Safe parsing by theorem: for a sentence in the language, its parses are the derivations of the constrained
  grammar, drawn exactly at the posterior's odds and listed `k` best by ENUMERATE; its surprisal is the divergence of
  the posterior from the base; tempering, at orders above the base's discovery exponent, and geometric mixing commute
  with conditioning on the sentence, so the escort of a posterior and the geometric mixture of two parsers' posteriors
  are pricings of the forest; the program computes its own expected counts for every observation a constraint
  automaton recognises by the counting bridge, so EM in shares runs on them unchanged, and so do annealed and
  best-parse rounds; token windows and prefixes (viability, next-token odds, completions) are instances (VII.54). One
  theorem states the conditional at any synchroniser kept family with unique runs; CONSTRAIN, the depth kept families
  and the span form are its instances, the span form having the field's CKY items as copies, at most the square of the
  checker's states per rule, with marked constituents by dropping the crossing spans and each constituent's position
  as the expected uses of its copy (VII.55).
- **G99.** The mean matrix counts children: under the pricing output the expected number of children labelled `S` of a
  node labelled `R` is `M(R,S)`, and the expected number at depth `k` is `(M^k)(R,S)`; the derivation law is the
  multitype Galton–Watson process with one type per rule, in which a node has for its children the references of the production drawn there (I.40). The depth tail
  falls at least geometrically at a rate read off the pricing (I.47); at every rule its `n`-th root tends to the spectral radius
  of the mean matrix on the rules reached from it, the rule included, and at an irreducible mean matrix the tail stays
  within constant factors of the `n`-th power of the spectral radius (I.54). At every charge a derivation from `R` has a
  node with at least `x` of charge above it (the dearest chain of calls) with probability at most `Γ̄(R)/γ_min` times
  `e` to the power minus `x` times any nonnegative rate at which the mean matrix discounted by the charge does not raise
  the solved charges, a condition read off the shares and the solved charges; some positive rate exists at every priced
  grammar, and no irreducibility is read (I.56).
- **G100.** Production coverage: the mass of derivations that avoid a set of productions is the least solution of the
  finishing system read off the output with their terms left out, below one wherever one of them is reachable, so every
  production reachable from the draw's rule is used with positive probability; the expected number of independent draws
  until every production of a finite set the draw's rule reaches is used is the inclusion–exclusion sum over its
  nonempty subsets of `1/(1 − the avoidance mass)`, finite; a measurement, nothing installed (II.50).
- **G101.** The natural domain: in log-weights the tables with a finite tree total form a convex set whose interior, up
  to a rule potential, is exactly the safe laws and whose remaining points are the strictly positive critical laws;
  every tilt by a tree-additive statistic — the escort, the size tilt, the geometric mixture, the charge tilt — is a
  line that names a safe law until it reaches the boundary, where the law is critical or the total diverges; a reading
  of named laws, the program never moving in log-weights (II.53).
- **G102.** Tree-automatic weightings are forgotten images: a pricing output weighted by the run weight of a finite
  machine riding down the derivation (a constraint automaton, a reach label, a saturated counter, a window's tilt, a
  density), with the size-weighted total finite and not every weight zero, is the draw law of a weight table on the
  rooted labelled copy with the machine's states as labels, read on its live part — proper, strictly positive,
  subcritical, one door share vector at every positive charge, the labels forgotten; the drawing layer's operations as
  instances; a reading of the door, never a licence to reweight (VII.56). The condition is exact: a weighting has a
  door share vector exactly when its total is nonzero and its size-weighted total finite, and otherwise no subcritical
  law on a grammar with finitely many rules has, under any map, an image proportional to the weighted masses (VII.80);
  a grammar times a weighted automaton on its words is one such weighting (VII.81).
- **G103.** Discovery for forgotten images: under any map of derivations onto images — a forgetting, a labelling, the
  yield — distinct images never outnumber distinct derivations and the image exponent is at most the discovery exponent;
  where the number of derivations of probability at least `1/x` sharing an image grows slower than every power of `x` —
  a bounded number per image, or polynomially many parses to a word — the two exponents agree and the discovery limits
  hold for images unchanged; a strict gap is witnessed; two independent draws share an image at least as often as they
  share a derivation, equally often iff the map is injective on the support (II.54).
- **G104.** Strings: a derivation's surprise is its word's surprise plus the parse's; the string entropy and the string
  divergence are bounded by the derivation ones, with equality exactly when the grammar is unambiguous on the support,
  respectively, at a finite derivation divergence, when the parse posteriors agree; under an injective yield the shares
  are identified from strings as from derivations; a word has finitely many parses iff no parse rule sits on a
  yield-neutral cycle, and at a safe law finitely many parses of every word do not bound their mean (a witness); two
  draws print the same word at least as often as they are the same derivation, equally often iff the grammar is
  unambiguous on the support; the most probable derivation need not print the most probable word (a witness); two
  witnesses say what strings cannot tell; a staged run repeats a word at least as often as a derivation, and at most `K`
  parses per word bound its word repeats by `1 − (1 − δ)/K` at a repeat fraction at most `δ`; at a positive charge on a
  productive grammar the string laws a pricing prints at share vectors are exactly those of the proper, strictly
  positive, subcritical laws, and at gated closed share vectors those of the proper subcritical laws, the same at every
  charge and on both arms (VII.57).
- **G105.** Laws beyond the safe set are read and never installed (only a law of the safe set enters a grammar): a strictly positive proper law
  on a productive skeleton whose rules the start all reaches finishes almost surely exactly when its spectral radius is
  at most one, only branching components can be critical or supercritical, criticality is decided by linear feasibility,
  and the exact-size conditionals of every law are a safe law's (I.42, I.45, I.46). On a productive skeleton with a
  branching cyclic component reachable from the start, a probability law on row assignments that charges the proper strictly
  positive rows of every open set containing one charges such rows under which a derivation from the start may never
  finish (I.42(g)). A law's read-off at share scale `𝔰` above its spectral radius (I.43) is, at share scale at least
  one, the share read-off of the law thinned to retention `1/𝔰`, added up over the thinned copies of each production;
  its gap to its spectral radius is exact; and as `𝔰` falls to the spectral radius the read-off converges at every
  production, to a named limit, which at each component of top spectral radius is the share vector of the size-biased
  production law (I.44). The wall (I.D28) is stated once, at every share scale (I.57): the expected-charge equation
  has a nonnegative solution exactly when the spectral radius is below the share scale; along an approach by laws
  inside the wall at share scales tending to a positive one, the total of that solution over the rules leaves every bound exactly when
  the limit law is on the wall, every cluster point of its normalised direction is an eigenvector of the limit's mean
  matrix, and along a subsequence the read-offs tend, at the rules where that direction is positive, to the share
  vector of the size-biased production law in that direction; on a productive grammar its trace in the shares is the
  closed share vectors whose support is not productive. On an admissible grammar a proper strictly positive critical
  law is on the wall at share scale one; at each of its critical components the share vectors of its safe size tilts
  tend to the share vector of its size-biased production law there; at every rule of a proper law from which a
  derivation finishes with positive probability, `k` its critical height, the expected charge along the size tilt grows as
  `(1 − x)^{2^{−k} − 1}`, with its constant, and the shares have a named limit, which belongs to that path: along the dial
  the limit can be another (I.63). Every limit table at a wall point has the wall
  point, at the rules where the direction its solved charges diverge in is positive, as the share vector of its
  size-biased production law in that direction (VI.37, VI.38). On a law with rational rows given by a code, safety,
  finishing and criticality are decided, and so is whether listed rules form a critical component; and at a critical
  component of a critical law the size-biased production law has rational shares (I.45(c), VI.38(g)). The wall is
  forced on every rival parametrisation: on a productive finite skeleton, a map continuous and injective on a set of a
  real space of the dimension of the strictly positive laws, whose values are proper strictly positive laws that
  finish from every rule, takes every interior point of its domain to a law of spectral radius below one, and some
  such map on an open set is onto those laws exactly when no rule lies in a branching cyclic component (IX.56(a)). At
  an irreducible mean matrix the critical and supercritical phases have their limit laws on the grammar: the depth
  tail `n·Q(a node at depth n) → v_R/B` (I.49), the finished derivations of a strictly positive supercritical law as a
  safe law and a point of the chart (I.50), the size law `c_R n^{−3/2}` along the sizes that occur (I.51), Kesten's tree at the level
  of generations (I.52), Yaglom's law (I.53), the exact survival rate `ρ(M)^n` of a subcritical law (I.54) and the
  growth of a supercritical law's generations (I.55). With no irreducibility the same is read rule by rule: at a rule of
  critical height `k ≥ 1` the depth tail falls as `n^{−2^{−(k−1)}}`, with its constant, and at a rule of critical height
  `0` at an exact geometric order, or it is zero from some depth on; wherever a node at every depth has positive probability, the start of the derivation
  and the law of a deep generation, given a node at depth `n`, have a limit, along residue classes of `n` where periods
  ask it (I.59); at a rule with `0 < r_R < 1`, `r_R` the spectral radius of the mean matrix on the rules `R` reaches, the tail has the exact order `n^{d−1} r_R^n`, `d` the most components of radius `r_R` on one chain down from `R` (I.54(g)), and the
  generations from a rule with `r_R > 1`, divided by `n^{d−1} r_R^n`, converge along residue classes, to a limit that can vanish on a run that survives (I.55(g)); the size law is
  read at every proper law, whatever its critical classes and their size periods: the power `n^{−1−2^{−k}}` where the
  critical height `k` of the rule at the residue of the size is positive, a geometric bound where it is zero (I.62).
  Along share vectors tending to a closed share vector whose support is not productive the largest solved charge
  diverges, the pricing outputs have limit points, and every limit point is a proper table of spectral radius exactly
  one, the pricing output of no share vector at any charge; a vanished share need not vanish in probability (a stated
  witness) (VI.36). How fast the solved charge grows as shares vanish is an exponent read off the skeleton and the powers
  at which the shares vanish, the same at every positive charge (I.66); one loop whose other productions lose their share
  has its size and its limits (I.67).
- **G137.** The equal bill, and the two least principles behind it, on a finite productive skeleton at a positive
  charge and a share vector. Let every node of a derivation pay its own charge times the use ratios of the productions
  from the root down to it, its own included, the use ratio being a production's probability over its normalised
  share. A proper law gives every finite derivation from a rule, those it never draws included, one and the same
  bill exactly when it is the pricing output at every rule reachable from that rule, and the bill is then the solved charge; at every proper law the
  energy is the expected bill of the tree drawn from the rule, infinite trees counted (II.63). The solved charge is
  the least energy among the proper laws, had at a rule by the pricing output alone, read at the rules reachable from
  it, and its inverse the least conductance among the policies of descent, had in the same sense by the solved policy
  alone (II.62, II.63). The laws compared are read and never installed.

**Sweep**
- **G24.** At every horizon `x` above one, each stage law gives at least `x^c` derivations a probability of at least
  `1/x`, with `c` a certificate, a finite computation on the stage law (zero, claiming nothing, wherever no qualifying
  reading is positive; at every priced grammar it tends to the discovery exponent as the horizon grows), valid under
  inexact arithmetic in interval form from any certified bracket of the pricing equation (the rows enter only through
  the bracket's bounds) and under rounding to the safe side; the bound transfers to the sweep without comparing
  stages; the stage schedule is deterministic, a function of the count alone, and every stage law is a priced grammar
  the certificate applies to; along the sweep the budget only gets harder, on every grammar —
  what meets the next stage's budget met this one's and every earlier one's wherever this stage's strength is positive,
  so the least departure from the base the budget demands never shrinks at a fixed frontier; and as long as the next
  stage meets its budget at a finite strength, which it always does where a cyclic component is reachable, the
  departure falls from one stage law to the next by at most the truncation tolerance (V.20(c)); the strength itself is
  not monotone (a stated witness), and whether it eventually is, is open (V.20).
- **G25.** Along the sweep the expected number of distinct derivations at every checkpoint is at least `1 − δ` of the
  count, `δ` the budget, and, with `U(N)` the number of distinct derivations among the first `N` draws,
  `liminf U(N)/N ≥ (1 − δ)/e` and `ln U(N)/ln N → 1` almost surely, whenever a cyclic component is reachable from
  the start; every stage law keeps the base's discovery exponent; every stage adds at least `1 − δe/(e − 1)` of its own
  draws in new derivations in expectation; a stage's own finite-horizon exponent is bounded above through the stage
  law's largest density ratio against the base, and tends to one only if its logarithm grows at least logarithmically in
  the count (under the exact measure, the ramp's strength must). At Laps: the floor at every met checkpoint and the
  per-stage gain at every stage that meets its budget; when every stage meets its budget, the almost-sure law and the
  liminf (V.43); of the two exponent clauses the first has its own form: the forced law's discovery exponent is at
  most the decorated grammar's, and it is the base's where the entries are bounded and no fresh reference lies on a
  pass loop.
- **G63.** The size-invariant family — the base's derivation law within every size, one factor per size — has, on the bare
  skeleton, only members whose factor is geometric in size along every cycle (one rate per cyclic component, shared
  along reachability); the size tilt is its one-parameter member there, and the ramp before truncation, whose factor
  tends to one along the sizes without reaching it, is at no positive strength a member once a cyclic component is
  reachable; a truncated ramp can be one at a small frontier (a stated witness) and in general is not, so the stage
  law lives on the counter skeleton.
- **G64.** The counter skeleton — the CONSTRAIN product of the grammar with a node counter saturating at the frontier —
  is admissible at every frontier, never refused; every member of the truncated family is the pricing of it
  at exactly one share vector at every charge, the family's charge lifted by copying included; forgetting the counter is
  exact, node for node; at a fixed frontier the stage step moves the start row alone, and the classes below two frontiers
  agree across them.
- **G65.** The ramp: at every base, repeat measure, count, history and strength the relative-entropy-plus-repeat
  objective has exactly one minimiser on the family, identified by the stationarity identity (each size's factor
  `exp(−strength × staleness)`), a finite check the program verifies and never optimises, and an identity met up to a
  residual is that close to it in relative entropy; the repeat measure is nonincreasing and the divergence nondecreasing
  in the strength; along the sweep the budget is attainable at every stage whenever a cyclic component is reachable, the
  least strength meeting it exists and is zero exactly when the base meets it, and a strength read through a certified
  bracket of the measure meets the budget at a certified excess of relative entropy; on a grammar with finitely many
  derivations, once the budget cannot be met, the stage law is, among the laws of the family's closure with least
  repeat measure, the one nearest the base. At a flat base, against a history uniform within every size, as the
  sweep's own history is, the ramp before truncation minimises its objective over all probability laws, not only the family: it is
  the one of greatest entropy under a multiplier per node and a multiplier per expected repeat.
- **G66.** Truncating the ramp at the frontier costs at most an explicit gap in the objective, and hence in relative
  entropy and total variation, bounded by a certificate computed from the base's order-two strata at or beyond the frontier
  and a bound on the run's density ratio there — the ramp's read from the sizes below the frontier; the certificate
  tends to zero as the frontier grows, so the frontier exists along the sweep.
- **G67.** The expected number of repeats of a whole run is at most the sum of the stages' collision counts plus the
  cross-stage collision terms; for laws of the family each term is a sum over sizes of the base's order-two strata
  weighted by the stage factors, a finite computation; the collision bound is itself a repeat measure the sweep may run
  on, and a stage law meeting it meets the budget; the exact run-level repeat fraction is bracketed by it and by the occupancy
  bound. Read through a fixed map of the draws, at any stage laws on a countable set and any checkpoints, the images
  repeat at least as often as the draws, and where at most `K` points of positive mass under some stage law share an
  image a run repeat fraction at most `δ` bounds the image repeat fraction by `1 − (1 − δ)/K`; witnesses show the
  bound on the points sharing an image needed and the ceiling attained at `δ = 0`, `K = N`.
- **G79.** At the flat base, on a reach with a non-rigid cyclic component, every stage law of the sweep through count
  `N` has strength, relative entropy from the base, frontier and expected size `O(ln N)` at every repeat measure, and
  the stage law in force at `N` has expected size at least `c ln N`: the sweep generates `Θ(N ln N)` nodes in
  expectation for at least `(1 − δ)(N − Δ)/e` expected distinct derivations, `δ` the budget and `Δ` the slack of the
  checkpoints (V.D9). The same holds at every base with a
  positive order-one gap (the base's order-one pressure above its asymptotic slope: each size's mass spreads faster
  than its heaviest derivation keeps; the gap is zero exactly when a reachable rigid component attains that pressure),
  at the flat law at every parameter below the singular point, and the stage law in force has expected size at least
  `c ln N` at every base with a reachable cyclic component. The gap is not needed: the logarithmic bounds hold
  wherever some sizes of logarithmic length are spread, each derivation holding a vanishing share of its size, and,
  the frontier's aside, at a repeat measure of bounded gradient where such sizes are spread outside a set of
  derivations whose share times that bound lies below the budget. A non-rigid reach alone does not suffice: at a base
  whose rigid cyclic component outweighs a cyclic component with choices (linear, several stays) (the unit base and
  the reference instance's Diversity base, each on a stated grammar), the largest expected size among the stage laws
  used up to a checkpoint grows linearly in the count; where a cyclic component is reachable and the heavy mass, read at one threshold for all sizes, stays in every size at
  or above one bound larger than the budget, and where one is reachable and each size has boundedly many derivations, the expected size of the stage law in force
  grows linearly in the count; at the collision measure one heavy derivation in every size is enough, at every budget; and where the
  derivations below each size are polynomially few it grows at least as a power of the count. A rigid reach alone does
  not make it linear: on one grammar of two rigid components in series whose stays have the same output it is, at the checkpoints, of
  the order of the square root of the count.

**Enumeration**
- **G69.** The canonical order by size is a bijection between the derivations and an initial segment of the naturals,
  computed by unranking through the exact-size tables; the uniform law on the derivations of one size is the unrank of
  a uniform index; the probability order of a base's derivation law is well defined, and its first `k` derivations are certified by a
  finite search over sizes that always terminates.

**Structure change**
- **G31.** Pricing under duplication, by change and law: under the carried charge an occurrence-wise duplication
  carries the pricing unchanged at every share vector, each copy taking the shares of the rule it copies; an
  annotation at equal shares can move it (stated witness), and reproduces it exactly at one share vector (the refined
  shares, a statement object); under the re-based charge a cut-preserving duplication whose copies lie in one component
  carries the pricing (merge invariance), and every cut-preserving duplication does at the reference instance; a
  cut-preserving duplication whose copies lie in distinct components can move it under a component-supplied family
  that meets every clause of the contract (stated witness: a family whose charge on a production reads how many
  components its children lie in), so the program promises no copy invariance to a general family and its answer is
  the re-based charge — the new base is solved on the new grammar, safe by G32; a duplication that is not cut-preserving
  can move it at the reference instance, and so can an annotation (stated witnesses).
- **G32.** Every grammar produced by an admissible change is priced safely (G1–G2); a change whose result fails the
  gate is refused.
  A lift of finitely many blocks of derivations, or a chain, keeps admissibility — the family's charge positive on
  every active production, for every family whose contract proves it positive there — the condensation and the shape of every component,
  though it can change the stay counts inside one (stated witnesses); expanding the lifted productions maps its
  derivations onto the grammar's, bijectively on those that use none, and keeps the accumulated charge at the
  expansion-neutral emphasis (VII.7).
- **G33.** The program's merge identifies rules that have the same productions up to the relabelling (a bisimulation
  merge, with the production map the program supplies); it preserves the derivation set, node for node, and the pricing
  transports exactly at share-consistent shares (equal shares included) wherever the charge pulls back: under the
  carried charge at every merge; under the re-based charge the charge carries when the merge fuses no components (merge
  invariance), and otherwise the re-based charge is solved anew.
- **G36.** After a change, the solver warm-started from the carried solved charges converges to the new fixed point.
- **G37.** A charge or a share-consistent share vector transports across a merge under a stated condition on the
  production map.
- **G80.** The coarsest merge: every admissible grammar has a coarsest merge — the greatest splitting of its rules into
  twins with the start alone — unique up to renaming, with the fewest rules, and it factors through every merge; the
  merged grammar is admissible and carries the derivation set and the pricing under the carried charge. Its
  component-respecting form fuses no components, is coarsest among the merges that fuse none, and carries a re-based
  charge too.
- **G72.** The divergence of the base's derivation law from a lift's derivation law, read in the base namespace, is at most the same
  divergence on the lifted skeleton, which the program computes in pricing form, and strictly less once a block is
  lifted and that divergence is finite; the other direction has no such bound, and is enclosed from both sides, for a
  probability law on the lifted skeleton of finite entropy and finite expected base size, by readings of it.
- **G59.** Reversibility: every split, duplication, annotation, merge, lift, mask, restriction, factoring (G60),
  grouping (G75), inlining (G76), product (G77), union, composition, constraint and depth limit has an inverse skeleton
  change that restores the original skeleton up to renaming; every inverse returns the skeleton with its production
  data, so the original charge, and at every share vector handed back (at equal shares with no record) the original
  priced grammar exactly, are restored for every change under every family (naming invariance; VII.38); every primitive
  has an inverse with its record, and a composite is inverted by the reversed composite; merge and duplication are
  mutual inverses on skeletons, hence on priced grammars at equal shares, and at kept shares from the merge's shares
  record at every share vector (without the record, whenever the merged members' shares agree: a merged rule holds one
  row; G78). Every change returns its record — the data its inverse reads beyond the changed grammar — and the round
  trips that return the priced grammar exactly (at kept shares for the pairs whose keep rules undo each other; at
  law-keeping shares for the three pairs whose law-keeping vectors exist on both legs; an annotation forgotten; a
  union's summand selected; a merge duplicated from its record) are stated in Part VII (VII.37, VII.38).
- **G60.** FACTOR: factoring a production of an admissible grammar through a fresh rule gives an admissible grammar
  whose derivations correspond bijectively to the original's with one extra node per use of the factored production;
  under the carried charge every production but the factored one keeps its charge, and the factored and fresh productions
  are charged on their content (the factored one keeps its charge when one reference is moved or the family ignores the
  number of references, as the step charge does; the fresh one carries zero surcharge, one step under the step charge,
  like a fresh start production); under the re-based charge a new base is solved and the export of the factored rule can
  move (stated witness: a stay of a cyclic component factored through a fresh rule); its inverse is lifting the two-node
  block and masking the factored production.
- **G75.** GROUP: gathering some productions of a rule under a fresh rule gives an admissible grammar whose derivations
  correspond bijectively to the original's, with one extra node per use of a grouped production; under the carried charge
  every production but the new one keeps its charge and every derivation its accumulated surcharge, and the original law
  is the pricing at exactly one share vector (at equal shares it moves; stated witness); under the re-based charge a new
  base is solved, and the reference instance's base is carried when the grouped rule is all-exit and can move otherwise
  (stated witness: the export moves in a cyclic component); inlining the fresh rule undoes it.
- **G76.** INLINE: inlining a rule at one of its references — lifting the blocks of that reference with each production
  of the rule, then masking the referencing production — gives an admissible grammar, never refused, whose derivations
  correspond bijectively to the original's with one node fewer per use of a lifted production (per use of the inlined
  production unless the rule is inlined into itself: stated witness); under the carried charge every other production keeps
  its charge and every derivation its accumulated surcharge, and the original law is the pricing at exactly one share
  vector (at equal shares it moves; stated witness); under the re-based charge a new base is solved, carried when both
  rules are all-exit and can move otherwise (stated witness); it is the common inverse of FACTOR and GROUP. Iterated at
  the unit productions the caller marks, when their unit relation is acyclic, it ends in finitely many steps at a
  grammar with none, its derivations corresponding bijectively to the original's with one node fewer per unit step; when
  the unit relation has a cycle no finite iteration removes them (stated witness).
- **G77.** PRODUCT: the product of two admissible grammars along a synchronisation of their productions is refused
  exactly when no synchronised pair of derivations exists, and is otherwise admissible, its derivations the synchronised
  pairs; its charge is the sum of the factors' charges under every pair of data-charge families (a component-supplied
  family re-bases on the product, VII.D3), and the product of a grammar with itself along the identity prices exactly
  as the grammar under every data-charge family, at twice the charge, and under every component-supplied family that
  reads no production data; the independent pair of the factors' laws conditioned on synchronisation, the product of
  experts, is the pricing at exactly one share vector, reported and installable; re-rooting at the first factor's
  start undoes it.
- **G78.** Shares across a change: every structure change hands on the shares the caller chooses — the old shares by the
  change's keep rule (the default where it has one), the share vector that gives back the old law, carried, conditioned or mixed as the change says (where one
  exists), equal shares, or a share vector the caller gives — every choice a share vector and so safe; a grammar at one
  of the program's own bases is handed the shares of that base recomputed; kept shares return through a change and its inverse
  wherever the two keep rules undo each other (duplicate and merge, group and inline, factor and inline, lift and mask,
  mask and unmask, inline and its unmask-then-mask, merge and the duplication from its record; VII.37, VII.38); keep and
  law agree on every rule that reaches no altered rule, for a merge when it keeps the surcharge.

**Estimation**
- **G38.** The share estimator is a closed share vector at every sample size, priced by its mask (interior once every
  production of every visited rule is observed; boundary points are masks, and the productivity gate passes
  automatically for complete derivations), and it is strongly consistent on every reachable rule when the corpus is
  independent draws from a pricing, unweighted; on a weighted corpus the pooled and the plug-in estimator are consistent
  under the stated weight conditions (at recency weights of a fixed half-life neither is: a stated witness).
- **G39.** Consistency transfers through the chart: any consistent estimator of a strictly positive subcritical law
  gives consistent shares.
  At a supercritical environment observed by complete parses — a strictly positive proper law under which a derivation
  from the start finishes with probability strictly between zero and one — the records are independent draws of its law
  conditioned on finishing, itself strictly positive (VI.39). Where that law is subcritical (always at an irreducible
  environment, I.50) it is the pricing at the conditioned import's share vector at every charge, and the plug-in's
  shares converge to that share vector almost surely. Where it keeps a critical component no share vector prices it,
  and almost surely the plug-in's output converges row by row to its rows; its shares converge at every rule that
  reaches no critical component, to the chart's read-off there, at the rules of a critical component, to the share
  vector of its size-biased production law, and at every rule with exactly one maximal critical component, to
  VI.38(b)(ii)'s limit read at that law; every limit point of the shares is a closed share vector. At a rule with two or more
  maximal critical components the limit along safe laws can depend on the path, and the plug-in's shares need not
  converge: on one grammar they almost surely come arbitrarily near both ends of their range, again and again (stated
  witnesses).
- **G40.** Under the data model (independent unweighted draws from a pricing), the share estimators are asymptotically
  normal; and the centred, scaled corpus total of a statistic of positive variance is within `(21/4)·√(3 + cum_4/σ⁴)/√n` of
  the standard normal law in Kolmogorov distance at every corpus size `n`, its variance `σ²` and fourth cumulant `cum_4`
  read from the pricing of the law drawn from before any draw (VI.46).
- **G41.** Efficiency: the plug-in estimator through the share map attains the least limit covariance among regular
  asymptotically linear estimators (the program's definition of efficiency), under the data model, and the local
  estimator's covariance exceeds it by a positive-semidefinite amount that is exactly identified. It is efficient in the
  classical sense too: every estimator regular in the limit-law sense (Hájek–Le Cam) has as limit law the plug-in's
  normal law convolved with independent noise (VI.7(f)).
- **G42.** Shares are identified exactly on rules visited with positive probability from the start.
- **G43.** Certified decisions under sampling: a visit-level confidence box on an external environment turned into a
  three-way decision (on the box's event, of probability at least `1 − δ`: import, the environment being subcritical
  and its share vector enclosed; refuse as supercritical, under the capped protocol; or abstain, as at every critical
  environment); at a lexical rule the plug-in estimate reproduces the token frequencies at any charge, an unseen token
  being a mask.
- **G86.** EM in shares. When learning from partly seen derivations or from strings, each round guesses the hidden
  derivations by conditioning the current pricing on what was seen and re-estimates the shares from the guessed counts,
  re-solving the pricing equation. Every round is a closed share vector, so its grammar is subcritical (a production
  that no guessed derivation uses is masked), and the fit to the data never falls from one round to the next. Damped,
  averaged and smoothed rounds are share mixtures and subcritical too, but their fit can fall (a witness). A string
  enters as the set of derivations whose ordered yield it is, and no parser enters the statement. Every strictly
  positive fixed point is a stationary point of the fit, and every strictly positive limit point of the rounds is such a
  fixed point (VI.9(d)). The rounds have a limit point among the closed share vectors; at a strictly positive limit
  point the fit converges to the fit there; the iterates converge to a strictly positive limit point whenever it is
  isolated among the strictly positive fixed points, in particular whenever the round has finitely many of those
  (VI.9(d)). Under independent draws from any probability law on derivations of finite expected size, at every base and on either
  arm, the shares of the plug-in converge almost surely, at every production, to that probability law's M-step (VI.40(e)).
  Convergence when the strictly positive fixed points near a limit point form a ridge, or when the iterates head to a
  face, is OPEN.
- **G87.** A prior read as counts: a prior of a given strength, taken as that many derivations' worth of a base pricing's
  expected production uses and added to the corpus counts, conserves flow; the estimate it gives is a strictly positive
  share vector at every strength and every corpus — the unique maximiser over share vectors of the likelihood of the
  augmented counts, which no proper law exceeds — with the base's output at the rules the data never visit, and
  it tends to the base as the strength grows; at every fixed strength it is strongly consistent under independent
  unweighted draws from a pricing.

**Safe moves**
- **G44.** Share mixing and per-rule share assembly stay subcritical along the whole segment; the same moves on
  probabilities can go supercritical (witnesses of spectral radius 1.1 and 1.8). Under any probability law carried by share vectors, at
  every charge and on either arm, the mean of the share vectors is a share vector that prices safely, and a derivation
  drawn from the pricing of a share vector drawn by that probability law finishes; the law of that derivation is read and installed nowhere, and its
  expected size need not be finite (VI.15(d)).
  Convexity depends on the coordinate (VI.45): along share segments neither the solved charge from the start nor the
  spectral radius is quasi-convex (stated witnesses; when only one rule's row moves the solved charge along a share
  segment stays between its values at the ends), and the share segment is neither the geometric mixture nor the
  expected-uses segment
  (a stated witness); in expected uses the expected charge is linear, the derivation divergence from a base pricing is
  convex, and the expected uses of the share vectors are exactly the strictly positive vectors conserving flow with unit
  root mass at the start, a convex set; in log-weights the logarithm of the tree total is convex on its convex domain;
  and the laws with given expected charges form a set affine in shares, in rows (every point safe) and in expected uses.
- **G45.** Share shrink toward equal shares has the a-priori margin `1 − δ_ret(λ_sh/n_max)`, `δ_ret` read at
  `λ_sh/n_max` and the skeleton only, whatever the input shares came from: a charge-free margin `ρ ≤ (1 −
  (λ_sh/n_max)^{|V|})^{1/|V|}` (exponentially small in the rule count, and necessarily so: a chain witness has `ρ ≥ 1 −
  k(λ_sh/2)^{k/2}` on `k` rules) and a second margin reading the charge spread.
- **G46.** Share softmax: every real parameter vector gives a subcritical grammar, and every share vector, so every
  proper, strictly positive and subcritical law, is reached; the gauge is exactly the per-rule shifts.
- **G47.** Tuning in share coordinates: gradients of the solved charge with respect to shares run through the adjoint of
  the solver Jacobian; the Fisher metric is block-diagonal over rules in the pricing-output coordinates (pulled back
  to shares it can couple rules: a stated witness); a second-order step in share softmax coordinates keeps every
  iterate safe; the same gradients and metric hold in emphasis coordinates on the charge, whose kernel is the tangent
  space, one dimension for each reachable rule, of the cone of charges pricing the law; without full column rank the
  second-order step converges locally to a point of the solution fibre whenever the rank is constant there (VI.28; a
  sufficient condition: every rule with several productions carries one charge and one multiset of references on all
  of them, or has two productions with distinct solved charges through them). A model of the share logits continuously differentiable in its parameters to some order gives
  a priced law as smooth in them, every value a share vector that prices safely, with the chain rule; where the model
  is differentiable the gradient of the log-likelihood in the parameters is the model's Jacobian, transposed, applied
  to the gradient in the share logits (VI.42(d)). In witness-pivot coordinates, with `M` the mean matrix, `J` the
  solver Jacobian and `v_s` the visitation of the pricing, the chart's Jacobian determinant is `Π_R Π_{p∈out(R)}
  (Γ̄(R)/Γ̄(p)) · det(I − M)/det(I − J)` in absolute value, the map from rows to expected uses at the pricing output
  has `Π_R v_s(R)^{n_R − 1}/det(I − M)`, and their composite has `Π_R Π_{p∈out(R)} (Γ̄(R)/Γ̄(p)) · Π_R v_s(R)^{n_R −
  1}/det(I − J)`; every factor is positive; flow conservation returns the pivot values from the others, and the
  chart's determinant is the same at every choice of pivots (VI.44).

**The extension's reference instance**
- **G54.** The extension's reference instance: on every productive grammar the Diversity charge on the cut grammar is
  well defined and strictly positive on every active production, productivity its only condition (it cannot be dropped;
  a stated witness); its pricing at every export vector is safe, its bottom-up solve is one global solve, it has a
  component-local ledger, exit balancing at one level at every share vector and at depth, maximality at equal shares on
  all-exit rules and acyclic parts and its absence on cyclic parts (variety unbounded over share vectors at every rule
  that reaches a cyclic component), level fairness under its hypothesis, a finite occupancy per entry, a base solved
  once and frozen, computable from inexact component solves to any tolerance with a certificate, and a base handed on
  across masks and changes of skeleton; the re-base clauses are proved at it (Part VII). At a rule acyclic below (no
  cyclic component reachable from it) the base counts: at every rule it reaches the diversity is the number of
  derivations, the solved charge the production count over that number, and the base's derivation law uniform on the derivations;
  over all share vectors the diversity there is at most that number, equal exactly when the shares are equal at every
  rule it reaches; where a cyclic component is reachable the derivations are infinitely many, no uniform law on them
  exists, and the min-entropy floor lies strictly below the base's diversity (IV.10).

**Structure change, continued**
- **G57.** Union, composition and model averaging as structure changes: admissible inputs give an admissible output,
  priced safely, with the union's start shares stated.

**Community operations in pricing coordinates**
- **G49.** Intersecting an admissible grammar with a finite constraint automaton (a replicating duplication by automaton
  states with a fresh start, restricted in one step along the transitions the automaton allows) gives an admissible
  grammar whenever some derivation is accepted by the automaton, and is refused otherwise; its pricing is safe, and its
  relation to the exact conditional law is stated; the conditional share vector is a chart-defined share operation and
  may be installed (exact size and windows), or drawn from as a draw law with that share vector its door share vector
  (the ramp's stage law on the counter skeleton, Part V); drawing the base and keeping the draw iff it is accepted draws
  exactly the same conditional law, at an expected `1/P(accepted)` base draws. Two constraints in sequence are one
  constraint, by the product automaton: the same skeleton below the fresh roots up to renaming, the same accepted
  derivations, the same conditional share vector there (VII.44). Which constraints are certain and which are impossible
  is read off the skeleton, the same at every positive charge and every share vector (VII.82). An automaton forbidding
  given productions at given
  references is one: the filtered grammar is refused iff no derivation avoids every forbidden pair, and is otherwise
  admissible and safe at every share vector (VII.D10, VII.25). A constraint, a depth limit and a product of two grammars
  are one construction, a synchronised grammar (VII.43): its derivations from a kept copy correspond, by forgetting the
  labels, to the grammar's derivations with a run from the copy's state, shape and node count kept (a run is unique for
  a constraint and for the depth limits); it is refused exactly when no derivation has a run from its start, and is
  otherwise admissible; it has at most one copy of each rule per state and, over each production, at most as many
  productions as the production has labels; for a strictly positive weight table `w` on the grammar and a weight `v > 0`
  on the labels whose products along the runs on any derivation sum to at most one, the size-weighted total of `w·v` on
  it from every copy is at most that of `w` from the copy's rule; and for a constraint and the two depth limits it is
  one recorded change, its inverse returning the grammar with its production data.
- **G50.** Expected production counts satisfying flow conservation and positivity are the expected counts of exactly one
  priced grammar at the given charge, obtained in closed form.
- **G97.** EM in shares extended. The MAP round adds a prior's pseudo-counts — a base pricing's expected uses, G87's
  prior — to every round's guessed counts: every round is then a strictly positive share vector (no production is ever
  zeroed), the augmented fit never falls, and on finite observations every limit point of the rounds is strictly
  positive, so only the ridge case of EM's convergence remains open there; a uniform pseudo-count, read as frequencies,
  can tip a grammar with a cyclic component out of the safe zone, and the flow-conserving prior never can (VI.33). The
  generalised round: any candidate share vector (a closed one where it is gated) that scores the guessed counts at
  least as well as the current one does not lower the fit, so damped, averaged and smoothed rounds, and partial rounds
  in shares, are offered with that check; without it a damped round can lower the fit (a stated witness; VI.34).
- **G88.** Count conditions: for every finite list of linear conditions on the expected production uses from the start,
  at every admissible grammar, base pricing and positive charge, either some share vector meets them and exactly one is
  closest to the base in derivation divergence — closest among all probability laws on derivations meeting them, context-free or
  not; its law is named by a formula — the named law of the base's rows times the exponential of the conditions'
  multipliers (I.D16, I.D21) — and read back as shares (I.35), a law on the same rules; its shares are the count-system
  shares of its expected uses, one law read at every charge — or none does, and a certificate of one number per
  condition and one per rule proves it; a positive answer admits a duality-gap check at any multipliers, zero at the
  multipliers of its exponential form (VI.31(h)). A solved-charge target (G82) is the case of one equality per rule, so
  this names its closest member (VI.31(f), at a whole-skeleton charge and at a cut charge alike). When only a closed
  share vector could meet the conditions (they force a production to zero), the flow equations alone do not decide the
  request — they can balance on a cyclic component no derivation enters (a stated witness) — and the program peels the
  forced zeros round by round: the closest derivation law is then a closed share vector on the peeled mask, or a chain of
  certificates refuses the request (VI.31(j)). A linear objective of the expected uses under the conditions is not a
  request the program answers with a probability law: when a strictly positive flow meets the conditions its supremum over
  probability laws is a linear program's value, attained by one only when an optimal flow is anchored (VI.41). A fit at a size
  target is the closest derivation law at that size to the fitted grammar — the size tilt of the fit (VI.43).
- **G51.** IMPORT reads a safe table — a strictly positive subcritical stochastic grammar, or a weighted grammar whose
  named law is — exactly as a share vector at any charge, and reads nothing else. RECAST takes any caller's grammar or
  weight file to a safe table: the rows of its size-tilted reading at a size target — the named law of the table, its dead rules and productions dropped, scaled
  by the one `x` below the radius of convergence of the table's size series whose expected size meets the target — a
  proper, strictly positive, subcritical stochastic grammar that IMPORT then reads exactly. Within each size every odds
  between derivations is the caller's, and across sizes the odds move by `x^{n−n′}` alone (the stays turned down where
  `x < 1` and up where `x > 1`, nothing else changed); it is the closest to the table in relative entropy among
  all probability laws on derivations of that expected size; a reading that kept the odds across sizes too would be the reading at
  `x = 1`, and an input that finishes almost surely at infinite expected size has no finite-mean law keeping every
  odds. At its own expected size a subcritical grammar is recast to itself (`x = 1`) and a supercritical one to its
  law conditioned on finishing (`x = 1`; safe at every irreducible one, I.50), with the finishing probability
  reported; a critical one, a supercritical one keeping a critical cyclic component under the start, and an
  unnormalisable table are recast below their radius of convergence at the target the caller names, by default the
  unit base's expected length. The report names `x`, the radius and the expected sizes before and after. Only a table
  under which nothing finishes cannot be recast (Part I, I.27, I.31, I.38).
- **G68.** The flat base: the counting series is the least solution of its fixed-point system and is finite below the
  singular point; there the flat law — the rows that make every derivation of a size equally likely — is proper, strictly positive and
  subcritical, hence a share vector at every charge with closed-form shares at the unit charge; its derivation law is uniform within
  every size; its expected size is continuous and, where the start has derivations of two different sizes, strictly
  increasing in the parameter, so the parameter matching the unit base's expected size is unique, and the parameter
  rule below supplies it; where every derivation has one size, every parameter gives the same law; it is the exact
  import of the weighted grammar with one weight on every production, admitted below the singular point and refused at
  it (critical there, or no law at all) — the community's Boltzmann law; the parameter rule is total: the unit base's
  expected size is always reached below the singular point.
- **G52.** The share softmax at temperature `T` gives a safe grammar at every `T > 0`, equal shares as `T → ∞`, and a
  face only in the limit `T → 0`.
- **G53.** Share shrink toward any base grammar's shares keeps an a-priori safety margin depending on the shrink coefficient
  and the base.
- **G58.** Depth limits: the depth-indexed unrolling of an admissible grammar, restricted in one step along the
  productions the bound allows, is an admissible grammar whenever some derivation meets the bound (grow: height at most
  `K`; full: every node applying a terminal production at depth `K − 1`, the root at depth `0`; ramped: their union over
  a range, admissible when no bound of the range is refused), priced safely; its derivations are exactly the base
  derivations meeting the bound (for the ramped family, the pairs of a bound of the range and a base derivation meeting
  it); and as the bound grows the "at most `K`" grammar's pricing under a data-charge family at kept shares from every
  share vector (equal shares included) returns to the base pricing at the solver's geometric rate (under the re-based
  charge it need not: the reference instance's witness, VII.26(d)); the exact depth limit — the base given height at most
  `K` — is the constraint by the height automaton at its conditional share vector, and returns to the base under every
  family. The bottom-up height automaton at equal shares gives the same derivation set but a different pricing, which
  need not return to the base (stated witnesses, VII.26(b)).

**Countable skeletons (Part IX)**

Each on a countable skeleton (IX.D1) under the hypotheses its line states, in place of the opening line of this section;
a finite skeleton is the special case. These guarantees price and read; none installs a law.
  Their abbreviations: (RF), at every rule the shares divided by the charges have a finite sum; (PD), (RF) and an infinite
  sum of the charges along every infinite path of productions, each referenced by the one before (IX.D2); Fin, every rule
  finishes with probability one; FS, finite expected size at every rule; `frm_o`, the first-return mass at the rule `o`
  (IX.D5); FC, IC and SV at a rule, the law finishes from it with probability one at finite expected charge, does so at
  infinite expected charge, or does not (IX.D26); (Dn), some power of the mean matrix is, entry by entry, at least a
  positive multiple of one probability vector in every row (IX.49). Any other symbol is defined in the statement cited
  beside it.
- **G106.** The scaling symmetry: on every countable skeleton, at every charge and all unnormalised shares, the
  pricing equation reads a production only through its resistance `γ(p)/m_p` and its reference resistances `c_p(S)/m_p`,
  so scaling a production's share, charge and references together by `sc_p > 0` (with `sc_p c_p` natural-valued) leaves
  the fixed points, the least fixed point and the output rows unchanged, and moves what counts references: the charge
  per node, the mean matrix, the share scale and the charge and its floor (IX.1(a), (b)); whether the output finishes
  is not kept (a stated witness). Uniqueness of the solved charge is therefore a joint condition on charges and
  shares: a skeleton with no charge floor can be the same equation as one at the unit charge whose share scale is
  unbounded over the rules (IX.W3, IX.W37), and the resistance floor `inf_p γ(p)/m_p > 0` does not give uniqueness
  (IX.W38(ii)) (IX.1(c)).
- **G107.** The family of a law: on every countable skeleton with finitely many references per production, at every
  positive charge — no floor, no (RF), no reach, no irreducibility — every proper strictly positive law `Q` with every
  vector `y ∈ (0, ∞)^V` is a solved pair `(sp^y, y)` whose output at `y` is `Q`, and this is a bijection onto the solved
  pairs (IX.4(a)); its share scale `(d^γ_Q + M_Q y)/y` reads `Q` only through `(M_Q, d^γ_Q)` (IX.4(b)). For every `𝔰 >
  0` the points of share scale at most `𝔰` at every rule are exactly the `y` with `d^γ_Q + M_Q y ≤ 𝔰y`; they exist
  exactly when the discounted expected charge `Γ̄^{γ,𝔰}_Q` is finite, which is then the least of them, and the points of
  share scale `𝔰` are `Γ̄^{γ,𝔰}_Q` plus the cone of finite nonnegative `𝔰`-harmonic directions (IX.4(c)). The family
  gives neither existence nor uniqueness of a solved charge for given shares: over one share vector they can be empty
  (IX.W5) or a continuum (IX.W3, IX.W37, IX.W38).
- **G108.** The solved charge exists, and is unique up to share scale one: on every countable skeleton, at every charge
  and profile, the least fixed point `Γ̄_sp` is the least supersolution, finite below the structural bound at every
  productive rule, and positive under (RF), which finitely many productions at every rule or a per-rule charge floor
  give (IX.6). Under a charge floor a finite positive fixed point at shares of share scale at most one at every rule, a
  pricing output at `Γ̄_sp` with rows summing to one at such shares, and a law of finite expected charge each force a
  productive skeleton; without a floor a skeleton with no productive rule carries solved charges (IX.6(c); IX.W4). Under
  a charge floor, at unnormalised shares of share scale at most one at the rules that are not productive, `Γ̄_sp` is
  infinite exactly at those rules (IX.6(e)), and at share scale at most one at every rule every fixed point in `[0,
  ∞]^V` is `Γ̄_sp`, on every countable skeleton, productive or not; the floor is needed (IX.W101), and so is the share
  scale at a rule that is not productive (IX.W62) (IX.8(a)). On finitely many rules, each with
  finitely many productions, a positive charge has a floor, the least of its values, so at unnormalised shares of share scale at most one at every rule,
  every fixed point in `[0, ∞]^V` is `Γ̄_sp`, infinite exactly at the rules that are not productive; finitely many
  productions are needed (IX.W101) (IX.6(e)). On a productive skeleton under a charge floor it is the only fixed point
  finite and positive at every rule, at all unnormalised shares of share scale at most one at every rule; so it is at
  every profile under path divergence, and at any charge where it is finite and positive and its output's generations
  vanish (IX.8(a)–(c)); under path divergence, at shares of share scale at most one at every rule, the pricing output at
  every solved charge finishes on every countable skeleton, productive or not, and path divergence is needed for it even
  where the solved charge is unique (IX.8(b); IX.W15(g)). On a productive skeleton with finitely many rules under (RF),
  with no floor, it is the only positive fixed point and exact (IX.9), and on finitely many rules, productive or not, at
  a positive charge and unnormalised shares of share scale at most one at every rule, every fixed point in `[0, ∞]^V` is
  exact (IX.9(d)). On a productive skeleton of class WF under (RF) it is the only finite positive fixed point, component
  by component, and on class WF a solved charge at a positive charge and unnormalised shares of share scale at most one
  at every rule forces a productive skeleton (IX.10). On a productive skeleton under (RF) uniqueness is the agreement of
  the shorted and the open network (IX.11); with no (RF), at unnormalised shares and the other hypotheses of G109's
  joint bracket without a floor, it is the closing at every rule of the gap between that bracket's two ends (IX.11(b);
  IX.145(e)). It fails above share scale one under a floor with bounded charges (IX.W38; IX.8(d)). At a positive charge
  two solved charges are compared through one affine equation that both solve, and at unnormalised shares where the
  least fixed point is a solved charge the gap from it to another is a walk (IX.147), read on the rules a start reaches
  as well (IX.151); where the least fixed point is a solved charge, a solved charge at most a constant multiple of it
  outside finitely many rules is the least, and where the greatest is a solved charge, one with the greatest at most a
  constant multiple of it is the greatest; on a productive skeleton under (RF) uniqueness is that the secant walk stops
  almost surely from every rule, and the greatest over the least is identically one or unbounded; and where the bracket
  test holds there is at most one solved charge, with no productive skeleton and no (RF) asked (IX.148); at a positive
  charge and unnormalised shares the greatest fixed point is the potential of its own tangent map where it is a solved
  charge (IX.149). At a positive charge where the least and the greatest fixed point are solved charges, one production
  path of finite pass resistance, read above the greatest, and finite side conductance gives two solved charges, and on
  a productive skeleton under (RF) the condition reads the charge and the shares alone; it is not necessary (IX.150).
  Where the conductance series diverges at a rule, every solved charge takes the least fixed point's value there, at a
  positive charge where the least fixed point is a solved charge, or under (RF) (IX.152(b)). A solved charge is decided
  outside finitely many rules: at a positive charge and shares with a production of positive charge and positive finite
  share at every rule, two solved charges that agree at infinity are equal (IX.153); between a subsolution positive at
  every rule and a supersolution finite at every rule above it lies a solved charge, exactly one at a positive charge
  and unnormalised shares where the two agree at infinity (IX.154); on a productive skeleton where `Γ̄_sp` is positive
  at every rule the solved charges form a complete lattice, and where every rule has a production of positive charge
  nothing is missing between two ordered solved charges (IX.155). Where every production has at most one reference, on a
  productive skeleton, at a profile and under a charge floor, the reciprocal of the solved charge is, up to a scale, the
  probability that a branching process on the rules ever reaches a goal (IX.276).
- **G136.** The solved charge in the charge, and self-compensation on countable skeletons: on every countable skeleton,
  at all unnormalised shares, the least fixed point rises with the charge, is homogeneous of degree one and concave in
  it, and between two pricings at one rule the row identity and the harmonic-mean identity hold. Where it is a solved
  charge with a positive tangent margin — on finitely many rules where every rule has a production of positive charge,
  and on the bounded-charge profiles under a charge floor — a production made cheaper is drawn more often when its rule
  has another production of positive charge, and every rival of positive charge less, the proportional fall largest at
  its rule by a uniform gap. At a solved charge a share transfer toward the cheaper production lowers the solved charge;
  where moreover the tangent margin is positive and a positive multiple of the old solved charge lies below the new — on
  the bounded-charge profiles under a charge floor, and on finitely many rules under (RF) with the solved charge finite
  — the receiver is drawn more often and the giver and every other production of positive charge less. Toward the dearer
  production, on a productive skeleton with finitely many rules at a profile under (RF), the solved charge does not
  fall, its growth is strictly largest at the transfer's rule, the receiver is drawn more often and the giver less.
  At a solved charge and unnormalised shares all of this but the uniform gap holds at any tangent margin and with any number
  of rules, toward the dearer production where the new value at the transfer's rule is finite, and there every other
  production of positive charge at that rule is drawn more often too (IX.140).
- **G109.** The solved charge is bracketed: on a productive skeleton under a charge floor, the iterate from zero and the
  iterate from the structural bound bracket `Γ̄_sp` at every depth and, as the rule truncation does, converge to it, the
  iterate from zero at depth `n` reading at a rule only the productions of the rules within `n` references of it; the
  brackets close on `Γ̄_sp`, not on the output's expected charge, at a rate that need not be geometric (IX.12; IX.W1).
  On every countable skeleton, productive or not, under a charge floor at shares of share scale at most one, zero shares
  allowed, the brackets hold and the rule truncation decreases to the least fixed point at those shares (IX.12(a)); the
  share scale at most one is needed (IX.W38; IX.11(b), IX.145(e)(iii)). Without a charge floor, at a positive charge and
  shares of share scale at most one at every rule under (RF), for an indexing of the rules with finite levels, on every
  countable skeleton, productive or not, the rule truncation decreases to the greatest fixed point; (RF) is needed
  (IX.W102), and, of the shares, only that the share scale is at most one at the rules where the greatest fixed point is
  infinite (IX.W62), at unnormalised shares the rules that are not productive (IX.12(a)). Keeping part of every rule's
  productions brackets it as well (IX.145): with each rule's dropped productions replaced by one terminal production
  carrying their shares at a charge below theirs, positive and nondecreasing along kept families that increase and
  exhaust every row, the lower end rises to `Γ̄_sp` under (RF) at shares of finite share scale, with no productive
  skeleton and no charge floor. On every countable skeleton under a charge floor the rule cut kept without renormalising
  decreases to the least fixed point at shares of share scale at most one, zero shares allowed, and at shares that sum
  to one, zero shares allowed, the cut with its kept shares divided by their share scale converges to `Γ̄_sp`, at a
  profile with its rows at every rule where `Γ̄_sp` is finite, as does the rule truncation with its survivors' shares so
  divided (the cut and the truncation are readings of the charged operator, a rule with no kept production priced at
  `∞`, not masks or skeletons), and, on a productive skeleton, the productive rule truncation: the skeleton on the rules
  productive within the first `N` rules, each keeping the productions all of whose references are among them, their
  shares divided by the share scale of those kept productions (IX.12(d), IX.145(c), (d)). The joint bracket of the rule
  cut with the rule truncation holds it too, with a tail stop's charge positive and at most every charge of its rule,
  along kept families that increase and exhaust every row, at shares of share scale at most one at every rule, with no
  productive skeleton: under a charge floor, the lower end increases and the upper decreases to `Γ̄_sp` at every rule as
  both indices grow, and at each pair of indices the iterates of the upper system from `∞` decrease to its least fixed
  point (IX.145(e)(iv), (vi)); without a floor, at a positive charge and an indexing of
  the rules with finite levels, the lower end lies below `Γ̄_sp` and converges to it, and the upper end lies above the
  greatest fixed point and converges to it, with a common limit at a rule exactly where the two fixed points agree there
  (IX.145(e)(v)). On every countable skeleton, productive or not, at unnormalised shares, with a charge for the dropped
  productions below theirs and `ε` the tail ratio, the supremum over the rules of the dropped shares times `Γ̄_sp` over
  that charge, the lower end, under a charge floor at share scale at most one with that charge above a positive constant
  and `ε` finite, misses `Γ̄_sp` by at most the fraction `ε/(υ_min + ε)` of it, and the cut, under (RF), where `4ε ≤
  υ_min`, exceeds it by at most `4ε/υ_min` of it, and, for `ε < 1`, up to the exact threshold `ε < υ_min(1 − ε + ε²)` by at most `ε(1 − υ_min ε)/(υ_min(1 − ε + ε²) − ε)` of it (IX.145(g)). The charge floor is needed for the cut, the renormalised
  cut and its rows, and the productive rule truncation (IX.W3; IX.145(h)). Wherever III.6's modulus is positive — on
  finitely many rules under (RF) where the solved charge is finite at every rule, as on a productive skeleton, and
  where the solved charge is bounded under a charge floor — the iterates from zero and from a multiple of `Γ̄_sp`
  close on it geometrically, at the rate `1 − υ_min` (IX.12(c′)). Wherever `Γ̄_sp` is finite it is the potential of
  its tangent linearisation, and Newton–policy iteration from any finite supersolution stays a supersolution above
  `Γ̄_sp` and decreases to a fixed point, `Γ̄_sp` under a charge floor; from one below a finite multiple of a solved
  charge `Γ̄_sp` each step at least halves the relative error, floor or not (IX.13(a), (b), (d)). On a computable
  presentation with presented charge and shares the least fixed point is lower semicomputable at a positive charge and
  finite shares, and under a charge floor, at unnormalised shares of share scale at most one at every rule, it is
  computable, uniformly in the rule, on every skeleton — infinite exactly at the rules that are not productive, a
  computable real at every rule of a productive skeleton — its upper approximants the iterates from above; the floor
  is needed (IX.W93) (IX.12(a)). On a one-counter pattern with a share-homogeneous profile and charge, `Γ̄` solves a
  finite-order recurrence closed by the least fixed point at infinity, bounded with zero harmonic part on a productive
  pattern when every rule of a level has an interior terminal production, and growing at least linearly under a charge
  floor when none has; at a positive rational charge and unnormalised rational shares of share scale at most one, the
  same at every interior level, it is computable, uniformly in the rule, on a productive pattern or not (IX.14). At a
  positive charge and unnormalised shares the solved charges of a grammar and of its rule cut that agree at infinity
  are ordered, the grammar's below, and the pairing keeps the order both ways; under cut-output bounds common to all
  solved charges, finite and tending to one along the rules, the pairing is an order isomorphism from the grammar's
  solved charges onto the rule cut's (IX.156). At a charge with a production of positive charge at every rule and
  unnormalised shares, a frozen scheme whose frozen solutions are finite at every rule and positive on their finite
  sets converges to the solved charge its held value agrees with at infinity (IX.157(c)). Under (RF), for an indexing
  of the rules with finite levels, every solved charge is at most the limit of the rule truncation, and on finitely
  many rules, at every indexing, that limit is `Γ̄_sp` (IX.158(a), (c)).
- **G110.** Every profile prices a finishing law under a floor: on a productive skeleton with a charge floor, every
  profile prices a proper, strictly positive law that finishes almost surely, with `Γ̄ = d + MΓ̄`, its expected charge
  at most `Γ̄`, its expected size from `R` at most `Γ̄(R)/γ_min`, and the children of an `R`-node carrying, in
  expectation, `Γ̄(R)` less the charge per node (IX.15(a)–(d)); finishing fails without a floor (IX.W3; IX.15(e)). Every
  row moment of a priced law is `x(R)` times a profile average (IX.16(a)); on a productive skeleton with finitely many
  rules under a per-rule charge floor every output finishes at finite expected size, with IX.15(a)–(d)'s bounds at the
  least charge, its moments of the number of references bounded by the profile's (IX.16(b), (c)). A share profile is a
  softmax of share logits whose exponentials have a finite sum at every rule, the fibres the gauge orbits, and every
  such softmax prices as a profile does; the floor, not the softmax, carries safety (IX.139; IX.W5). On every countable
  skeleton a proper strictly positive law is an output at a floored charge iff it has finite expected size; an
  irreducible one is the output of a finite positive fixed point at some positive charge iff `Gr_Q < ∞`, which does not
  give finishing (IX.20; IX.W12).
- **G111.** Park certificates of finite expected charge: for a proper strictly positive law at any positive charge, a
  positive `y` with `y ≥ d^γ_Q + M_Q y` is exactly a point of its family of share scale at most one at every rule; one
  exists iff the law has finite expected charge, the least being that expected charge; under a charge floor each is a
  pricing with output the law; the children of an `R`-node carry, in expectation, at most `y(R) − d^γ_Q(R)` of `y`; on
  a productive skeleton a finite positive `y` with `M_Q y ≤ y` on a communicating class certifies local extinction
  there; finishing has no such certificate (IX.W13) (IX.17). On a productive skeleton under a charge floor the
  certified share sets are convex, closed under per-rule assembly and priced below `y` with zero harmonic part; their
  union, the bounded-charge profiles, is convex too, is entered by checkable per-rule conditions and not closed under
  assembly (IX.W27), has `ρ_∞(M_sp) < 1` at charges in `[γ_min, γ_max]` (IX.19), and is open in the uniform metric
  (IX.18). On finitely many rules under a per-rule charge floor every mixture and per-rule assembly of profiles is exact
  with `ρ(M_sp) < 1`, and on a productive skeleton under a charge floor it prices a law that finishes at finite
  expected size (IX.18(g), (h)).
- **G112.** The chart reads every law of finite expected charge once: on a productive skeleton under a charge floor, the
  profiles price exactly `Lfc_γ`, and on the exact profiles pricing is a bijection onto `Lfc_γ` inverted by the exact
  read-off, `rtr` retracting every profile onto the exact ones; comparable charges have one image; no spectral number
  of `M_Q` decides membership or exactness, and the law alone does not decide exactness, one law being priced by an
  exact profile and by others that are not; equal contributions hold on the exact profiles only (IX.W2) (IX.23). With
  charges in `[γ_min, γ_max]` the chart restricts to a bijection from `𝔗_γ` onto the laws with `ρ_∞(M_Q) < 1`
  (IX.26(a)). With finitely many rules every profile is exact (IX.9(d)), and on a productive skeleton under a per-rule
  charge floor the chart is a bijection onto the laws with `M_Q`, `d^γ_Q` finite, `ρ(M_Q) < 1` (IX.27); on class WF
  every solved charge at share scale at most one is exact, and so is every profile with (RF) (IX.28(a));
  a rank-decreasing skeleton is productive, its charged operator has
  exactly one fixed point at every charge, and at every positive charge, without a floor, the chart is a bijection
  from the profiles at which `Γ̄_sp` is a solved charge onto `Lfc_γ`, from all profiles under a floor (IX.28(d)); a
  class-constant profile at a positive class-constant charge on a finite partition is exact, on a productive
  skeleton or not (IX.28(b)). On a productive skeleton `Lfc_γ` is closed under geometric mixture and escorts at `β ≥ 1` (IX.30).
- **G113.** The harmonic datum: at every fixed point `x` finite and positive at every rule, `x` is the output's expected
  charge `y` plus a finite nonnegative harmonic function `𝔥 = lim_n M^n x`; the spine stops with probability `y/x` and
  escapes with probability `𝔥/x`, and `𝔥 = 0` iff it stops almost surely (IX.21(a), (b)); a positive least killing,
  among other clauses, gives `𝔥 = 0` (IX.21(c)), and so does the finishing of the root-choice law, at every fixed point
  and charge, with no converse (IX.22). On a productive skeleton under a charge floor `sp ↦ (P_sp, 𝔥_sp)` is a bijection
  from the profiles onto the pairs of a law in `Lfc_γ` and a finite nonnegative `M_Q`-harmonic function (IX.24); from a
  rule from which `M_Q` reaches every rule, these functions are, one to one and as a cone, the finite measures on the
  law's extreme escape directions (IX.24(b)); where `𝔥 > 0` the shares are `1 − esc` times the exact read-off of the law
  plus `esc·Q^sb_𝔥` (IX.25(b)–(d)), and, from such a rule, the exact read-off's part plus the integral of the
  size-biased laws at the extreme escape directions against the spine's escape law (IX.25(c)); the inexactness residual
  from a start vanishes iff the profile is exact on its reach (IX.29). Without a floor one profile carries a continuum
  of exact solved pairs with distinct laws (IX.W3).
- **G114.** The spine: at every fixed point `x` finite and positive at every rule, the spine's Green function is
  `Gr_{P_x}(s, ·) x/x(s)`, its stopping mass from `s` is `y(s)/x(s)`, its defect the escape probability, and the
  charge-pointed finite derivations have mass at most `y(s)`, equal where the output finishes from `s`; its root choice
  given stopping is the exact read-off of the output (`rtr(sp)` at the least fixed point) and given escape `Q^sb_𝔥`,
  so on a productive skeleton the shares are the spine's root choice given stopping, at every rule, exactly when `𝔥 =
  0` at every rule; the stopping time has a geometric tail when `𝔨_x > 0`, and on a productive skeleton with finitely
  many rules under a per-rule charge floor the killing is bounded below (IX.31(a)–(e), (g)). The spine's path from `s`
  escapes with probability `esc(s)`, stops with probability `y(s)/x(s)` and is alive after `n` steps with probability
  at most `(1 − 𝔨_x)^n`, and a harmonic function of its kernel finite at `s` is a martingale along it (IX.31(h)). From
  a rule from which the output's mean matrix reaches every rule, the escaping spine converges almost surely, from
  every rule, to an extreme escape direction, its escape law the escape measure of the harmonic part with density
  `𝔥^𝔢/x`; on IX.W11 it escapes toward plus and toward minus infinity with the masses of the two atoms (IX.31(f)).
  Under a charge floor the pointing table has tree total `y(s)` and root row `rtr(sp)`, and with a finite
  size-weighted total and a named law of finite expected charge on the live part of the copy it is a draw law priced
  on the live part by exactly one exact profile, nothing formed or installed (IX.32). On a single-shift one-counter
  pattern, at any profile and charge, nonpositive share drift at every interior rule gives `𝔥 ≡ 0` (IX.33).
- **G115.** A countable grammar is read at a finite core rule set: on a countable skeleton with finitely many references
  per production, at a core rule set `V_0` with a block at every core rule (a productive skeleton gives one; IX.W75 has
  none) and a proper law `Q`, the grammar inlined onto `V_0` (finitely many rules, one production per block, the
  accumulated charge) is the limit of G76's inlining, one lift and one mask per depth, depending only on the set
  inlined; cutting at the core-rule nodes is a bijection of finite derivations keeping probability and accumulated
  charge, an infinite derivation having a cut image exactly when every piece is finite, an infinite piece being the
  unfinished mass; the finishing probabilities on `V_0` are the inlined grammar's, and so are the expected charge, the
  expected size and the tree-law visitation when the inlined rows are proper (IX.34(a)–(c)). At a positive charge, at a
  profile and a finite positive fixed point `x` whose output has row mass one on `V_0` — at `Γ̄_sp` on a productive
  skeleton under a charge floor — `x|_{V_0} = (diag ms^{V_0} − M^{V_0})^{−1}d^{V_0}` with `ms^{V_0} ∈ (0, 1]`, the
  deficit is the spine's escape before `V_0`, and the profile is exact on `V_0` iff `ms^{V_0} ≡ 1` (IX.35(a), (b)).
  Shares off `V_0`, the dial and the direction of escape are not carried (IX.34(e), IX.35(f); IX.W44, IX.W47, IX.W11).
- **G116.** Finishing splits at the core rule set into a mean half and a block half: for a proper strictly positive law
  on a productive skeleton (a rule may have infinitely many productions; reach is not used), `q(o) = 1` iff `em_{{o}}(o)
  = 0` and `frm_o ≤ 1`, and at an irreducible mean matrix the law finishes iff `rm_{V_0} ≡ 1` and `ρ(M^{V_0}) ≤ 1`, at
  every core rule set (IX.37(a), (b)); the unfinished mass is not a function of the means (IX.37(e); IX.W13). Six tables
  of finitely many numbers at `V_0` hold these readings: the core-rule means decide, rule by rule and at a reducible mean
  matrix too, whether a core rule `o` is met from itself at infinitely many depths with positive probability: iff its
  class block in `M^{V_0}` has an infinite entry or spectral radius above one. From another start this need not be `o`'s
  own class: with row mass one at the start and at the core rules from the start to `o`, both ends included, it is iff the
  class of one of those core rules is of that kind; where the row mass is below one two laws can share both tables and
  differ. At an irreducible mean matrix the core-rule
  means and the row mass decide finishing; the block moments with them give the expected charge on `V_0`; and
  the share scales of all the core rules (under a floor) decide exactness on `V_0` and on every rule `V_0` reaches
  (IX.38).
- **G117.** The least share scale is read by class of charge: at a proper strictly positive law with irreducible mean
  matrix on a productive skeleton with finitely many productions at every rule it is `ρ_loc` at nonnegative functions in
  place of the charge (attained at a finite rate; a reading outside the admissible charges of I.D4) and at positive
  charges (at a finite rate, attained iff R-transient), `ρ_glob` at floored charges (at a finite rate, attained iff `Σ_k
  ρ_glob^{−k}M_Q^k𝟙 < ∞`, the unit charge realising it) and `ρ_∞` at bounded solved charges (never attained); the
  supremum of I.43(e)'s lower bracket over bounded solved charges is `ρ_1c`, and `𝔰*_PD ≤ ρ_glob`, and with at most `bd`
  references per production, `ρ_1c ≤ 𝔰*_PD`, each strict on a witness (IX.41; IX.W26, IX.W42). On a productive
  skeleton, which it needs (IX.W62), at a proper strictly positive law and every rule `o`, the mean matrix irreducible or
  not, `o` is met at infinitely many depths from itself with positive probability iff `ρ_loc(o) > 1` iff some finite
  sub-skeleton has local rate above one at `o`; at an irreducible mean matrix this is one answer for every rule and
  every start (IX.42). At any law and rule `o`, `max(ρ_loc(o), ρ_blk(o)) ≤ ρ_glob(o)`, with equality at finite block
  means (IX.43). On a productive skeleton with finitely many rules and any number of productions at each rule, at a
  proper strictly positive law, `q ≡ 1` iff `ρ(M_Q) ≤ 1`, with `ρ := ∞` at a component carrying an infinite
  in-component mean, and exhaustion fails (IX.40; IX.W7(ii)).
- **G118.** The dial is a discounted root choice and a pricing of the depth-unrolled skeleton: at a proper strictly
  positive law and `𝔰` with finite discounted expected charge, the read-off at share scale `𝔰` is the root production of
  a derivation pointed at one node with mass `γ(p_u)𝔰^{−(depth(u)+1)}`, on `G^{[∞]}` where `Q` does not finish
  (IX.46(a)); the level-scaled fixed points of `G^{[∞]}` are those at the unnormalised shares `𝔰sp′`, and under a charge
  floor at `𝔰 ≤ 1` its least fixed point at level `0` is the discounted expected charge (IX.45(a)). In class T, `ρ_glob
  = ρ_∞ = ρ_pf` at every rule; class D is closed under the dial's thinning at `𝔰 ≥ 1` (IX.44). The dial is not carried
  by inlining: inlining one reference on a finite skeleton carries the discounted expected charge at share scale one
  only (IX.45(e)). At charges in `[γ_min, γ_max]` exhaustion (without boundedly many references per production)
  and the orders fail (IX.47(b), (c); IX.W29, IX.W15(c), IX.W22).
- **G119.** The dial reaches its limit at a rule (IX.D33) where the charge-biased root law converges: at a proper law on
  a skeleton with finitely many productions at every rule, at charges in `[γ_min, γ_max]`, at a rule where `ρ_glob` is
  not attained, the read-off tends, as `𝔰 ↓ ρ_glob`, to the limit of the depth-`k` charge-biased root law wherever that
  limit is a row, convergence production by production sufficing where `ρ_glob` is positive, as at an irreducible mean
  matrix (IX.48(b)); at such charges, under a bounded Perron vector of finite root and (Dn), class D among them, it
  tends uniformly to the size-biased production law's shares, I.43(d) holding with `sup` (IX.49); at a light-block law
  `ρ_glob = ρ_loc`, never attained, and the read-off converges at every rule to the dial limit `Q^sb_{h_o}`, `M_Q h_o
  = ρ_loc h_o`; class D lies strictly inside (IX.50(a), (b), (e); IX.W45). At every inexact profile the stop–escape
  decomposition carries the size-biased formula `Q^sb_𝔥`, at a law not on the wall (IX.52(a)); at a critical proper
  strictly positive law on a finite skeleton, with `k ≥ 2` maximal critical components at a rule, the limit points of
  the read-offs along safe laws approaching it are exactly the hull of `k` rows (IX.52(c)).
- **G120.** The facts of the dial and of VI.36–VI.38 on a finite skeleton that do not carry: the least share scale can
  be attained inside the chart's image (IX.51; IX.W16); at a law whose rows all have one mean number of references `r <
  1`, at a constant charge, the limit of the dial's unnormalised shares falls short of share scale one by `1 − r`, and a
  size tilt can end at an interior safe law (IX.53(a), (c); IX.W9), with boundedly many references per production as
  well (IX.55(e); IX.W15(c)); VI.36(b)'s critical limit fails in the product topology, VI.37's normalisation is infinite
  at every skeleton with infinitely many rules under a floor, and the product-topology closure of the safe laws lies in
  `{ρ_loc ≤ 1}`, and is all of it where every rule has a terminal production, not in general (IX.55(a), (c), (d);
  IX.W32, IX.W70).
- **G121.** A law's phase on countable skeletons is one of eight cells: for a proper strictly positive law with
  irreducible mean matrix on a productive skeleton with finitely many productions at every rule, the cells by `ρ_glob`
  and its attainment, `ρ_loc` against one and finishing are disjoint, exhaustive and nonempty (IX.58(a), (b)); the share
  scales read exactly five classes, the charge tilt adds the finishing bit, and neither tells cell 7s from cell 7n, strong local survival from every rule or not (IX.D25)
  (IX.59(a), (b)); at `{o}` the cells are read off `(ρ_loc, frm_o(1))`, the unfinished mass and the block data, each
  possible combination occurring (IX.59(c), (d)). Survival forces `ρ_1c ≥ 1`; with at most `bd` references per
  production, `ρ_1c > 1` forces survival; at `ρ_1c = 1` no criterion reading only `M_Q` decides finishing (IX.60(a),
  (c); IX.W13); at `ρ_loc ≤ 1` finishing is the open-block bit (IX.61). Every such law, on a productive skeleton or not,
  has a sound and complete certificate system for its cell, cells 7s and 7n taken together, checked rule by rule
  (IX.69).
- **G122.** Classes on which finishing is read by the means: under a hub floor at `o`, at a strictly positive law at
  which every rule can finish, `q_R = 1` iff `frm_o ≤ 1` at every rule reachable from `o`, cell 5 is empty, and where
  the mean matrix is irreducible as well so are cells 4 and 6 (IX.62(a), (c); IX.W17); in class T,
  `ρ_pf < 1`, `= 1`, `> 1` are
  finite expected size, finishing at infinite expected size, and `q < 1` everywhere with `W_n → W` in `L²`, each
  hypothesis needed (IX.63; IX.W14, IX.W15(b)); on a chain with at most `bd` references per production and a stop
  floor, finishing from a rule iff the series of reciprocal mean products from it diverges (IX.64(a); IX.W63); at a
  strictly positive law-homogeneous one-counter law with one rule per level and an irreducible mean matrix, finishing
  iff `ρ_glob = max(ρ_loc, mp_min) ≤ 1` at a nondegenerate interior, on a productive skeleton or not, and, on a
  productive skeleton, iff `ρ_loc ≤ 1` and `mp′(1) ≤ 0` at a degenerate one; at a degenerate interior a productive
  skeleton and a strictly positive law are each needed, at a nondegenerate one a strictly positive law (IX.65; IX.W30,
  IX.W86–IX.W88); on a productive skeleton with finitely many rules per level, and with no irreducible mean matrix, the
  criterion is read class by class, and at rows that converge as the level grows the term of order `1/n` decides in the
  cases that IX.65 names where the limiting mean has the value one (IX.65; IX.W269); in class WF with finitely many
  references per production every pricing output at share scale at most one finishes, with no floor, no (RF) and no
  productive skeleton, and on a productive skeleton, which it needs (IX.W62), a proper strictly positive law has
  `q ≡ 1` iff `ρ(M_Q|_C) ≤ 1` at every component, with `ρ := ∞` at an infinite in-component mean (IX.66).
- **G123.** The charge-tilted reading: for a proper strictly positive law on a productive countable skeleton, `γ > 0`,
  `0 < x < 1`, the charge tilt `Q^{(x)}` is proper, strictly positive, finishes almost surely, with expected charge at
  most `1/(e(−ln x)L_x(R))`, whether `Q` finishes or not; under a charge floor the chart reads it off exactly (IX.67(a),
  (b)). As `x ↑ 1`, `L_x → q` and every rule falls into exactly one of FC, IC, SV; FC is finite expected charge under a
  floor or (PD), not without one (IX.67(c); IX.W3); the tilt reads global survival only. It installs nothing.
- **G124.** The conditioned law: at every proper strictly positive law on a productive countable skeleton `Q_fin` is the
  charge tilt at `x = 1`; at a positive charge the tilted chart is injective on the laws that finish and, with `q`
  added, on all (IX.70). In class D with `ρ_pf > 1`, `Q_fin` has finite expected size with a geometric sup-norm
  contraction and, at a strictly positive law, is safe and, at charges in `[γ_min, γ_max]`, the pricing output of
  exactly one exact profile (IX.71); off class D it can have infinite expected size (IX.W19), and class D is not closed
  under conditioning (IX.72; IX.W24). At a lumpable law on a skeleton with finitely many productions at every rule at
  which every rule can finish, with irreducible quotient of spectral radius above one, I.50(a), (b), (d), (e) hold
  through the quotient; "exactly one" holds only on the exact profiles, IX.W18's conditioned law being priced by a
  two-dimensional quadrant of profiles (IX.73; IX.W18).
- **G125.** The program's depth limits and conditioning as a constraint: as the cap grows, the exact depth limit
  converges in total variation to `Q_fin` at every law under which the start can finish, and so does its expected
  charge; its copies' rows do not move; under a floor, at unnormalised shares of share scale at most one, it returns
  the pricing output itself from every start, on a productive skeleton or not (the output's rows sum to one, and it
  finishes, at every productive rule, and its row at any other rule is the zero row), and at a profile its expected
  charge tends to the output's expected charge; on a productive skeleton under a floor the grow grammars' derivation law tends to
  that of the priced law and their expected charge to the solved charge `x(s) = y(s) + 𝔥(s)`, the productive skeleton being
  needed (IX.W60): on every countable skeleton under a floor at a profile the grow values tend, at a productive rule,
  to the least fixed point of the restriction to the productive part at KEEP, at most `Γ̄_sp` and strictly below it
  where the rule has a production referencing a rule that is not productive, and are `∞` from the first level on at a
  rule that is not productive. Without a floor, at every charge and shares of share scale at most one at every rule,
  the grow grammars' least fixed points from a productive start have limit superior at most the greatest fixed point;
  they can tend to the greatest fixed point (IX.W3), or strictly between the least and the greatest (IX.W103), or to
  nothing (IX.74). Conditioning on finishing is CONSTRAIN by the uncapped height automaton, of class WF, cost `−ln
  q(s)`, as by every automaton all of whose states accept (IX.75). The ramp's stage law is the conditioned law with a
  size class in the place of "finite". The untruncated ramp, at a base that finishes with finite expected charge and with finitely many productions at every rule, is read off at exactly one exact profile of the counter skeleton, and
  capping the counter forgets to the same members but is no law lumping (IX.76; IX.W76).
- **G126.** Inlining onto a finite core rule set to its limit is one lift and one mask per depth and depends only on the
  set inlined; KEEP gives each block the product of its shares, at row mass `1 − em^sp_{V_0}`, and LAW the exact
  read-off (IX.77; the limit is IX.34(a)); no finite sequence of inlinings removes a unit cycle, and the limit of the
  doubling inlinings of `R → ⟨R⟩ | a` is a rule with countably many productions (IX.80); grouping and factoring to the
  limit give a binary form that inlining onto its original rules undoes, up to isomorphism, on every countable skeleton
  (IX.79(a), (b)). Along every merge the pricing is pulled back, and a share-consistent profile pulled back along a
  merge onto finitely many rules is exact, and bounded on a productive skeleton, which boundedness needs
  (IX.81; IX.W62); a finite grammar's uncapped counter, height and Laps annotations are class WF, its refinement by a
  value share vector exact by lumping (IX.83); a named law of finite size-weighted total under a floor and a ceiling is
  read off at exactly one exact profile, so a door's "exactly one share vector" reads "exactly one exact profile"
  (IX.85); bounded blocks and boundedly many references per production give a finite-type process with Part I's
  finishing criterion and linear certificates (IX.82); a lap is a block of the inlining, and the stay row the inlined
  row conditioned on the laps exactly when they carry the stays' mass (IX.86(a)); unions and the assembled route carry
  (IX.87).
- **G127.** Where structure changes stop on countable skeletons, each with its witness: a rule with infinitely many
  productions has no equal shares, so EQUAL, the re-base and the shrink toward equal shares do not exist and the product
  keeps LAW and GIVEN (IX.88(a)); taking the binary form of a rule with infinitely many productions can create the escape (IX.W1), several solved
  charges when helper charges are carved from the originals (IX.W3), or an infinite expected charge (IX.W57(c))
  (IX.79(c)); no lift ceiling survives countably many lifts (IX.88(c)); Laps' forced law can finish at infinite expected
  size where every rule has finitely many productions (IX.W52) and the ramp needs infinitely many sizes (IX.86(b), (c));
  the Diversity charge has no export vector on the plain chain (IX.87(c)); VII.26(c)'s route (IX.W2), finite windows
  (IX.W8), finitely many parses (IX.W15, read on its derivations) and RECAST's default target (IX.W2) fail, the size
  bounds name no finite number at infinitely many states, and rejection needs a truncation at a law that does not
  finish (IX.84(c), IX.88(g)–(j), (l)).
- **G128.** At a profile and a finite positive fixed point `x` of its pricing, with priced law of expected charge `y ≤
  x`: every row identity of Part II's standing clause carries at one rule wherever its sums converge, and Part II's
  statements about the law itself are sorted clause by clause; on a productive countable skeleton under a charge floor,
  every clause naming the solved charge as the law's expected charge holds at the exact profiles, and at every profile
  at the read-off of the priced law `(rtr(sp), y)`, which is the re-chart (IX.89). On a productive skeleton, which it
  needs (IX.W4), `Lfc_γ` is closed under geometric mixing (IX.89(g)). The additive contract holds in `[0, ∞]` with the
  tree-law visitation at every law read on its tree, and with the visitation on finished derivations at every finishing
  law; a solution of the visitation equation finite at every rule is the tree-law visitation, its least solution, plus
  an invariant measure, not unique (IX.W12) (IX.90); `N > 0` with finite rule totals whose count frequencies are the
  rows of a proper law `Q` is the expected uses on finished derivations of a law that finishes from the start iff it
  conserves flow from the start, `Q` finishes and `N`'s rule totals are `Q`'s visitation, and the finished uses of a law
  that does not finish never conserve flow from the start at a finite total there (IX.91). Discovery is sublinear at
  every law that finishes from the start while the discovery exponent can be one at a safe law, counting regularity can
  fail, and an acyclic skeleton need not be degenerate (IX.W57, IX.W58) (IX.93(a)–(d)).
- **G129.** Finished derivations from the start, drawn from the priced law of a profile `sp_true` that finishes from the
  start, identify on the visited rules the law, its expected charge, its expected uses and `rtr(sp_true)`, which is
  `sp_true` there exactly when `sp_true` is exact there; where more than one profile prices that law they leave open
  the harmonic part, the solved charge, the escape probabilities and the point of the chart's fibre (IX.92(a), (e)); from independent draws the plug-in converges almost
  surely to `rtr(sp_true)` at every visited rule of finite expected charge, whatever the expected charge from the start
  (IX.275(d)), and there the pooled estimator converges in probability (IX.275(e)), and almost surely where the rules it
  references are covered as in IX.275(f), so wherever they are finitely many. The count system at the
  expected uses has that fibre as its solutions, unique iff the harmonic cone is `{0}`, while a finite corpus's stays
  unique (IX.92(b)); counts converging at every production need not fix the plug-in's limit (IX.W54) (IX.92(d));
  the counts of finitely many finished derivations from the start, converging per draw at every production to the law's
  expected uses, at a charge with a charge floor and a finite expected charge from the start, do exactly when the charge
  per draw converges to that expected charge (IX.275(a)). Shares fitted from finitely many finished derivations price
  their relative frequencies, on every countable skeleton, and always finish; so do shares fitted from finished runs of a
  program with several outlets on its returnable pairs, where the frequencies at its vertices need not (IX.272). A
  base profile with share at least `c_term` at a terminal production of every rule makes every mixing step exact, and
  bounded where those productions' charges are bounded; a solved-charge target names the solved charge, not a law's
  expected charge; a count target names a law (IX.94).
- **G130.** At a profile and a fixed point of its charged operator positive at every rule, a production referencing a
  rule at which the fixed point is infinite keeps its share at probability zero; where the fixed point is finite it
  splits into the law's expected charge, the potential of the phantoms' share and the harmonic part, the spine's three
  fates, with the production-count-kept mask and, on a productive skeleton under a charge floor, inlining onto a
  finite core rule set as instances (IX.95(a), (b)); at every fixed point `x` in `[0, ∞]^V`, at every charge and
  unnormalised shares of share scale at most one at every rule, `x` is at every rule the expected charge of its
  pricing output plus the potential of the unpaid share — the share scale's deficit and the phantoms' share together —
  plus the harmonic part, each read in `[0, ∞]`; at a profile, at `Γ̄_sp`, the unpaid share is the phantoms' share,
  and `Γ̄_sp` is the expected charge plus the harmonic part at a rule exactly when the potential of the phantoms
  vanishes there, which under a charge floor fails at every rule that is not productive; off a profile the phantoms'
  share alone does not close the split (IX.95(e); IX.W60, IX.W94). On finitely many rules, each with finitely many
  productions, at a positive charge and unnormalised shares of share scale at most one at every rule,
  productive or not, `Γ̄_sp` is the expected charge plus the potential of the unpaid share, with no harmonic part;
  on every countable skeleton, at a positive charge and shares of share scale at most `r < 1` at every rule, every
  vector finite at every rule has harmonic part zero and is its output's expected charge plus the potential of the
  share scale's deficit (IX.95(e)). At the edge of the share simplex a production of share zero is deleted: at shares
  vanishing off a set holding a production at every rule the least fixed point is the mask's to that set, at every
  charge; on finitely many rules, each with finitely many productions, at a positive charge, productive or not, along
  shares converging at every production to finite shares with a production of positive share at every rule and share
  scale at most one, the least fixed points converge at every rule in `[0, ∞]`, and the pricing outputs at every rule
  where the limit is finite; and at unnormalised shares of share scale at most one, as the charges of the productions
  outside a kept set holding a production at every rule tend to `∞`, the kept charges fixed, the least fixed points
  and the pricing outputs converge likewise to those at the kept shares, the production count kept (IX.95(f)). At a
  finite positive fixed point the profile at a rule is the mixture, by the spine's stop and escape probabilities, of
  the exact read-off and a size-biased formula at the harmonic part (VI.37(a)'s, at a law that is not critical), and
  over every decomposition of the harmonic part a barycentre of the exact read-off and their size-biased formulas, the
  coefficients summing to the escape probability; from a rule from which the output's mean matrix reaches every rule,
  the cone of its finite harmonic functions is the finite measures on the extreme escape directions, and the profile
  is the barycentre of the exact read-off and the size-biased laws at those directions with the spine's escape law as
  coefficients; inlining onto a finite core rule set maps the chart's fibre by a linear projection that need not be
  injective (IX.W11 at `{R_0}`: two points of the fibre with one reduced profile) (IX.96). The greatest fixed point
  brackets every fixed point with the least, and is finite on a productive skeleton; there they agree under a floor,
  (PD) or (RF) with vanishing generations, and without a floor can differ by a continuum of exact fixed points
  (IX.W3); under (RF), where the conductance series diverges at a rule they agree there (IX.152(b)); the law at the
  greatest fixed point finishes on IX.W3 at `bs = 1` and need not finish (IX.W15(g)); under a charge floor, at
  unnormalised shares of share scale at most one at every rule, they agree on every countable skeleton, productive or
  not, the least infinite exactly at the rules that are not productive (IX.98(a), (b); IX.6(e)).
- **G131.** At a proper strictly positive law with irreducible mean matrix on a productive skeleton with finitely many
  productions at every rule, one bit — survival with a finite core rule set visited at finitely many depths — is
  independent of the core rule set and positive from every rule or from none; it decides finishing at local rate at most
  one and strong local survival above it, and is no function of the mean matrix and charge per node, on which every
  share scale depends (IX.W13, IX.W14, IX.W49) (IX.100). At a proper law with finitely many references per production
  the tree system's fixed points are the means of the multiplicative `[0, 1]`-valued functionals, each conditioning the
  law, and can be more than two, a continuum (IX.W18, IX.W19, IX.W21) (IX.101). On a finite skeleton at a proper law,
  zero entries allowed and the components read along the productions of positive probability, they are finitely many exactly when no component makes one reference into itself at every
  production of positive probability, and the families of dead components list them (IX.101(d)). The read-off at a rule
  can have no dial
  limit (IX.W59) (IX.102(c)). On a finite skeleton read as countable, at a positive charge and a proper strictly
  positive law, the global rate at a rule is the spectral radius of the law on what the rule reaches and the dial limit
  exists at every rule; at a rule of a cyclic component whose block radius is largest within its reach it is the
  size-biased production law at that component, which at every critical component of a law with spectral radius at most
  one is the profile of VI.38(a)'s share vector; elsewhere it can depend on the charge (IX.102(e); IX.W113); for a law
  light-block at a rule `o`, at charges in `[γ_min, γ_max]`, the wall constant at `o` is `ρ_loc` times the block charge
  series at `1/ρ_loc` over the mean age of its blocks (IX.103(b)).
- **G132.** A rule with infinitely many productions has no profile with equal shares: the centre, the unit and flat
  bases and the equal-share pricing do not exist there, and infinitely many terminal productions give infinitely many
  derivations of size one (IX.111). An enumeration stands in for the centre (equal shares on the choice chain of a
  rule's terminal productions, at the unit charge, price a geometric law in that order), and the maximum-entropy family
  has no member on a rule of bounded charges with infinitely many productions whose referenced totals are bounded below
  (IX.105(b), (c)). At a law of finite expected size and finite expected charge, read over a binary form's finished
  derivations, some binary form with helper charges between a positive floor and a ceiling has finite expected charge
  iff the row entropies weighted by the expected visits sum finitely — on finitely many rules, iff every visited row has
  finite entropy — and the law needs no positivity; a row of infinite entropy costs infinitely many helper rules per
  visit in expectation; infinite entropy forces row exponent one (IX.106(a), (c)). A law on a face is read on its
  preconditioned support as at finite size (IX.108).
- **G133.** At every proper law on every countable skeleton the finishing probabilities are the tree system's limit
  from zero and lie below every supersolution, finite expected charge has Park induction, and I.46, I.52(a)–(c) read
  on the tree, and I.55(a)'s martingale at every finite nonnegative eigenvector of positive finite eigenvalue hold
  verbatim (IX.110). In class D the mean matrix is R-positive with a summable left eigenvector and the phases are Part
  I's three (IX.114); Kolmogorov's estimate, Kesten's limit, Yaglom's law, the size law in tail form, Harris and
  Kesten–Stigum with fixed points exactly `q` and `𝟙`, and the subcritical survival law hold, the coordinate reading
  the threshold, the Perron direction and the pairing with the charge per node, and not the second-moment constant
  (IX.W91) (IX.115); a law carrying a fixed fraction of another's probability on every production keeps (Dn), and the
  finishing floor under boundedly many references per production (IX.116); lumpable laws carry their forms (IX.113);
  chains with at most `bd` references per production carry Kersting's two-sided depth bound, finishing or not, with
  constants depending on `bd` alone (IX.117); at a rule whose block law is proper and critical, with leaf variance in
  `(0, ∞)` and a finite mean block size, the size tail is `√(2𝔼|𝔟|/(π vr)) n^{−1/2}` (IX.119(b)). Off these classes
  limit laws vary in a phase, with an infinite `𝔼[ξ log ξ]` Kesten–Stigum's limit and the subcritical constant can
  fail (IX.W90), and the depth tail needs the block depths (IX.112, IX.119(a), IX.120). A nonnegative kernel on a
  countable set has a Martin reference exactly when its Green kernel is finite, and then one positive at every state
  and of finite total mass, at which a given function finite at every state has finite reference mass; with a Martin
  reference the kernel has a compact metrisable Martin compactification; when the kernel is substochastic, its chain,
  where it survives, converges to the boundary from every initial measure, the law of the limit from a state having
  explicit atoms on the states and boundary mass the survival probability and, at a reference of finite mass, a
  density; the harmonic functions of finite reference mass are, as a cone, the finite measures on the minimal Martin
  boundary, an excessive function of finite reference mass adding atoms on the states; the minimal harmonic functions
  of reference mass one are the kernels of its points; the surviving chain, when its survival probability has finite
  reference mass, and the `h`-process of every harmonic `h`, finite and of finite reference mass, converge into it,
  the law of the limit having a density against a representing measure; and a Doob transform by a positive finite
  function carries the Martin kernel, the reference, the compactification, both boundaries, minimality and, under a
  Martin reference, the representing measures of the harmonic functions that are finite and of finite reference mass
  (IX.130–IX.138).
- **G134.** What can be certified and computed. For a least fixed point, upper bounds have complete Park certificates,
  strict lower bounds finite ones (for a rule-local system with finitely many productions at every rule) and non-strict
  lower bounds graded ones, so Fin and ¬FS have graded certificates; where every rule can finish, finishing has a sound
  and complete population certificate, additive ones are incomplete, and at finitely many rules, which are needed
  (IX.W97), a product form forces `ρ(M_Q) < 1` (IX.121); no compact single-vector certificate is complete for Fin or ¬FS
  among the strictly positive laws (IX.W15), while on a productive skeleton with finitely many rules and finitely many
  productions at every rule the normalised superharmonic vector is complete for Fin among them, the productive skeleton
  being needed (IX.W62) (IX.122). On chains built from a set of event stages, one chain for each question, finishing reads that the set is infinite,
  finite expected size that it is finite, local survival that it is nonempty (IX.123; IX.W83), and productivity on the
  code chain and finishing on its binary form, both computably presented, are not computable, as predicates of the code,
  and are recursively enumerable (IX.124; IX.W84). On a computable presentation productivity of a rule is recursively
  enumerable, uniformly in the rule (IX.88(k)); under a charge floor, at a presented charge and presented unnormalised
  shares of share scale at most one, the expected charge of the pricing output is lower semicomputable and the least
  fixed point less it is upper semicomputable, a difference that on a productive skeleton at a profile is the harmonic
  part, whose upper semicomputability needs the productive skeleton (IX.W98); and the masses of bounded height of a
  presented row are computable and its tree total is lower semicomputable (IX.109(a)). On an enumerated presentation,
  where a rule may have infinitely many productions, the least fixed point `Γ̄_sp` is upper semicomputable under a
  charge floor at unnormalised shares of share scale at most one, lower semicomputable with the floor as a code at
  shares of finite share scale whose share scale is upper semicomputable, and computable with both; each of the two data
  is needed (IX.146; IX.W99, IX.W100). Under a charge floor at a profile, on every skeleton, the least fixed point and
  the iterate from the structural bound, each less the partial sums of the output's expected charge, decrease to the
  potential of the phantoms' share plus the harmonic part, the harmonic part `𝔥` alone on a productive skeleton; on
  IX.W83's profiles at the unit charge exactness reads that the set of event stages is infinite, and over the codes of a
  computation exactness is not computable, as a predicate of the code, recursively enumerable at the stages by which it
  halts and not at the stages before the halt; the root-choice test is sound and not necessary, and never applies there
  (IX.109(a)–(d)); on linear law-homogeneous one-counter patterns at one rule per level, on a productive skeleton and at
  a strictly positive law with an irreducible mean matrix, finishing reads an interior terminal production or an
  interior drift at most `0`, finite expected size an interior terminal production or a negative interior drift;
  with finitely many rules per level and a rational law, none of these three assumed, both are decidable, and the
  expected size is computable at every rule when it is finite at all of them (IX.118). Without a charge floor, on a
  computable presentation with presented charge and shares, `Γ̄_sp` is computable at unnormalised shares under (RF) at
  the rules where the conductance series diverges, on productive skeletons at unnormalised shares under the bracket
  test and (RF) or under path divergence at share scale at most one at every rule, and on finitely many rules under
  (RF), each uniformly in what it names; under (RF), for an indexing of the rules with finite levels, the limit of the
  rule truncation is upper semicomputable, and the greatest fixed point is upper semicomputable, uniformly in the
  parameter and the rule, without (RF) and without such an indexing (IX.159; IX.W15(e)). On a computable presentation
  under (RF), a solved charge whose value at a rule is not a computable real is not the only one where one of
  IX.160(a)–(d), (f)'s conditions holds, among them a productive skeleton at unnormalised shares and the single-exit
  class: another differs from it at that rule; with finitely many rules a solved charge is the only one and its values
  are computable reals (IX.160). Under (RF) alone a solved charge with a value that is not
  computable can be
  the only one: a computable grammar with one production per rule at share one and no rule productive has exactly one
  solved charge, whose value at one rule is not a computable real, and its rule-truncation limit is `∞` at every rule
  (IX.W121). On a grammar given by a program, reach is recursively enumerable and can be as hard as the halting
  problem; on one presentation neither "exactly one solved charge" nor its failure is recursively enumerable, and on
  another neither "the charge has a floor" nor its failure; and a charge floor, the bound one on the share scale and a
  stage modulus, each given as a code, are refuted where they fail and, on witnesses, never confirmed (IX.161;
  IX.W108–IX.W110). On such grammars the levels of the questions are known: the gate, finishing, exactness under a
  charge floor and, on a computable presentation, uniqueness are Π⁰₂; without a charge floor exactness is Π⁰₃
  there and Π⁰₄ on an enumerated one, where
  uniqueness is Π⁰₃; safety, and finite expected size and charge at a strictly positive
  law, are Σ⁰₂ from a start, computable from the grammar's code, that reaches every rule and Π⁰₃ in general; each level is attained, so none of these is
  limit-computable (IX.240, IX.241; IX.W200–IX.W209); local survival at an irreducible law is Σ⁰₁-complete where every
  rule can finish (IX.242); on the grammars of one two-counter machine "the rule is productive" and "the law finishes
  from the rule" are Σ⁰₁-complete (IX.270); and the hypotheses have levels of their own (IX.243). The exact read-off
  of a law given by a program is upper semicomputable at a terminal production chosen computably at every rule, and
  computable at every production where the expected charge is computable, finite and nonzero, as under a computable
  modulus of its partial sums (IX.162). On finite grammars given by a code productivity is decided, and the least
  fixed point read in `[0, ∞]` is computable at every share scale, with irrational values on a one-rule grammar (IX.163).
- **G135.** A share profile on the vertex skeleton of a recursive Markov chain, productive, at a charge with a charge
  floor (at finitely many vertices a per-rule charge floor), prices a strictly positive law whose tree from every vertex
  is finite with probability one, its expected number of nodes at most the solved charge over the least charge; with at
  most one outlet in every routine the tree read depth first is the run on stack configurations, which returns with
  probability one (IX.141, IX.260). Where every called inlet has finitely many returnable outlets, a share profile on
  the skeleton at every outlet, productive, at a charge with a charge floor, prices a strictly positive law whose chain
  returns from every vertex with probability one, its expected charge at most the solved charge and its expected visits
  at most the solved charge over the least charge; the profiles there price exactly the laws of finite expected charge
  with every continuation taken; with at most one outlet in every routine it is the vertex skeleton, where that is
  productive; with two outlets the chain priced on the vertex skeleton need not return, and a chain that returns at
  finite expected visits need not be priced at every outlet (IX.143). A recursive Markov chain on countably many
  vertices is expressed as a law on a skeleton, its transition rows read and never installed. With at most one outlet in
  every routine its vertex law carries the readings of a law: the probabilities of returning are the least solution of
  the chain's equations and the limit of its iterates, which are the probabilities within a bounded height; at finitely
  many vertices a vertex returns with probability one iff every vertex it reaches can finish and the spectral radius on
  them is at most one; where the run returns with probability one its expected total reward and number of visits are
  read as the expected charge and size; the chain conditioned on returning is the conditioned law (IX.127); and the run
  on stack configurations is the tree visited depth first, returning exactly when it is finite (IX.260). With several
  outlets the outcome table, a weight table read and never installed, has the probabilities of returning by each outlet
  as its least solution, and the law it conditions there is the chain conditioned on the outlet it leaves by, with its
  expected charge and size (IX.128). Extended by the probabilities of no return they are a fixed point, which is not
  the least exactly when from some vertex the run fails to return with positive probability; the law it conditions,
  read on its vertices, is the unique family obeying the run's one-step rule and, read depth first, the run on stack
  configurations (IX.260), whose probabilities of returning by each outlet are the least solution of the chain's
  equations (IX.M170); and the vertices from which the run never returns follow a Markov chain with an explicit
  kernel, with returned calls between its steps that are independent given the line (IX.129).
  With any number of outlets the shares on the pairs of a vertex and a returnable outlet, at a charge with a charge
  floor, reach every program whose run, given the outlet it returns by, has finite expected charge at every pair, the
  probabilities of returning from the start kept beside; shares on the vertices alone do not determine the program (IX.271). On finitely
  many vertices a program returns with probability one from every vertex iff its system of equations has a solution with
  unit rows, zero at the pairs that are not returnable, whose matrix of the visits has spectral radius at most one
  (IX.273); and its return time, and its total charge at a positive charge, have a tail of the exponent `2^{−k}`, `k`
  the critical height, or, at height zero, at most an exponential one (IX.274).

---

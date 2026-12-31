"""THE FORCED LAW (V.D20): the caller's law, each entry into a cyclic component taking a drawn minimum of forced
stays at its exit rules before it may leave.

**The labels.** Fix per cyclic component `C` a range `(L_C, W_C)` and a switch. An *exit rule* of `C` is a rule of `C` with
at least one exit production; a rule of `C` all of whose productions are stays is *exit-free*. The generator draws from
the start carrying on every node inside a cyclic component a *remaining count* `r`, and on some nodes outside every
cyclic component a *reach-a-component* bit:
- an *entry* (a node of `C` whose parent is not in `C`, or the start in `C`) draws `r ~ U{L_C, …, L_C + W_C − 1}`;
- a *forced stay*: a node with `r > 0` at an EXIT RULE chooses among its rule's stays in the caller's ratios; one
  in-component child, uniform at random, is the *continuation* and gets `r − 1`; every other in-component child draws
  a fresh count `U{0, …, r − 1}`;
- *nothing to force*: a node with `r > 0` at an EXIT-FREE rule chooses by the caller's row and the count PASSES: one
  in-component child, uniform at random, gets `r`; every other draws a fresh count `U{0, …, r − 1}`;
- a node with `r = 0` chooses by the caller's row and its in-component children get `0`; a child in a lower cyclic
  component is an entry there, an acyclic child is the caller's;
- with the switch on and the start outside every cyclic component, the start carries the bit: a labelled node chooses
  among the productions with a child from which a cyclic component is reachable, in the caller's ratios, and hands the
  bit to one such child uniform at random; an entry consumes it.
Every production a node can take is chosen in the caller's ratios within the allowed set. What the generator draws is
that row itself — at a forced stay the *stay row* (the caller's row restricted to the stays and renormalised), under the
bit the caller's row restricted to the component-reaching productions, elsewhere the caller's row (a law named by a property)
— with the label transitions at their uniform probabilities. The forced law is a draw law of the drawing layer
(VII.46(b), `PricedGrammars.Laps.DecoratedSkeleton.forced_drawLaw_theory`): these rows are a
weight table on the decorated skeleton, the rooted labelled copy the generator walks, and the law drawn is their
forgetting image (V.46, `PricedGrammars.Book.ChapterV.forcedLaw_eq_sum_rowsMeasure_chart_installedShares`: the forced law is the start-weighted image,
under forgetting the labels, of the pricing output at the door share vector on the decorated skeleton). Its door share vector (V.37(a), the book's theorem `PricedGrammars.Book.ChapterV.chart_installedShares_eq_maskedRows_unique`; the labelled-copy door,
`PricedGrammars.LabeledCopy.door_liveRows`) — the one share vector on the decorated skeleton whose pricing
output at the lifted charge is these rows — is a theorem's object, never formed: forming it would need the decorated
skeleton's solved charges at every label of every setting (a tower of up to `L_C + W_C` counts per component, which
the no-choice closed forms exist to avoid) and a draw table per (rule, label), where the tables here are per base
(the drawer's internal reader raises `NotFormed` for Laps, naming it). The decorated skeleton is never
written out (the program counts, it does not copy). At `L ≡ 0, w ≡ 1`, switch off the forced law is the caller's.

**The law on derivations.** A derivation's mass is the SUM over its decorations (the entry draws, the continuation
choices, the fresh draws, the bit's branch) — never a reading of decorated derivations one by one. Every quantity here
is that sum:
- `log_mass(τ)`: `-inf` exactly off the forced law's support and finite on it (V.47,
  `PricedGrammars.Book.ChapterV.forcedLaw_pos_iff_mem_forcedSupport`: the support is the derivations in which, from every entry into a
  cyclic component `C`, some in-component path takes at least `L_C` forced stays, less those that enter no cyclic
  component when the switch is on at an acyclic start; at a strictly positive base); bottom-up over `τ`'s nodes, each node of a cyclic component holding the vector of its subtree's mass
  at every remaining count (zero above the subtree's forced-stay height), an acyclic node the pair (unlabelled,
  labelled), an entry the average of its vector over the range;
- `collision(other)`: the cross collision mass `⟨μ, μ′⟩` (II.D22/V.D22; V.48, `PricedGrammars.Book.ChapterV.crossCollisionMass_forcedLaw`) on the PAIR skeleton, states `(R, r, r′)` (and the bit
  pairs above the cyclic components): the level `r = r′ = 0` of a component is the caller's own cross system with each lower entry
  replaced by its forced value (a cyclic least solution, certified by `systems`); at a pair with `r + r′ > 0` the exit
  rules read only lower pairs (a forced stay lowers a count), and the exit-free rules form a LINEAR system at that pair (one child
  carries each count on) with the exit rules and the lower pairs as constants — solved per strongly connected part of the
  exit-free rules (a closed form on a single rule, a dense solve checked by a super- and a subsolution on a larger
  part), the parts in order; fresh counts are averaged by two-dimensional prefix sums; brackets by outward rounding;
- `expected_size()` (V.D23): the size system on the same tower (one law, one count; the exit-free system by one
  factorisation per component);
- `heaviest_log_mass()`: `W(R, ℓ) = max_p Q(p|R, ℓ) Σ_t Q(t) Π_S W(S, ℓ_S(t))` — SUM over the label transitions, MAX
  over the productions — so `W(R, ℓ) ≥ Q(τ)` for every derivation `τ` from `(R, ℓ)` (the bound of the head walk). On
  the exit-free rules at one count `W` is a fixed point; the value returned there is a checked SUPERSOLUTION (every
  supersolution bounds every derivation's mass, by induction on the derivation), never an unfinished iteration.
  At a PENDING entry into a no-choice component (a leaf of the head walk, and `W` at such an entry) the bound is the
  closed-form largest derivation mass through the component (`_no_choice_entry`, about `g_C / W_C` times the masses
  outside it): there the max over the structure and the sum over the counts commute into one formula (V.D22).

**No-choice components.** On a component every rule of which has ONE stay with ONE in-component child the forced
stays have no transitions: the counts fall in lockstep at the exit rules round the component's cycle and pass the exit-free rules, and
every quantity above has a closed form in the range (geometric and arithmetic sums by residue round the cycle of
`g_C` exit rules, each exit rule's segment the exit-free rules before it), so a width of millions costs what a width of one
does. Every other component is computed on its tower of `(L_C + W_C)` counts (pairs: their square), refused past
`GRID_STATES` states with `SolveFailed`.

**Why the exit-free systems are solvable.** Every path of exit-free rules reaches an exit rule (an exit-free cycle whose stays
all continue it is not productive; V.D20, the standing definitions), so the continuation walk on the exit-free rules has spectral radius below one;
each component checks this once (a vector `v > 0` with `T v ≤ v − ½`, `T` the walk) and refuses with `SolveFailed`
otherwise. Every coefficient of a per-count system is at most the walk's, which makes the systems' fixed points unique:
a checked subsolution lies below it, a checked supersolution above.

## Implements
V.D20 (exit rules, forced stays, exit-free rules passing the count; the generator; the forced law
`P^{L,W,sw}` as the sum over decorations — `Ranges.w` holds the widths `W_C`, `switch` is `sw`), V.46 (the forced
law as the forgetting image of the decorated rows), V.47 (its support: `log_mass`), II.D22/V.D22 and V.48 (the
pair skeleton and its per-pair systems), V.D22 (the bound `W` of the head walk), V.D23 (the expected nodes per draw);
V.37(e) (the base setting is the caller's law: `ForcedLaw.base_law`). The constants and readers of the claims:
V.39(a)'s `c_C`, `f_C`, `g_C`, V.39(a)′'s `f_round`, and their three bounds (`ForcedLaw.forced_stay_factors`, `ForcedStayFactors`; the book's theorems
`PricedGrammars.Book.ChapterV.forcedLaw_singleton_le_spine`, `PricedGrammars.Book.ChapterV.forcedLaw_singleton_le_rounds`, `PricedGrammars.Book.ChapterV.forcedLaw_singleton_le_perForcedStay`; Lean
`PricedGrammars.Laps.DecoratedSkeleton.forcedLaw_singleton_le_rounds`,
`PricedGrammars.Laps.DecoratedSkeleton.forcedLaw_singleton_le_perForcedStay`); V.40′'s atom bound
`1/((1 − ρ) W)` (`ForcedLaw.atom_bound`, `largest_exit_stay`; Lean
`PricedGrammars.Laps.DecoratedSkeleton.forcedLaw_singleton_le_of_le_width` and
`PricedGrammars.Laps.exists_setting_forcedLaw_singleton_le`; the bound feeds V.40's attainability,
`PricedGrammars.Book.ChapterV.exists_setting_headExactReading_le`); V.43(d)'s decorated powered
sum and finite-horizon ceiling `ζ ≤ β + ln Ỹ_β / ln x` (`ForcedLaw.powered_sum`, `ForcedLaw.horizon_ceiling`; the book's theorems
`PricedGrammars.Book.ChapterV.lawCountingFunction_forcedLaw_le`, `PricedGrammars.Book.ChapterV.log_lawCountingFunction_forcedLaw_div_le`, Lean
`PricedGrammars.Laps.DecoratedSkeleton.lawCountingFunction_forcedLaw_le`);
V.43(e)′'s constant `D̄` (`ForcedLaw.density_bound`, `DensityBound`; the book's theorem `PricedGrammars.Book.ChapterV.forcedLaw_singleton_le_exp_mul`, Lean
`PricedGrammars.Laps.DecoratedSkeleton.forcedLaw_singleton_le_exp_mul`). Under a bounded forced-stay
count the exponent is kept (V.43(e)‴); which settings with a fresh reference on a pass loop of a
forced component of largest count at least two raise it, and by how much, is OPEN (not claimed by the book).

## Scope
`log_mass` is a float; `log_mass_bracket` brackets it outward by an a-priori rounding pad per node (the standard
model, as the towers' pads: each node's value is 1-Lipschitz in its children's, so the pads add) — the head-exact
reading's certificate reads it. The brackets of `collision` and `powered_sum` are floating point with an a-priori
rounding pad per operation (the standard model) and, on an exit-free part of more than one rule, a checked super-
and subsolution; their level zero is certified by `systems`. `powered_sum` reads a level's exit-free system as
divergent from its float spectral radius. `expected_size` is a float; `heaviest_log_mass` a float rounded up; the
constants of `forced_stay_factors`, `atom_bound` and `density_bound` are float readings. A grid component whose tower
would pass `GRID_STATES` states, or a range past `2⁵²`, raises `SolveFailed`. No size cap on a draw.

## Modules
This module is the facade; the code lives in six pieces, one reading each: `forced_skeleton` (the setting `Ranges`,
the skeleton's tables `skeleton`, `Skeleton`, each component's parts and plan, the rounding pads, the exit-free
systems and the cycle sums every tower shares; the switch `CLOSED_FORMS` is set there), `forced_law` (`ForcedLaw`: the
generator and the mass of one derivation), `forced_pairs` (the pair skeleton: `collision`), `forced_one_law` (the
sizes and the bound `W`), `forced_powered` (V.43(d)'s powered sum) and `forced_constants` (`ForcedStayFactors`,
`largest_exit_stay`, `DensityBound`).
"""

from .forced_constants import DensityBound, ForcedStayFactors, largest_exit_stay
from .forced_law import ENTRY, LEAF_LABELS, ForcedLaw
from .forced_pairs import _pair_values  # noqa: F401  (the tests read the pair skeleton through the facade)
from .forced_skeleton import GRID_STATES, WIDEST, Ranges, Skeleton, skeleton

__all__ = ["DensityBound", "ENTRY", "ForcedLaw", "ForcedStayFactors", "GRID_STATES", "LEAF_LABELS", "Ranges",
           "Skeleton", "WIDEST", "largest_exit_stay", "skeleton"]

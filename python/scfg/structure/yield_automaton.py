"""Conditions on the words: the token automaton, the yield automaton, and its top-down drawer (VII.D29, VII.53).

A production's *body* (VI.D15) is its tokens and references in order; the `k`-th occurrence of a rule `S`
in it is the `k`-th child labelled `S`. The *ordered yield* of a derivation is the token word read off
the bodies (`Derivation.tokens`). A *token automaton* `𝒟 = (K, k₀, δ_𝒟, F_𝒟)` (`TokenAutomaton`) is a
deterministic finite automaton on tokens; the *effect* of a token word `u` is the map `K → K` that runs
`𝒟` over `u` from each state, written as the tuple `(δ*(0, u), …, δ*(|K| − 1, u))` over the token automaton's
state indices.

`YieldAutomaton(grammar, bodies, token_automaton)` is the yield automaton `𝒜_𝒟` of VII.D29, a constraint
automaton (`Automaton`, VII.D10): the state of a node is the effect of its subtree's yield — "what my
yield does to the token automaton". The transition at a production `p` with child states `c` is the effect of
the body of `p` with each reference occurrence replaced by the effect of the child that stands there
(composition along the body, a token by its step); the accepting states are the maps `f` with
`f(k₀) ∈ F_𝒟`. So a derivation is accepted exactly when `𝒟` accepts its yield (VII.53(a)), and every
regular condition on the words is a constraint automaton: CONSTRAIN by it (`PricedGrammar.constrain`),
its acceptance probability, rejection, the product with another automaton (`ProductAutomaton`) and the
conditional share vector (`Law()`) apply verbatim (VII.53(b)). For the sentence instance the accepted
set is the string observation `O_𝐰` of VI.D15 and `P(accepted) = P_m(𝐰)`.

The instances (`TokenAutomaton` constructors): `sentence(w)` (states `0..n` and a dead state, step
`i ↦ i + 1` on `w[i]`, dead otherwise, accepting `n`); `prefix(u)` (the sentence automaton of `u` whose end
state absorbs every token); `token_window(a, b)` (the token counter capped at `b + 1`, accepting
`a..b`); `from_dfa(...)` for any regular pattern.

*Reachable effects* (`reachable_effects()`): the effects of the yields of the derivations of the grammar, from every
rule — the usual bottom-up fixed point. Their number is per instance (VII.53(c)): at most
`n(n + 1)/2 + 2` for a sentence of `n` tokens, `|u|(|u| + 1)/2 + 2` for a prefix `u`, `b + 2` for a
token window `[a, b]`, at most `|K|^{|K|}` for a token automaton of `|K|` states, which the witness
`S → ⟨S⟩⟨S⟩ | a | b | c` with three tokens acting as a cycle, a swap and a collapse attains.

`YieldTables(priced, automaton)` draws the conditional law given acceptance top-down — for a sentence,
the posterior over its parses, exactly: the state masses `P_𝒜(R, e)` (the probability that a derivation
from `R` has yield effect `e`), the least solution of the tree system (`state_masses.StateSystem`), and per
production the *suffix tables*, the law of the effect of the body from each reference on; all of them in logarithms. A draw at `(R, e)` picks the
production by `P(p|R)` times the mass of its bodies of effect `e`, then each child's effect given the
effect the rest of the body still owes, reference by reference: the marginals of the conditional rows
`P(p|R) Π_i P_𝒜(S_i, c_i) / P_𝒜(R, e)` of VII.25(d) at `δ(p, c) = e`, below the start law
`π(e) ∝ P_𝒜(s, e)` over the accepting effects — the draw law of the conditional table (VII.46(c)), drawn
through the labelled-copy door; no product skeleton is built and no share vector is formed. The
drawer `Drawer(pricing, yield_automaton)` reads it.

## Implements
VI.D15 (bodies, the ordered yield, the string observation), VII.D29 (the token automaton, the effect, the
yield automaton, its instances), VII.53 (a) the evaluation, (b) by the constraint-automaton machinery,
(c) the count of reachable effects per instance, (d) the witnesses (tests).

## Scope
`states`, the declared state set `𝒬` CONSTRAIN's keep rule reads (VII.D10), is the closure of the
reachable effects under the transition at every production and every tuple of its own states — the part of
`K → K` the automaton can step to on this grammar, closed under `δ`, so the automaton restricted to it
is a constraint automaton of the grammar with the same accepted derivations; the full map space
`K → K` (`|K|^{|K|}` states) is never listed. The KEEP policy therefore hands each replica
`1/|𝒬|^r` with `𝒬` that closure; `Law()` (the conditional share vector) does not read `𝒬`. Spans
("this subtree sits at words `i..j`") are not conditions on the yield and are not here: they are the
span form (`span_form.py`, VII.D30), the pair-label kept set of the sentence automaton. The state masses are solved in logarithms, each
with a certified bracket: a sentence is refused as unreachable exactly when the grammar cannot spell it, however small
its probability (`log_acceptance`). A law within about `2e-8` of critical is refused (`Undecided`).
"""

from __future__ import annotations

import math
from collections import defaultdict
from collections.abc import Callable, Collection, Hashable, Mapping, Sequence
from functools import partial
from typing import Any

import numpy as np

from ..derivation import Derivation, assemble
from ..errors import InvalidArgument, Refused, WrongType
from ..grammar import Grammar, Production, Ref
from .automaton import Automaton, Fold, _whole, attained_states, close_under
from .state_masses import StateSystem, choose

DEAD = "dead"

Effect = tuple  # a map K → K as the tuple of its values on the token automaton's state indices


class TokenAutomaton:
    """A token automaton `𝒟 = (K, k₀, δ_𝒟, F_𝒟)` (VII.D29): a deterministic finite automaton on tokens.

    `TokenAutomaton(states, start, step, accepting)`: `states` the finite sequence of distinct hashable
    state names `K`, `start` one of them, `step(state, token)` the next state (total: every token the
    grammar uses must have a step from every state), `accepting` a collection of states. The
    constructors give the instances: `sentence`, `prefix`, `token_window`, `from_dfa`."""

    def __init__(self, states: Sequence[Hashable], start: Hashable, step: Callable[[Hashable, str], Hashable],
                 accepting: Collection[Hashable], name: str | None = None):
        self.states = tuple(states)
        if not self.states:
            raise InvalidArgument("a token automaton has at least one state")
        self.index = {k: i for i, k in enumerate(self.states)}
        if len(self.index) != len(self.states):
            raise InvalidArgument("the states of a token automaton are distinct")
        if start not in self.index:
            raise InvalidArgument(f"the start {start!r} is not a state of the token automaton")
        missing = [k for k in accepting if k not in self.index]
        if missing:
            raise InvalidArgument(f"the accepting state {missing[0]!r} is not a state of the token automaton")
        self.start = self.index[start]
        self.accepting = frozenset(self.index[k] for k in accepting)
        self._step = step
        self._words: tuple[str, ...] = ()  # the words of a sentence or a prefix
        self._effects: dict[str, Effect] = {}
        self.name = name or f"TokenAutomaton({len(self.states)} states)"

    def __repr__(self) -> str:
        return f"<{self.name}>"

    def __len__(self) -> int:
        """`|K|`."""
        return len(self.states)

    @property
    def identity(self) -> Effect:
        """The effect of the empty word."""
        return tuple(range(len(self.states)))

    def token_effect(self, token: str) -> Effect:
        """The effect of one token: `k ↦ δ_𝒟(k, token)` on the state indices."""
        e = self._effects.get(token)
        if e is None:
            out = []
            for k in self.states:
                try:
                    nxt = self._step(k, token)
                except InvalidArgument:
                    raise
                except (KeyError, IndexError) as exc:
                    raise InvalidArgument(f"{self.name}: no step from state {k!r} on token {token!r}") from exc
                if nxt not in self.index:
                    raise InvalidArgument(f"{self.name}: the step from {k!r} on {token!r} gives {nxt!r}, not a state")
                out.append(self.index[nxt])
            e = self._effects[token] = tuple(out)
        return e

    def effect(self, tokens: Sequence[str]) -> Effect:
        """The effect of a token word: the token automaton run over it from each state."""
        f = self.identity
        for t in tokens:
            g = self.token_effect(t)
            f = tuple(g[i] for i in f)
        return f

    def accepts_word(self, tokens: Sequence[str]) -> bool:
        """Whether the token automaton accepts the token word from its start."""
        return self.effect(tokens)[self.start] in self.accepting

    # -- the instances (VII.D29) ------------------------------------------------------------------------

    @classmethod
    def sentence(cls, tokens: Sequence[str]) -> "TokenAutomaton":
        """One sentence `𝐰 = t_1 … t_n`: states `0, …, n` and `"dead"`, step `i ↦ i + 1` on `t_{i+1}`,
        dead otherwise; start `0`, accepting `n`. Its accepted yield is `𝐰` alone."""
        w = _tokens(tokens)
        n = len(w)

        def step(k: Hashable, t: str) -> Hashable:
            return k + 1 if k != DEAD and k < n and w[k] == t else DEAD

        automaton = cls(tuple(range(n + 1)) + (DEAD,), 0, step, (n,), name=f"sentence {list(w)!r}")
        automaton._words = w
        return automaton

    @classmethod
    def prefix(cls, tokens: Sequence[str]) -> "TokenAutomaton":
        """A prefix `u`: the sentence automaton of `u` whose end state `|u|` absorbs every token; accepting
        `|u|`. Its accepted yields are the words that start with `u`."""
        u = _tokens(tokens)
        n = len(u)

        def step(k: Hashable, t: str) -> Hashable:
            if k == DEAD:
                return DEAD
            if k == n:
                return n
            return k + 1 if u[k] == t else DEAD

        automaton = cls(tuple(range(n + 1)) + (DEAD,), 0, step, (n,), name=f"prefix {list(u)!r}")
        automaton._words = u
        return automaton

    @classmethod
    def token_window(cls, a: int, b: int) -> "TokenAutomaton":
        """A token-length window `[a, b]` (`0 ≤ a ≤ b`): the counter on tokens capped at `b + 1`, accepting
        `a, …, b` (VII.D27's production counter, counting tokens)."""
        a, b = _whole(a, "a token window's a", 0), _whole(b, "a token window's b", 0)
        if a > b:
            raise InvalidArgument(f"a token window is 0 <= a <= b, got [{a}, {b}]")
        return cls(tuple(range(b + 2)), 0, partial(_count, b + 1), tuple(range(a, b + 1)),
                   name=f"token window [{a}, {b}]")

    @classmethod
    def from_dfa(cls, states: Sequence[Hashable], start: Hashable,
                 transitions: Mapping[tuple[Hashable, str], Hashable] | Callable[[Hashable, str], Hashable],
                 accepting: Collection[Hashable], default: Hashable | None = None,
                 name: str | None = None) -> "TokenAutomaton":
        """Any regular pattern: a deterministic finite automaton given by its states, start, transitions (a
        mapping `(state, token) → state` or a function) and accepting states. With a mapping, a missing
        `(state, token)` goes to `default` when given (a dead state, say) and is refused otherwise."""
        states = tuple(states)
        if callable(transitions):
            step = transitions
        else:
            table = dict(transitions)

            def step(k: Hashable, t: str) -> Hashable:
                if (k, t) in table:
                    return table[(k, t)]
                if default is not None:
                    return default
                raise InvalidArgument(f"the pattern has no transition from {k!r} on {t!r} and no default")

        return cls(states, start, step, accepting, name=name or f"pattern ({len(states)} states)")


def _count(top: int, k: int, token: str) -> int:
    """One token more, capped at `top`: the step of a token window (a function of the module, so a drawer pickles)."""
    return min(k + 1, top)


def _tokens(tokens: Sequence[str]) -> tuple[str, ...]:
    if isinstance(tokens, str):
        raise WrongType("a token word is a sequence of tokens (a list of strings), not one string")
    w = tuple(tokens)
    if not all(isinstance(t, str) for t in w):
        raise WrongType("every token is a string")
    return w


def lacks_tokens(words: Sequence[str], tokens: Collection[str]) -> str:
    """`"the grammar has no token 'x'"`, naming every one of `words` that is not among `tokens`; empty when all are."""
    missing = [repr(t) for t in dict.fromkeys(words) if t not in tokens]
    return f"the grammar has no token {', '.join(missing)}" if missing else ""


def body_plan(p: Production, body: Sequence[Any] | None = None
              ) -> tuple[tuple[str, ...], tuple[tuple[int, tuple[str, ...]], ...]]:
    """`(lead, ((ref, after), …))` for the body of `p` (`body`, or `p`'s own when None): the tokens before
    the first reference, then per reference occurrence in body order the reference that stands there (the
    `k`-th occurrence of `S` is the `k`-th child labelled `S`) and the tokens after it. Refused when the body
    does not reference each rule exactly as often as the production does. The yield automaton reads it as
    effects, the span form (`span_form.py`) as positions in the sentence."""
    if isinstance(body, (str, bytes)):
        raise WrongType(f"the body for {p.key} is a list of tokens (str) and references (Ref), got {body!r}")
    body = p.body if body is None else tuple(body)
    refs_of: dict[str, list[int]] = defaultdict(list)
    for j, name in enumerate(p.refs):
        refs_of[name].append(j)
    seen: dict[str, int] = defaultdict(int)
    lead: list[str] = []
    pieces: list[tuple[int, list[str]]] = []
    for s in body:
        if isinstance(s, Ref):
            k = seen[s.name]
            if k >= len(refs_of.get(s.name, ())):
                raise InvalidArgument(f"the body for {p.key} references {s.name!r} more often than the production does")
            seen[s.name] += 1
            pieces.append((refs_of[s.name][k], []))
        elif isinstance(s, str):
            (pieces[-1][1] if pieces else lead).append(s)
        else:
            raise WrongType(f"a body holds tokens (str) and references (Ref), not {s!r}")
    if any(seen[name] != len(refs) for name, refs in refs_of.items()):
        raise InvalidArgument(f"the body for {p.key} must reference each rule exactly as often as the production does")
    return tuple(lead), tuple((j, tuple(after)) for j, after in pieces)


class YieldAutomaton(Automaton):
    """`𝒜_𝒟` (VII.D29): the yield automaton of the token automaton `token_automaton` on `grammar`'s bodies.

    `YieldAutomaton(grammar, bodies, token_automaton)`; `bodies` is None (the grammar's own production bodies,
    VI.D15) or a mapping from production key to a body — tokens and `Ref`s in order, each rule `S`
    occurring exactly as often as among the production's references (the `k`-th occurrence of `S` stands
    for the `k`-th child labelled `S`). `YieldAutomaton(grammar, token_automaton)` reads the grammar's bodies.
    States are effects (tuples over the token automaton's state indices, interned); `step` composes the body
    with the children's effects; `accepts(f)` is `f(k₀) ∈ F_𝒟`."""

    def __init__(self, grammar: Grammar, bodies: Any = None, token_automaton: TokenAutomaton | None = None):
        if token_automaton is None and isinstance(bodies, TokenAutomaton):
            bodies, token_automaton = None, bodies
        if not isinstance(grammar, Grammar):
            raise WrongType(f"a yield automaton reads a Grammar, not {type(grammar).__name__}")
        if not isinstance(token_automaton, TokenAutomaton):
            raise WrongType(f"a yield automaton reads a TokenAutomaton, not {type(token_automaton).__name__}")
        self.grammar, self.token_automaton = grammar, token_automaton
        self._intern: dict[Effect, Effect] = {}
        self._compose: dict[tuple[Effect, Effect], Effect] = {}
        self.identity = self._interned(token_automaton.identity)
        _check_bodies(bodies, grammar)
        given = {p.key: _body(bodies, p) for p in grammar.productions}
        self._plan = {p.key: self._production_plan(p, given[p.key]) for p in grammar.productions}
        self._tokens = {s for p in grammar.productions for s in (p.body if given[p.key] is None else given[p.key]) if isinstance(s, str)}
        self._names: dict[Effect, str] | None = None
        self._attained: dict[str, tuple[Effect, ...]] | None = None
        self._closure: tuple[Effect, ...] | None = None

    def __repr__(self) -> str:
        return f"YieldAutomaton({self.token_automaton.name})"

    # -- effects --------------------------------------------------------------------------------------

    def _interned(self, f: Effect) -> Effect:
        return self._intern.setdefault(f, f)

    def compose(self, f: Effect, g: Effect) -> Effect:
        """`f` then `g`: the effect of `u v` from the effects of `u` and `v`."""
        key = (f, g)
        h = self._compose.get(key)
        if h is None:
            h = self._compose[key] = self._interned(tuple(g[i] for i in f))
        return h

    def effect(self, tokens: Sequence[str]) -> Effect:
        """The effect of a token word (interned)."""
        return self._interned(self.token_automaton.effect(tokens))

    def _production_plan(self, p: Production, body: Sequence[Any] | None) -> tuple[Effect, tuple[tuple[int, Effect], ...]]:
        """`(lead, ((ref, after), …))`: `body_plan` read as effects — the effect of the tokens before the
        first reference, then per reference occurrence in body order the reference that stands there and
        the effect of the tokens after it."""
        lead, pieces = body_plan(p, body)
        return self.effect(lead), tuple((j, self.effect(after)) for j, after in pieces)

    # -- the Automaton contract (VII.D10) -------------------------------------------------------------

    def step(self, production: Production, child_states: Sequence[Hashable]) -> Effect:
        """The effect of the body of `production` with each reference replaced by its child's effect."""
        plan = self._plan.get(getattr(production, "key", None))
        if plan is None:
            raise InvalidArgument(f"{production!r} is not a production of the yield automaton's grammar")
        lead, pieces = plan
        if len(child_states) != len(pieces):
            raise InvalidArgument(f"{production.key} has {len(pieces)} references, got {len(child_states)} states")
        f = lead
        for j, after in pieces:
            f = self.compose(self.compose(f, child_states[j]), after)
        return f

    def _check_names(self, grammar: Grammar) -> None:
        if grammar != self.grammar:
            raise InvalidArgument("the yield automaton is of another grammar than the one it is applied to")

    def _fold(self, production: Production) -> Fold:
        lead, pieces = self._plan[production.key]

        def taking(after: Effect) -> Callable[[Any, Any], Effect]:
            return lambda value, state: self.compose(self.compose(value, state), after)

        return Fold(lead, [(j, taking(after)) for j, after in pieces], lambda value: value)

    def accepts(self, state: Hashable) -> bool:
        return state[self.token_automaton.start] in self.token_automaton.accepting

    def _accepts_nothing(self) -> str:
        lacking = lacks_tokens(self.token_automaton._words, self._tokens)
        return f"{self!r}: no derivation of the grammar has an accepted yield" + (f": {lacking}" if lacking else "")

    def label(self, state: Hashable) -> str:
        """A short name for an effect, `k-q`: the yield takes the token automaton from its state `k` to `q`, `k` the
        first state it does not take to a dead end (for a sentence, words `k+1..q`). Two effects that agree there
        are told apart by a number, `k-q.2`; `Product.rule_state` has the whole effect a rule carries."""
        if self._names is None:
            self._names = {}
            for effect in self.reachable_effects():
                self._name(effect)
        return self._names[state] if state in self._names else self._name(state)

    def _name(self, effect: Effect) -> str:
        """Name `effect` after the effects named before it."""
        d = self.token_automaton
        dead = {q for q, k in enumerate(d.states) if q not in d.accepting and all(d.token_effect(t)[q] == q for t in self._tokens)}
        k = next((k for k in (d.start, *range(len(d))) if effect[k] not in dead), d.start)
        base = f"{d.states[k]}-{d.states[effect[k]]}"
        name, n, taken = base, 1, set(self._names.values())
        while name in taken:
            n += 1
            name = f"{base}.{n}"
        self._names[effect] = name
        return name

    @property
    def states(self) -> tuple[Effect, ...]:
        """`𝒬`: the reachable effects closed under the transition at every production (see the module's Scope)."""
        if self._closure is None:  # every reference may carry every reachable effect: one list for all the rules
            known = {None: list(self.reachable_effects())}
            close_under([(p, None, (None,) * len(p.refs)) for p in self.grammar.productions], self, known)
            self._closure = tuple(_ordered(known[None]))
        return self._closure

    # -- reachable effects (VII.D29, VII.53(c)) -------------------------------------------------------

    def attained(self) -> dict[str, tuple[Effect, ...]]:
        """Per rule, the effects of the yields of its derivations: the bottom-up fixed point."""
        if self._attained is None:
            self._attained = {R: tuple(_ordered(v)) for R, v in attained_states(self.grammar, self).items()}
        return self._attained

    def reachable_effects(self) -> tuple[Effect, ...]:
        """The reachable effects: the effects of the yields of the derivations of the grammar, from every rule."""
        out = {e for v in self.attained().values() for e in v}
        return tuple(_ordered(out))

    @property
    def reachable_effect_count(self) -> int:
        """The number of reachable effects."""
        return len(self.reachable_effects())


def _check_bodies(bodies: Any, grammar: Grammar) -> None:
    """Refuse bodies for productions that `grammar` does not have."""
    if isinstance(bodies, Mapping):
        for key in bodies:
            if not isinstance(key, tuple) or len(key) != 2:
                raise WrongType(f"bodies maps production keys (rule, i) to bodies, got the key {key!r}")
            grammar.production(*key)


def _body(bodies: Any, p: Production) -> Sequence[Any] | None:
    """The body `bodies` gives production `p` (None: the production's own; `bodies` None reads every one's own)."""
    if bodies is None:
        return None
    if not isinstance(bodies, Mapping):
        raise WrongType(f"bodies is None or a mapping from production key to body, not {type(bodies).__name__}")
    return bodies.get(p.key)


def _ordered(states: Any) -> list[Effect]:
    return sorted(states)


class YieldTables:
    """`YieldTables(priced, automaton)`: the state masses `P_𝒜(R, e)` and suffix tables of a yield automaton
    under `priced`'s law, and the top-down draw of the conditional law given acceptance (see the module).
    `log_beta[R]` is `e ↦ ln P_𝒜(R, e)` at the rule of number `R`; `beta`, `suffix` and `body_law` are the
    probabilities themselves."""

    def __init__(self, priced: Any, automaton: YieldAutomaton):
        from ..draw import pricing_rows
        from .policy import pricing

        if not isinstance(automaton, YieldAutomaton):
            raise WrongType(f"the yield tables read a YieldAutomaton, not {type(automaton).__name__}")
        priced = pricing(priced, "YieldTables")
        g = priced.grammar
        if g != automaton.grammar:
            raise InvalidArgument("the yield automaton is of another grammar than the pricing's")
        self.priced, self.grammar, self.automaton = priced, g, automaton
        rows = pricing_rows(priced)
        self.P, self.log_P = rows.array, rows.log
        self.children = [[g.rule_positions[s] for s in p.refs] for p in g.productions]
        self.prods = [np.flatnonzero(g.prod_rule == R) for R in range(len(g.rules))]
        self.plans = [automaton._plan[p.key] for p in g.productions]
        self.log_beta = self._state_masses()
        self._log_suffix: dict[int, list[dict]] = {}

    @property
    def beta(self) -> list[dict]:
        """Per rule, `e ↦ P_𝒜(R, e)` (zero where the mass is below the smallest double; `log_beta` has it)."""
        return [_exp(masses) for masses in self.log_beta]

    @property
    def suffix(self) -> list[list[dict]]:
        """Per production, the laws `T_0, …, T_r` of `log_suffix`."""
        return [[_exp(T) for T in self.log_suffix(p)] for p in range(len(self.plans))]

    @property
    def body_law(self) -> list[dict]:
        """Per production, the law of the effect of its body."""
        return [_exp(self._log_body_law(p)) for p in range(len(self.plans))]

    def _fronted(self, p: int, k: int, rest: list) -> Any:
        """`(effect, c, y)` for every effect `c` of the child at occurrence `k` of the body of `p` and every
        `(effect, y)` of `rest`, what follows it: the child, the tokens after it, then the rest."""
        a = self.automaton
        ref, after = self.plans[p][1][k]
        for c in a.attained()[self.grammar.productions[p].refs[ref]]:
            front = a.compose(c, after)
            for f, y in rest:
                yield a.compose(front, f), c, y

    def log_suffix(self, p: int) -> list[dict]:
        """`T_0, …, T_r` of production `p`: `T_j` the law (in logarithms) of the effect of the body from reference
        occurrence `j` on (its child, the tokens after it, and so on); `T_r` the identity."""
        out = self._log_suffix.get(p)
        if out is None:
            out = [{self.automaton.identity: 0.0}]
            for k in reversed(range(len(self.plans[p][1]))):
                masses = self.log_beta[self.children[p][self.plans[p][1][k][0]]]
                out.append(_log_sums((e, masses[c] + t) for e, c, t in self._fronted(p, k, list(out[-1].items()))))
            out.reverse()
            self._log_suffix[p] = out
        return out

    def _log_body_law(self, p: int) -> dict:
        a, lead = self.automaton, self.plans[p][0]
        return _log_sums((a.compose(lead, f), t) for f, t in self.log_suffix(p)[0].items())

    def _state_masses(self) -> list[dict]:
        """`ln P_𝒜(R, e)`: the least solution of the tree system, one unknown per rule and effect its derivations
        attain, and one per effect of the body of a production from its reference occurrence `j` on, `1 ≤ j ≤ r − 2`."""
        g, a = self.grammar, self.automaton
        system = StateSystem()
        mass = [dict(zip(a.attained()[R], system.unknowns(len(a.attained()[R])).tolist())) for R in g.rules]
        for p, R in enumerate(g.prod_rule):
            lead, pieces = self.plans[p]
            at = [mass[self.children[p][ref]] for ref, _ in pieces]
            if not pieces:
                system.add(np.array([mass[R][lead]]), self.log_P[p])
                continue
            rest = [(a.compose(c, pieces[-1][1]), v) for c, v in at[-1].items()]
            for k in reversed(range(1, len(pieces) - 1)):
                terms = [(e, at[k][c], v) for e, c, v in self._fronted(p, k, rest)]
                effects = list(dict.fromkeys(e for e, _, _ in terms))
                unknown = dict(zip(effects, system.unknowns(len(effects)).tolist()))
                system.add(np.array([unknown[e] for e, _, _ in terms]), 0.0,
                           np.array([c for _, c, _ in terms]), np.array([v for _, _, v in terms]))
                rest = list(unknown.items())
            if len(pieces) == 1:
                system.add(np.array([mass[R][a.compose(lead, f)] for f, _ in rest]), self.log_P[p],
                           np.array([v for _, v in rest]))
            else:
                terms = [(mass[R][a.compose(lead, e)], at[0][c], v) for e, c, v in self._fronted(p, 0, rest)]
                system.add(np.array([t[0] for t in terms]), self.log_P[p],
                           np.array([t[1] for t in terms]), np.array([t[2] for t in terms]))
        log = system.solve().log
        return [{e: float(log[v]) for e, v in masses.items()} for masses in mass]

    def state_mass(self, rule: str | None = None) -> dict:
        """`e ↦ P_𝒜(R, e)` at `rule` (the start by default)."""
        R = self.grammar.start_index if rule is None else self.grammar.rule_index(rule)
        return _exp(self.log_beta[R])

    def log_acceptance(self) -> float:
        """`ln P(accepted)`, for a sentence `ln P_m(𝐰)` (VII.53(a)); `−∞` when no yield is accepted. The
        conditioning cost (VII.47) is minus it."""
        a = self.automaton
        log = np.logaddexp.reduce([m for e, m in self.log_beta[self.grammar.start_index].items() if a.accepts(e)],
                                  initial=-np.inf)
        return min(float(log), 0.0)  # a probability: rounding capped at one

    def acceptance(self) -> float:
        """`P(accepted) = Σ_{f(k₀) ∈ F} P_𝒜(s, f)`: for a sentence, `P_m(𝐰)` (VII.53(a)); zero where it is
        below the smallest double (`log_acceptance` has it)."""
        return math.exp(self.log_acceptance())

    def _log_start(self) -> tuple[list, list[float]]:
        a = self.automaton
        items = [(e, m) for e, m in self.log_beta[self.grammar.start_index].items() if a.accepts(e) and m > -np.inf]
        if not items:
            raise Refused(a._accepts_nothing())
        return [e for e, _ in items], [m for _, m in items]

    def start_law(self) -> tuple[list, np.ndarray]:
        """The accepting effects at the start and `π(e) ∝ P_𝒜(s, e)` on them. Refused when it has no mass."""
        effects, log = self._log_start()
        with np.errstate(under="ignore"):
            law = np.exp(np.array(log) - max(log))
        return effects, law / law.sum()

    def draw(self, rng: np.random.Generator, labels: list | None = None) -> Derivation:
        """One derivation of the caller's grammar under the conditional law given acceptance; with a list
        `labels`, each node's effect (its label on the labelled copy) appended in preorder."""
        effects, log = self._log_start()
        sequence: list[int] = []
        stack = [(self.grammar.start_index, effects[choose(log, rng)])]
        while stack:
            R, e = stack.pop()
            p, kids = self._node(R, e, rng)
            sequence.append(p)
            if labels is not None:
                labels.append(e)
            stack.extend(reversed(list(zip(self.children[p], kids))))
        return assemble(self.grammar.productions, sequence)

    def _node(self, R: int, e: Effect, rng: np.random.Generator) -> tuple[int, list]:
        """The copy drawn at `(R, e)`: the production, then each child's effect given what the rest owes."""
        a = self.automaton
        prods = self.prods[R]
        owing = [[(f, t) for f, t in self.log_suffix(p)[0].items() if a.compose(self.plans[p][0], f) == e] for p in prods]
        i = choose([self.log_P[p] + np.logaddexp.reduce([t for _, t in owed], initial=-np.inf)
                    for p, owed in zip(prods, owing)], rng)
        p = int(prods[i])
        owed = owing[i][choose([t for _, t in owing[i]], rng)][0]
        pieces = self.plans[p][1]
        T = self.log_suffix(p)
        kids: list = [None] * len(pieces)
        for j, (ref, after) in enumerate(pieces):
            masses = self.log_beta[self.children[p][ref]]
            pairs = [(c, f) for c in masses for f in T[j + 1] if a.compose(a.compose(c, after), f) == owed]
            c, owed = pairs[choose([masses[c] + T[j + 1][f] for c, f in pairs], rng)]
            kids[ref] = c
        return p, kids


def _exp(masses: dict) -> dict:
    return {e: math.exp(m) for e, m in masses.items()}


def _log_sums(terms: Any) -> dict:
    """`e ↦ ln Σ e^t` over the pairs `(e, t)` of `terms`."""
    groups: dict[Any, list[float]] = defaultdict(list)
    for e, t in terms:
        groups[e].append(t)
    return {e: ts[0] if len(ts) == 1 else float(np.logaddexp.reduce(ts)) for e, ts in groups.items()}

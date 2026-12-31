"""A tour of the sweep (V.D13–V.D17): a bare grammar in, ever larger and more varied derivations out.

Run with `python examples/sweep_tour.py [budget]` (about fifteen seconds). It builds the flat base of a small grammar, reads
a few stage records, draws from the sweep at several counts, checks the run's repeat fraction
against the budget, and lists the first derivations in both enumeration orders.
"""

from __future__ import annotations

import scfg
from scfg.bases import FlatBase
from scfg.enumeration import enumerate as enumerate_derivations
from scfg.sweep import Sweep

GRAMMAR = """
    expr -> expr "+" term | term
    term -> "x" | "(" expr ")"
"""


def main(budget: float = 0.05) -> None:
    g = scfg.Grammar.from_text(GRAMMAR)
    base = FlatBase().build(g)  # the flat law at x_U: every derivation of a size equally likely
    print("the flat base (unit charge, shares read off the chart from the flat law):")
    print(base)

    sweep = Sweep(base, budget=budget)
    print(f"\nsweep: budget {budget}, route {sweep.route}")
    for count in (1, 30, 300, 3000):
        stage = sweep.stage(count)
        print(f"  {stage!r}")
        print(f"     expected size {stage.expected_size:.2f}, "
              f"stationarity residual {stage.stationarity_residual:.1e}, "
              f"truncation gap {stage.truncation.gap:.2e} (η = {stage.truncation.tolerance})")

    print("\ndraws (count: text), stateless in the count — draw(count, seed) is reproducible:")
    for count in (1, 2, 3, 100, 1000, 3000):
        d = sweep.draw(count, seed=7)
        print(f"  {count:5d}: |τ| = {d.size:3d}  {d.text}")
    assert sweep.draw(1000, seed=7) == sweep.draw(1000, seed=7)

    N = sweep.clock.end(4)
    seen = set()
    for count, d in sweep.draws(seed=11):
        seen.add(d)
        if count == N:
            break
    print(f"\nrun through N = {N}: {len(seen)} distinct derivations, repeat fraction "
          f"{1 - len(seen) / N:.3f} against the budget {budget} "
          f"(expected: {sweep.stage(N).repeat.value:.4f})")

    print("\nenumeration — canonical (by size, then canonically) and by probability of the base:")
    print("  canonical:  ", [d.text for d in enumerate_derivations(g, first=0, count=8)])
    print("  probability:", [d.text for d in enumerate_derivations(base, first=0, count=8, order="probability")])


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("budget", nargs="?", type=float, default=0.05, help="the repeat budget of the sweep (default 0.05)")
    main(ap.parse_args().budget)

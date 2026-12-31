"""G85 -- a share transfer moves the law and the solved charges one way.

Guarantee G85 (quoted):

    "The same for a share (I.39): transfer share from one production of a rule to another, every charge and every
    other share held, and re-solve; the receiver is drawn strictly more often and the giver strictly less; every
    solved charge moves one way — down when the receiver was the cheaper of the two, up when it was the dearer,
    exactly at the rules from which the rule can be reached and proportionally most at that rule — the other rows
    follow by self-compensation with no edit, and the two productions keep the order of their solved charges through
    them along the whole transfer. Change any number of shares of one rule: every solved charge again moves one way,
    against the sign of the sum of the changes, each divided by the solved charge through its production (I.39(f))."

I.39(a)–(d) and the witness W-I.39. Lean: `PricedGrammars.Book.ChapterI.isShareTransfer_chart_receiver_lt`,
`PricedGrammars.Book.ChapterI.isShareTransfer_chart_giver_lt`,
`PricedGrammars.Book.ChapterI.isShareTransfer_chargedLfp_lt_iff_reach`,
`PricedGrammars.Book.ChapterI.isShareTransfer_sign_prodChargeFun_sub`,
`PricedGrammars.Book.ChapterI.witness_shareTransferGrammar_values_after`. Public entry: `PricedGrammar.share_transfer`.

The clause-by-clause check over the whole battery at random transfers (the receiver up and the giver down, the
rivals by `g(R)/g(r)`; every solved charge one way, strictly exactly at the rules reaching `R`; the largest
proportional change at `R`; self-compensation elsewhere; no sign reversal; the equality case) is
`tests/test_priced.py::test_share_transfer_moves_the_law_as_I_39_states` and
`test_share_transfer_between_equally_dear_productions_moves_only_their_row`, with the witness `tests/witnesses/W_I_39.py`;
this file holds the guarantee's quote and checks the witness's exact values and the order "along the whole transfer"
(a grid of `δ` up to the giver's whole share less one percent). Oracle: the witness's rational values, by hand.
"""

from __future__ import annotations

import numpy as np
import pytest
from witnesses import W_I_39 as W


def test_witness_values_before_and_after_the_transfer():
    """W-I.39: `Γ̄`, `Γ̄(·)` and the rows before and after the transfer of `δ = 1/2` from `u` to `t`, exact rationals."""
    before, after = W.before(), W.after()
    for state, priced in ((W.BEFORE, before), (W.AFTER, after)):
        for rule, value in state["rule"].items():
            assert priced.solved_charge[rule] == pytest.approx(float(value), rel=1e-14)
        for key, value in state["through"].items():
            assert priced.solved_charge_through[key] == pytest.approx(float(value), rel=1e-14)
        for key, value in state["law"].items():
            assert priced.probabilities[key] == pytest.approx(float(value), rel=1e-14)
    assert np.array_equal(after.charge.array, before.charge.array)


def test_one_way_along_the_whole_transfer():
    """I.39 on the witness, along `δ` from 1% to 99% of the giver's share: the receiver (the cheaper) gains, the giver
    loses, every solved charge falls (the receiver was the cheaper), monotonically in `δ`, and the receiver stays the
    cheaper of the two through it."""
    before = W.before()
    giver_share = before.shares[W.GIVER]
    last = before
    for frac in np.linspace(0.01, 0.99, 25):
        now = before.share_transfer(W.RECEIVER, W.GIVER, float(frac * giver_share))
        assert now.probabilities[W.RECEIVER] > last.probabilities[W.RECEIVER]
        assert now.probabilities[W.GIVER] < last.probabilities[W.GIVER]
        assert np.all(now.solved_charge.array < last.solved_charge.array)
        assert now.solved_charge_through[W.RECEIVER] < now.solved_charge_through[W.GIVER]
        last = now

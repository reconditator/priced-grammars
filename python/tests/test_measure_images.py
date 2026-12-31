"""Discovery for forgotten images' surface (`scfg.measure.images`): arguments, refusals, the identity map.

The guarantee checks and the witnesses are in `tests/guarantees/test_g103_images.py`.
"""

import pytest

import scfg
from scfg import measure
from scfg.errors import InvalidArgument, Refused, WrongType


def test_identity_map_reads_the_derivation_law():
    p = scfg.Grammar.from_text('S -> "a" S | "b"').import_probabilities({"S": [0.5, 0.5]})
    b = measure.image_powered_sum(p, lambda d: d, 1.0, 20)
    assert b.lower == pytest.approx(1 - 2 ** -20, rel=1e-12) and b.upper == pytest.approx(1.0)
    assert b.images == 20
    assert measure.fibre_bound(p, lambda d: d, 5).by_horizon == (1, 1, 1, 1, 1)
    assert measure.distinct_bound(p, 100, 0.5) == pytest.approx(10 * measure.powered_sums(p, 0.5)["S"], rel=1e-9)
    assert measure.distinct_bound(p, 100, 0.5, image_sum=2.0) == pytest.approx(20.0)
    assert measure.distinct_images(p.sample(50, seed=1), lambda d: 0) == 1


@pytest.mark.parametrize("letter", ["a", "b"])
def test_the_fibre_bound_is_the_largest_fibre_not_the_last(letter):
    """`S → a S | b S | c` has `2^{n−1}` derivations of size `n`, half of them starting with each letter. The map that
    sends those with one letter in front to one image and keeps the others apart has fibres of
    `1 + 2 + … + 2^{n−2}` derivations up to size `n`, whichever letter is listed last."""
    p = scfg.Grammar.from_text('S -> "a" S | "b" S | "c"').price()
    profile = measure.fibre_bound(p, lambda d: d.text[0] if d.text[0] == letter else d.text, 6)
    assert profile.by_horizon == (1, 1, 3, 7, 15, 31) and profile.largest == 31


def test_refusals():
    p = scfg.Grammar.from_text('S -> S S | "a" | "b"').price()
    with pytest.raises(InvalidArgument):
        measure.image_powered_sum(p, lambda d: d.text, 0.0, 3)
    with pytest.raises(InvalidArgument):
        measure.image_powered_sum(p, lambda d: d.text, 1.5, 3)
    with pytest.raises(WrongType):
        measure.fibre_bound(p, "text", 3)
    with pytest.raises(InvalidArgument):
        measure.distinct_bound(p, -1, 0.5)
    with pytest.raises(Refused):
        measure.image_powered_sum(p, lambda d: d.text, 0.5, 40)

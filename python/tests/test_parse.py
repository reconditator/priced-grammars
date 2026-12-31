"""Readers and writers: the text form and fuzzingbook JSON, with round trips over the battery."""

import pathlib

import pytest

from grammars import BATTERY
from scfg import Grammar, GrammarError, InvalidArgument, Ref

EXAMPLES = pathlib.Path(__file__).resolve().parent.parent / "grammars"


def test_text_features():
    g = Grammar.from_text('''
        # a comment line
        list -> item ", " list    # trailing comment
              | item [cost=0.5, label=last]
              | ε
        item -> 'it\\'s' | "tab\\t" | digit-pair
        digit-pair -> "0" "1"
    ''')
    assert g.start == "list" and g.n.tolist() == [3, 3, 1]
    assert g.production("list", 0).body == (Ref("item"), ", ", Ref("list"))
    assert g.production("list", 1).cost == 0.5 and g.production("list", 1).label == "last"
    assert g.production("list", 2).body == ()
    assert g.production("item", 0).body == ("it's",)
    assert g.production("item", 1).body == ("tab\t",)
    assert g.production("item", 2).body == (Ref("digit-pair"),)


@pytest.mark.parametrize("text", [
    'S -> "a" |',            # empty production without ε
    'S -> "a" ε',            # ε not alone
    'S -> "a"\nS -> "b"',    # defined twice
    '| "a"',                 # continuation before any rule
    'S -> "a" [weight=2]',   # unknown attribute
    'S -> "unterminated',
])
def test_text_errors(text):
    with pytest.raises(GrammarError):
        Grammar.from_text(text)


def test_text_start_override():
    assert Grammar.from_text('A -> B | "a"\nB -> "b"', start="B").rules == ("B",)


def test_json_forms():
    data = {
        "<start>": [["<expr>"]],
        "<expr>": ["<term> + <expr>", ["<term>"], [["<ghost>"], {"cost": 1.5}]],
        "<term>": ["x", ""],
    }
    g = Grammar.from_json(data, undefined="token")
    assert g.start == "start"
    assert g.production("expr", 0).body == (Ref("term"), " + ", Ref("expr"))
    assert g.production("expr", 2).body == ("<ghost>",) and g.production("expr", 2).cost == 1.5
    assert g.production("term", 1).body == ()


def test_json_marked_start_and_first_key():
    marked = {"<A>": [["a"]], "<<B>>": [["<A>"]]}
    assert Grammar.from_json(marked).start == "B"
    assert Grammar.from_json({"<A>": [["<B>"]], "<B>": [["b"]]}).start == "A"
    assert Grammar.from_json({"<A>": [["a"]], "<B>": [["<A>"]]}, start="<B>").start == "B"


def test_json_rejects_unknown_options():
    with pytest.raises(GrammarError):
        Grammar.from_json({"<S>": [["a", {"prob": 0.3}]]})


@pytest.mark.parametrize("make", BATTERY)
def test_round_trips(make):
    g = make()
    assert Grammar.from_text(g.to_text()) == g
    assert Grammar.from_json(g.to_json()) == g


def test_json_writer_marks_start_when_another_rule_is_named_start():
    g = Grammar.from_text('top -> start\nstart -> "s"')
    assert '"<<top>>"' in g.to_json() and Grammar.from_json(g.to_json()) == g


def test_json_writer_refuses_a_token_spelled_like_a_reference():
    with pytest.raises(GrammarError):
        Grammar({"S": [["<S>"], [Ref("S"), Ref("S")]]}).to_json()
    with pytest.raises(GrammarError, match="text form"):
        Grammar({"S": [["<y>"], [Ref("S"), Ref("S")]]}).to_json()


def test_json_key_collision_is_an_error():
    """`<a>` and `<<a>>` name one rule; the reader refuses instead of overwriting."""
    with pytest.raises(GrammarError, match="both define rule 'a'"):
        Grammar.from_dict({"<start>": [["<a>"]], "<a>": [["x"]], "<<a>>": [["y"]]})


def test_undefined_reference_spelling_is_an_error_by_default():
    data = {"<S>": [["<y>", "a"]]}
    with pytest.raises(GrammarError, match="<y> looks like a reference but no rule 'y' is defined"):
        Grammar.from_dict(data)
    g = Grammar.from_dict(data, undefined="token")
    assert g.production("S", 0).body == ("<y>", "a")
    assert Grammar.from_dict({"<S>": [["<>"]]}).production("S", 0).body == ("<>",)
    with pytest.raises(InvalidArgument):
        Grammar.from_dict(data, undefined="maybe")


def test_from_dict_and_from_json_agree():
    data = {"<S>": [["<S>", "<S>"], ["a"]]}
    import json

    assert Grammar.from_dict(data) == Grammar.from_json(json.dumps(data)) == Grammar.from_json(data)


def test_missing_file_is_file_not_found():
    with pytest.raises(FileNotFoundError):
        Grammar.load("/nonexistent/grammar.json")


def test_files(tmp_path):
    g = BATTERY[0]()
    for name in ("g.json", "g.cfg"):
        g.save(str(tmp_path / name))
        assert Grammar.load(str(tmp_path / name)) == g


@pytest.mark.parametrize("path", sorted(p for p in EXAMPLES.glob("*") if p.suffix in (".json", ".cfg")), ids=lambda p: p.name)
def test_example_grammars_load_and_price(path):
    g = Grammar.load(str(path))
    assert g.price().spectral_radius() < 1


# -- rule names with spaces and punctuation (fuzzingbook generator files) -------------------------


@pytest.mark.parametrize("name, keys", [("python_smallfunc.json", 49), ("c_smallfunc.json", 47)])
def test_real_world_grammars_with_spaced_names_load_price_and_sample(name, keys):
    """`<Simple Statement>` is a reference to the rule of that name, spaces included; no token is left that looks like one."""
    g = Grammar.load(EXAMPLES / name)
    assert len(g.rules) + len(g.pruned) == keys  # every key a rule; the pruned are unreachable
    assert "Simple Statement" in g.rules or "Simple Statement" in g.pruned
    tokens = {s for p in g.productions for s in p.body if isinstance(s, str)}
    assert not any(t[:1] == "<" and t[-1:] == ">" for t in tokens)
    p = g.price()
    assert p.spectral_radius() < 1
    assert all(d.size >= 1 for d in p.sample(20, seed=1))
    assert Grammar.from_text(g.to_text()) == g and Grammar.from_json(g.to_json()) == g


def test_spaced_names_in_the_text_form_are_backquoted():
    g = Grammar.from_dict({"<<Top Rule>>": [["<Sub-part (x)>", "!"]], "<Sub-part (x)>": [["a"], ["`b\\"]]})
    assert g.start == "Top Rule" and g.rules == ("Top Rule", "Sub-part (x)")
    text = g.to_text()
    assert text.startswith("`Top Rule` -> `Sub-part (x)` \"!\"")
    assert Grammar.from_text(text) == g
    odd = Grammar.from_text('`a \\` b \\\\` -> "x"')
    assert odd.start == "a ` b \\"
    assert Grammar.from_text(odd.to_text()) == odd


def test_expansion_strings_read_spaced_references():
    g = Grammar.from_dict({"<S>": ["<My Var> = <My Var>;"], "<My Var>": [["v"]]})
    assert g.rule("S")[0].body == (Ref("My Var"), " = ", Ref("My Var"), ";")


def test_brace_actions_are_tokens_and_an_unknown_name_is_an_error():
    g = Grammar.from_dict({"<S>": [["<{scope='push'}>", "x", "< spaced >", "<"]]})
    assert g.rule("S")[0].body == ("<{scope='push'}>", "x", "< spaced >", "<")
    for missing in ("<nope>", "<Not A Rule>"):
        with pytest.raises(GrammarError, match="looks like a reference"):
            Grammar.from_dict({"<S>": [[missing]]})
    assert Grammar.from_dict({"<S>": [["<Not A Rule>"]]}, undefined="token").rule("S")[0].body == ("<Not A Rule>",)

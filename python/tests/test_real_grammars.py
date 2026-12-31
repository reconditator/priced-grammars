"""The ANTLR converter (`tools/antlr2cfg.py`) on small snippets, and the converted real grammars of
`grammars/real/` (C, Java, PL/SQL): they load, pass the gate, price, and sample."""

import importlib.util
import json
import pathlib

import pytest

import scfg

ROOT = pathlib.Path(__file__).resolve().parent.parent
_spec = importlib.util.spec_from_file_location("antlr2cfg", ROOT / "tools" / "antlr2cfg.py")
antlr2cfg = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(antlr2cfg)
convert = antlr2cfg.convert


def cfg(src, start=None):
    return {k[1:-1]: v for k, v in convert("parser grammar P;\n" + src, start).items()}


def test_alternatives_tokens_literals_and_references():
    g = cfg("s : a ';' ID | EOF ;\na : 'x' ;")
    assert g["s"] == [["<a>", ";", "ID"], ["EOF"]]
    assert g["a"] == [["x"]]


def test_ebnf_forms_atoms():
    g = cfg("s : a? b* c+ ;\na : 'x' ;\nb : 'y' ;\nc : 'z' ;")
    assert g["s"] == [["<a_opt>", "<b_star>", "<c_plus>"]]
    assert g["a_opt"] == [["<a>"], []]
    assert g["b_star"] == [["<b>", "<b_star>"], []]
    assert g["c_plus"] == [["<c>", "<c_star>"]] and g["c_star"] == [["<c>", "<c_star>"], []]


def test_non_greedy_is_the_greedy_expansion():
    assert cfg("s : a*? ;\na : 'x';") == cfg("s : a* ;\na : 'x';")
    assert cfg("s : a+? a?? ;\na : 'x';")["s"] == [["<a_plus>", "<a_opt>"]]


def test_groups_and_suffixed_groups():
    g = cfg("s : (A | B) C ;")
    assert g["s"] == [["<s_group_1>", "C"]] and g["s_group_1"] == [["A"], ["B"]]
    g = cfg("s : (A B)* (C | D)? ;")
    assert g["s"] == [["<s_group_1_star>", "<s_group_2_opt>"]]
    assert g["s_group_1"] == [["A", "B"]] and g["s_group_2_opt"] == [["<s_group_2>"], []]
    assert cfg("s : (A B) C ;")["s"] == [["A", "B", "C"]]  # a one-alternative group is inlined


def test_labels_actions_predicates_options_stripped():
    g = cfg("""s [int x] returns [int y] locals [int z] options {k=1;} @init { foo(); }
        : x=a {act();} y+=b {p()}? <assoc=right> A  # Lbl
        | {only();} ;
        a : 'a' ; b : 'b' ;""")
    assert g["s"] == [["<a>", "<b>", "A"], []]


def test_sets_wildcard_empty_alternative_comments_and_lexer_rules():
    g = cfg("""/* c */ s : ~(A|B) . ~C | // line
        ;
        ID : [a-z]+ -> skip ;
        fragment DIGIT : [0-9] ;""")
    assert g["s"] == [["~A|B", "any token", "~C"], []] and set(g) == {"s"}


def test_the_wildcard_is_not_the_literal_dot():
    g = cfg("s : '[' . ']' | NAME '.' NAME | .* ;")
    assert g["s"] == [["[", "any token", "]"], ["NAME", ".", "NAME"], ["<lit_x2e_star>"]]
    assert g["lit_x2e_star"] == [["any token", "<lit_x2e_star>"], []]


LEXER = """lexer grammar L;
    SEMI : ';' ;  OPEN : '{' -> pushMode(M) ;  QUOTE : '\\'' ;
    ID : [a-z]+ ;  BOOL : 'true' | 'false' ;  PAIR : 'a' 'b' ;  fragment DOT : '.' ;
    mode M;  CLOSE : '}' -> popMode ;"""


def test_a_token_that_is_one_literal_is_written_as_the_literal():
    """`SEMI` and `';'` are one token of the language, so one terminal; a token that is anything else keeps its name."""
    assert antlr2cfg.lexer_literals(LEXER) == {"SEMI": ";", "OPEN": "{", "QUOTE": "'", "CLOSE": "}"}
    text = "parser grammar P;\ns : ID SEMI | ID ';' | OPEN BOOL CLOSE PAIR DOT QUOTE | ~(SEMI | ID) SEMI? ;"
    g = convert(text, None, LEXER)
    assert g["<s>"] == [["ID", ";"], ["ID", ";"], ["{", "BOOL", "}", "PAIR", "DOT", "'"], ["~;|ID", "<semi_opt>"]]
    assert g["<semi_opt>"] == [[";"], []]
    assert convert(text)["<s>"][0] == ["ID", "SEMI"]  # no lexer grammar at hand: the name
    assert cfg("s : SEMI ';' ;\nSEMI : ';' ;")["s"] == [[";", ";"]]  # a combined grammar carries its own lexer rules


def test_predicate_with_parentheses_and_inline_rule_syntax():
    g = cfg("s: (',' | {isCurrentTokenType(RPAR)}?) A;\nt: s;")
    assert g["s"] == [["<s_group_1>", "A"]] and g["s_group_1"] == [[","], []]


def test_start_and_undefined_reference():
    assert next(iter(convert("p : q ;\nq : 'x' ;", "q"))) == "<q>"
    with pytest.raises(antlr2cfg.AntlrError):
        convert("p : q ;")


def test_angled_literal_stays_loadable():
    g = scfg.Grammar.from_dict(convert("p : '<=>' | 'x' ;"))
    assert g.rules == ("p",)


GRAMMARS = {"c": "compilationUnit", "java": "compilationunit", "plsql": "sql_script", "python": "file_input"}
SOURCES = {"c": ("CParser.g4", "CLexer.g4"), "java": ("JavaParser.g4", "JavaLexer.g4"),
           "plsql": ("PlSqlParser.g4", "PlSqlLexer.g4"), "python": ("Python314Parser.g4", "Python314Lexer.g4")}


@pytest.mark.parametrize("name", GRAMMARS)
def test_converted_grammar_matches_the_original_converter(name):
    source, lexer = (ROOT / "grammars" / "real" / "antlr" / f for f in SOURCES[name])
    stored = json.loads((ROOT / "grammars" / "real" / f"{name}.json").read_text(encoding="utf-8"))
    assert stored == antlr2cfg.convert_file(source, GRAMMARS[name], lexer)


@pytest.mark.parametrize("name", GRAMMARS)
def test_no_token_of_a_real_grammar_goes_by_two_names(name):
    """No terminal is the name of a lexer rule that is one literal; and a statement of Java ends in `;`."""
    names = antlr2cfg.lexer_literals((ROOT / "grammars" / "real" / "antlr" / SOURCES[name][1]).read_text(encoding="utf-8"))
    g = scfg.Grammar.load(ROOT / "grammars" / "real" / f"{name}.json")
    tokens = {t for p in g.productions for t in p.content.tokens}
    # PL/SQL has a word PERIOD beside the token PERIOD, which is the dot: there the name is another token's literal
    assert [t for t in tokens if names.get(t, t) != t and t not in names.values()] == []
    if name == "java":
        g = scfg.Grammar.load(ROOT / "grammars" / "real" / "java.json", start="statement")
        assert scfg.parse_by_theorem.recognised(g.price(), [";"])
        assert scfg.parse_by_theorem.recognised(g.price(), ["return", "this", ";"])


@pytest.mark.slow
@pytest.mark.parametrize("name", GRAMMARS)
def test_real_grammar_loads_prices_and_samples(name):
    g = scfg.Grammar.load(str(ROOT / "grammars" / "real" / f"{name}.json"))
    assert g.start == GRAMMARS[name] and len(g.rules) > 200
    p = g.price()
    assert 0 < p.spectral_radius() < 1
    assert p.solved_charge[g.start] > 1
    ds = p.sample(20, seed=0)
    assert len(ds) == 20 and all(d.rule == g.start for d in ds)

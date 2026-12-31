# unread_hypotheses: the hypotheses no proof reads

`check.py` runs the reader `reader.lean` on the built package: first on the faults planted in it, then on every theorem of the library and
the Book. It prints each hypothesis that neither the rest of the statement nor the proof reads. Run it after a build, from the root of the
package: `python3 checks/unread_hypotheses/check.py`. It writes only under `.lake/checks/unread_hypotheses/` at the top of the repository; read the last line,
`STATUS: OK | FAIL`.

A finding has two ends: the hypothesis leaves the statement, or it stays, and the docstring says why: "Kept, though the proof does not
read it: ...". What stays is a row of `checks/accepted/unread_hypotheses.tsv`: the theorem, the hypothesis, the key of the statement, a rule, what the
rule names, and the sentence. A change of the statement or of the sentence reopens the row.

| rule | what it says | what the tool checks at every run | what a reader judges |
|---|---|---|---|
| `witness T` | a counterexample repeats a clause of the criterion `T` that it speaks of | the clause, or at least the hypothesis, stands in the statement of `T` | the sentence |
| `implied L` | the hypothesis follows from the others | the lemma `L` proves it from them; `L` is a theorem of the library or of `implied.lean` | the sentence |
| `defined D` | outside the condition the definition `D` has only a default value | `D` is applied below the hypothesis to a variable that it speaks of | that the value there is only a default |
| `object P` | it says what kind of object a variable is: a charge, a share vector, a number in its range | the shape of the hypothesis | that the kind of object belongs in the statement |
| `sentence` | none of these | that the sentence is in the docstring | the reason itself |

Whether a rule holds is asked at every run. The sentence itself is a matter of judgement: someone other than its writer reads it before the
row is added. `--judged FILE` holds the list against a record of who read what (`theorem<TAB>sentence<TAB>reader`); no such record is part of
the package. `--public FILE` writes the list as a page for a reader.

Limits. A hypothesis hidden behind a definition is not seen, nor one that the proof takes apart and packs again. A module that no root
imports is not read. The key can move when only the way Lean finds an instance has changed; the row then has to be read again though the
statement says the same. The shapes left out are listed at the head of `reader.lean`.

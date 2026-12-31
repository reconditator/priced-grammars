# The checks

`bash checks/check.sh help` lists them. `check.sh` alone builds the library and runs the quick ones (`docs/VERIFICATION.md`
describes them); `check.sh long` runs those of this page. Each needs the built package and python3, writes only under
`.lake/checks/<name>/` at the top of the repository (`CHECK_WORK` names another folder), and ends with one line, `STATUS: OK …` or `STATUS: FAIL …`.
`CHECK_JOBS` is the number of processes at once.

| name | file | what it asks |
|---|---|---|
| `lint` | `lint.py` | does any linter of batteries, or any style linter of the pinned mathlib that is a switch, find something in a module? Does `[Fintype X]` stand before `[DecidableEq X]` in every `variable` line? |
| `headers` | `headers.py` | has every module docstring the sections *Main results*, *Modeling decisions* and *Scope*? |
| `imports` | `imports/check.sh` | is every import line used, and public only where it has to be? Do the hubs import exactly their folders? |
| `docstrings` | `docstring_names.py` | is every declaration name that a docstring quotes a name of the library or of mathlib? |
| `duplicates` | `duplicates.py` | does a statement stand under two names, up to the names of its variables? |
| `hypotheses` | `hypotheses/check.py` | can the assumptions of each statement of `Book/` hold together? A checked instance answers yes; a proof of `False` answers no |
| `unread` | `unread_hypotheses/check.py` | does a theorem ask for something that its proof does not read? |
| | `links.py` | do the links from the books into the library point at the file and the line of what they name? (run by the repository's `validate.sh`; without the books beside this package it has nothing to read) |

## What is let through

`accepted/` holds one list for each check that has exceptions, with the reason beside each. A list is read both ways: a finding
that is not on it fails the check, and so does a row whose finding is gone. The lists of headers and duplicates are empty.

## Can a check fail?

`bash checks/check.sh selftest` plants faults in copies and asks that each is seen: a long line, a definition without a
docstring, a dead name, a second name for a statement, a missing section, wrong import lines, assumptions that contradict each
other. Nothing in the package is changed. The check of the unread hypotheses reads its planted faults at the head of every run.

## What they do not see

None of them says that a statement means what its docstring says, or that a sentence of a docstring is true: that is for a
reader. `hypotheses` finds a contradiction only up to two theorems of the library deep, and shows that a statement speaks of
something, not that the case is an interesting one. The limits of each check stand at the head of its file.

"""The exceptions of the package: every refusal says what failed and where.

Every error the package raises on purpose derives from `ScfgError`:
- `GrammarError` (also a `ValueError`): the input does not describe an admissible grammar, charge or
  share vector; `NotProductive` is the case of a rule that cannot finish.
- `UnknownName` (also a `KeyError`): a rule name or production key that the grammar does not have.
- `InvalidArgument` (also a `ValueError`) and `WrongType` (also a `TypeError`): a caller's argument
  with a bad value (a negative count, an unknown mode) or of the wrong kind (a string as a seed).
- `OutOfRange` (also an `IndexError`): a position past the end (a rank beyond the derivations of a
  size, an index beyond a finite grammar's derivations, a size beyond a table's horizon).
- `Refused`: an input the program can read but does not admit (IMPORT, I.27, G51); `Undecided` is the
  refusal of a finite/infinite verdict the floats cannot certify either way (`scfg.certify`: every such verdict
  rests on a certificate checked under outward rounding);
  `Unrepresentable` the refusal of an object a proved statement says exists but which lies beyond
  what double precision certifies (the flat base's parameter within rounding of the singular point).
- `SolveFailed`: the solver could not verify the fixed point it found; no unverified `Γ̄` is returned.
Reading a file that does not exist raises Python's own `FileNotFoundError`.
`StallWarning` (a `UserWarning`, not an error) flags a base whose sweep is predicted to stall.

## Implements
I.D5 (what the program admits) as error types: an input that is not a grammar is a
`GrammarError`; a grammar with a rule that cannot finish is `NotProductive`; an input the program
declines to read (a critical or supercritical law at IMPORT's test, I.27, G51) is `Refused`.

## Scope
Types only. The checks that raise the errors live with the objects they check.
"""

from __future__ import annotations

from collections.abc import Iterable
from typing import Any


class ScfgError(Exception):
    """The base of every error the package raises on purpose. Each can be pickled (a worker process hands
    it back whole): it is rebuilt from its message and its fields, not by calling its constructor again."""

    def __reduce__(self) -> tuple[Any, ...]:
        return _rebuilt, (type(self), self.args, dict(self.__dict__))


def _rebuilt(kind: type, args: tuple[Any, ...], fields: dict[str, Any]) -> ScfgError:
    error = kind.__new__(kind, *args)
    error.__dict__.update(fields)
    return error


class GrammarError(ScfgError, ValueError):
    """The input does not describe an admissible grammar, charge or share vector.

    Examples: a reference to an undefined rule, a negative cost, a non-positive charge, shares
    that do not sum to the production count of their rule. The message names the rule or production.
    """


class NotProductive(GrammarError):
    """Some rule reachable from the start has no finite derivation (I.D1).

    `rules` lists those rules by name; `hint`, when given, says why in grammar terms. A
    non-productive rule admits no subcritical pricing at any charge or share vector (I.10(a)), so the
    grammar is not admitted.
    """

    def __init__(self, rules: Iterable[str], hint: str | None = None):
        self.rules = tuple(rules)
        self.hint = hint
        message = "not productive: no finite derivation from rule(s) " + ", ".join(self.rules)
        super().__init__(message + (f" ({hint})" if hint else ""))


class UnknownName(ScfgError, KeyError):
    """A rule name or a production key `(rule, i)` that the grammar does not have.

    `name` is what was asked for; the message lists the names that exist.
    """

    def __init__(self, name: object, available: Iterable[object], what: str = "name"):
        self.name = name
        names = [repr(a) for a in available]
        listing = ", ".join(names[:12]) + (", …" if len(names) > 12 else "")
        self.message = f"no {what} {name!r}; there {'is' if len(names) == 1 else 'are'}: {listing or 'none'}"
        super().__init__(self.message)

    def __str__(self) -> str:  # KeyError would print the repr of the message
        return self.message


class InvalidArgument(ScfgError, ValueError):
    """An argument has a value the operation does not accept (a negative count, an unknown mode)."""


class WrongType(ScfgError, TypeError):
    """An argument is of the wrong kind (a string where a seed or a charge is expected)."""


class OutOfRange(ScfgError, IndexError):
    """A position past the end: a rank or index beyond the derivations there are, a size beyond the
    tables' reach. The message says what range exists."""


class Refused(ScfgError):
    """The program declines an input it can read but does not admit (IMPORT, I.27, G51).

    `reason` is a sentence saying why; `spectral_radius` is the measured spectral radius of the
    input law's mean matrix when the refusal is about criticality, else None.
    """

    def __init__(self, reason: str, spectral_radius: float | None = None):
        self.reason = reason
        self.spectral_radius = spectral_radius
        super().__init__(reason)


class Undecided(Refused):
    """A finite/infinite verdict the floats cannot certify either way (`scfg.certify`).

    Neither a checked supersolution (finite) nor a checked divergence vector (infinite) holds under
    outward rounding: the input sits within rounding of a boundary (a radius or an abscissa of
    convergence) or of criticality. The program refuses rather than guess. `certificate` is the
    `FinitenessCertificate` (or a summary) with the numbers that were tried; `spectral_radius` the
    float estimate when the verdict was about one.
    """

    def __init__(self, reason: str, certificate: object = None, spectral_radius: float | None = None):
        self.certificate = certificate
        super().__init__(reason, spectral_radius)


class Unrepresentable(Refused):
    """An object the book proves exists, which double precision cannot certify.

    Raised in place of installing any other object: the flat base's parameter `x_U` exists and lies
    strictly below the singular point (I.30(b)), but on some grammars it sits within rounding of it,
    where the counting series cannot be certified. The reason names the gap with certified numbers:
    `target` (what was to be met, `n̄_U`), `reached` (the best the floats certify, `n̄` at
    `parameter`), `parameter` (the largest certified parameter) and `refused_at` (the first parameter
    refused beyond it).
    """

    def __init__(self, reason: str, target: float, reached: float, parameter: float, refused_at: float):
        self.target = target
        self.reached = reached
        self.parameter = parameter
        self.refused_at = refused_at
        super().__init__(reason)


class NotFormed(Refused, NotImplementedError):
    """An object the package never writes out, asked of a drawer that has none: the skeleton priced at the door share
    vector (`Drawer.oracle()`) of Laps or of the reach label. The draws and their densities do not need it."""


class StallWarning(UserWarning):
    """A base whose sweep is predicted to stall (`scfg.bases.stall_guard`): V.24(l)'s floor on the stage
    laws' expected size, once the sizes too short to supply the draws fade, is far above those sizes."""


class SolveFailed(ScfgError):
    """The solver could not verify the fixed point `Γ̄` (I.10).

    `residual` is the relative residual `max_R |Φ(x)(R) − x(R)| / x(R)` of the best state reached
    (NaN when none was reached). The package never returns a `Γ̄` it has not verified.
    """

    def __init__(self, reason: str, residual: float = float("nan")):
        self.reason = reason
        self.residual = residual
        super().__init__(reason)

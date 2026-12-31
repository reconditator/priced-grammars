"""Every public name says what it is: each public class, function, method and property of the package has a docstring."""

import importlib
import inspect
import pkgutil

import scfg


def _public(module):
    listed = getattr(module, "__all__", None)
    return listed or [n for n, o in vars(module).items()
                      if not n.startswith("_") and getattr(o, "__module__", "") == module.__name__]


def _objects():
    names = {}
    for m in pkgutil.walk_packages(scfg.__path__, "scfg."):
        module = importlib.import_module(m.name)
        for n in _public(module):
            value = getattr(module, n)
            if inspect.isclass(value) or inspect.isfunction(value):
                names.setdefault(value, f"{value.__module__}.{n}")
    return names


def _function(member):
    """The function behind a method, a property, a cached property or a class method; None for a field or a constant."""
    for attribute in ("fget", "func", "__func__"):
        member = getattr(member, attribute, None) or member
    return member if inspect.isfunction(member) else None


def test_every_public_name_has_a_docstring():
    bare = []
    for value, name in _objects().items():
        if not (value.__doc__ or "").strip():
            bare.append(name)
        for k, member in (vars(value) if inspect.isclass(value) else {}).items():
            f = _function(member)
            if k.startswith("_") or f is None or f.__name__ != k:  # a field whose default is a function has its own words
                continue
            if not inspect.getdoc(getattr(value, k)):
                bare.append(f"{name}.{k}")
    assert bare == []

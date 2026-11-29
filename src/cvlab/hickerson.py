"""Hickerson's period-three orthogonal grammar as documented by David Bell."""

import json
from collections.abc import Iterable
from dataclasses import dataclass
from functools import reduce
from importlib.resources import files
from itertools import product

from cvlab.life import Pattern, translate


@dataclass(frozen=True)
class Fragment:
    first: str
    last: str
    cells: Pattern
    height: int
    exit_x: int


def _fragment(name: str, rows: list[str], top: int | None, bottom: int | None) -> Fragment:
    if name.endswith("-"):
        rows, top, bottom = rows[::-1], bottom, top
    origin = top if top is not None else bottom
    assert origin is not None
    live = frozenset(
        (x - origin, y) for y, row in enumerate(rows) for x, cell in enumerate(row) if cell == "O"
    )
    return Fragment(name, name, live, len(rows), 0 if bottom is None else bottom - origin)


_data = json.loads(files("cvlab").joinpath("data", "hickerson_p3.json").read_text(encoding="utf-8"))
TRANSITIONS = frozenset(
    edge for sources, targets in _data["transitions"] for edge in product(sources, targets)
)
STARTS = frozenset(f"{name}{phase}" for name, phase in product("ABC", range(3)))
ENDS = frozenset(f"{name}-" for name in STARTS)
COMPONENTS = {
    name: _fragment(name, **_data["components"][name[:2]])
    for name in sorted({name for edge in TRANSITIONS for name in edge})
}


def advance(symbol: str, amount: int = 1) -> str:
    return f"{symbol[0]}{(int(symbol[1]) + amount) % 3}{symbol[2:]}"


def join(upper: Fragment, lower: Fragment) -> Fragment:
    """Join fragments at their seam, preserving the remaining interfaces."""
    if (upper.last, lower.first) not in TRANSITIONS:
        raise ValueError(f"forbidden adjacency: {upper.last} -> {lower.first}")
    return Fragment(
        upper.first,
        lower.last,
        upper.cells | translate(lower.cells, (upper.exit_x, upper.height)),
        upper.height + lower.height,
        upper.exit_x + lower.exit_x,
    )


def assemble(symbols: Iterable[str], *, phase: int = 0) -> Pattern:
    """Evaluate a complete word at the requested relative phase."""
    word = tuple(symbols)
    if not word or word[0] not in STARTS or word[-1] not in ENDS:
        raise ValueError("word must start and end with the appropriate caps")
    for symbol in word:
        if symbol not in COMPONENTS:
            raise ValueError(f"unknown component: {symbol}")
    return reduce(join, (COMPONENTS[advance(symbol, phase)] for symbol in word)).cells

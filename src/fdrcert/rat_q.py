"""Zero-float exact rational arithmetic (`RatQ`) aligned with Pure-Init Lean 4.37.0.

All TCB certificate verification executes strictly over exact integers and `fractions.Fraction`.
Floating-point numbers, NaN/Inf, booleans, zero denominators, and unsafe > 2^53-1 JSON integers
are rejected at ingestion boundaries unless explicitly lifted via `lift_float_to_rat_q`.
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from fractions import Fraction
from typing import Any

MAX_SAFE_JSON_INT: int = (1 << 53) - 1  # 9_007_199_254_740_991 (IEEE-754 exact integer cliff)


class RatQError(ValueError):
    """Raised on malformed, non-finite, zero-denominator, or out-of-range RatQ inputs."""


def parse_rat_q(value: Any, *, enforce_safe_int: bool = True) -> Fraction:
    """Parse an exact rational strictly without allowing raw floats into the TCB.

    Accepted forms:
      - `Fraction`
      - `int` (excluding `bool`), bounded by `|n| <= 2^53 - 1` when `enforce_safe_int=True`
      - canonical string `"p/q"` or integer string `"p"` with `q > 0`
      - 2-tuple/list `(num, den)` of exact `int`s with `den > 0`
    """
    if isinstance(value, bool):
        raise RatQError("Boolean values are not valid RatQ rationals.")
    if isinstance(value, float):
        if not math.isfinite(value):
            raise RatQError(f"Non-finite float rejected in RatQ TCB: {value!r}")
        raise RatQError("Raw float rejected in zero-float TCB; lift explicitly via lift_float_to_rat_q().")
    if isinstance(value, Fraction):
        if enforce_safe_int and (
            abs(value.numerator) > MAX_SAFE_JSON_INT or value.denominator > MAX_SAFE_JSON_INT
        ):
            raise RatQError(f"Fraction component exceeds 2^53-1 safe cliff: {value}")
        return value
    if isinstance(value, int):
        if enforce_safe_int and abs(value) > MAX_SAFE_JSON_INT:
            raise RatQError(f"Integer exceeds 2^53-1 safe cliff: {value}")
        return Fraction(value, 1)
    if isinstance(value, str):
        raw = value.strip()
        if not raw:
            raise RatQError("Empty string is not a valid RatQ rational.")
        lower = raw.lower()
        if lower in {"nan", "+nan", "-nan", "inf", "+inf", "-inf", "infinity", "+infinity", "-infinity"}:
            raise RatQError(f"Non-finite string rejected: {value!r}")
        if "/" in raw:
            parts = raw.split("/")
            if len(parts) != 2:
                raise RatQError(f"Invalid rational string: {value!r}")
            try:
                num = int(parts[0].strip())
                den = int(parts[1].strip())
            except ValueError as exc:
                raise RatQError(f"Non-integer rational component in {value!r}") from exc
            if den <= 0:
                raise RatQError(f"RatQ denominator must be strictly positive, got {den}")
            if enforce_safe_int and (abs(num) > MAX_SAFE_JSON_INT or den > MAX_SAFE_JSON_INT):
                raise RatQError(f"RatQ component exceeds 2^53-1 safe cliff: {value!r}")
            return Fraction(num, den)
        if "." in raw or "e" in lower:
            raise RatQError(f"Decimal/float string rejected in zero-float RatQ TCB: {value!r}")
        try:
            num = int(raw)
        except ValueError as exc:
            raise RatQError(f"Invalid integer rational string: {value!r}") from exc
        if enforce_safe_int and abs(num) > MAX_SAFE_JSON_INT:
            raise RatQError(f"Integer exceeds 2^53-1 safe cliff: {value!r}")
        return Fraction(num, 1)
    if isinstance(value, (tuple, list)) and len(value) == 2:
        num_raw, den_raw = value
        if isinstance(num_raw, bool) or isinstance(den_raw, bool):
            raise RatQError("Boolean tuple components are not valid RatQ rationals.")
        if not isinstance(num_raw, int) or not isinstance(den_raw, int):
            raise RatQError("RatQ pair must consist of exact ints.")
        if den_raw <= 0:
            raise RatQError(f"RatQ denominator must be strictly positive, got {den_raw}")
        if enforce_safe_int and (abs(num_raw) > MAX_SAFE_JSON_INT or den_raw > MAX_SAFE_JSON_INT):
            raise RatQError(f"RatQ pair exceeds 2^53-1 safe cliff: ({num_raw}, {den_raw})")
        return Fraction(num_raw, den_raw)
    raise RatQError(f"Unsupported RatQ value type: {type(value).__name__}")


def parse_nat(value: Any, *, enforce_safe_int: bool = True) -> int:
    """Parse a non-negative exact integer (`Nat`), rejecting booleans, floats, and > 2^53-1."""
    if isinstance(value, bool) or not isinstance(value, int):
        raise RatQError(f"Expected exact non-negative int, got {type(value).__name__}")
    if value < 0:
        raise RatQError(f"Expected non-negative Nat, got {value}")
    if enforce_safe_int and value > MAX_SAFE_JSON_INT:
        raise RatQError(f"Nat exceeds 2^53-1 safe cliff: {value}")
    return value


def lift_float_to_rat_q(value: float, *, max_denominator: int = 1_000_000) -> Fraction:
    """Untrusted numeric-to-exact lifting seam with NaN/Inf rejection and bounded denominator."""
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise RatQError(f"Expected finite numeric value to lift, got {type(value).__name__}")
    fval = float(value)
    if not math.isfinite(fval):
        raise RatQError(f"Non-finite float rejected at lifting seam: {value!r}")
    if max_denominator <= 0 or max_denominator > MAX_SAFE_JSON_INT:
        raise RatQError(f"Invalid max_denominator: {max_denominator}")
    lifted = Fraction(fval).limit_denominator(max_denominator)
    if abs(lifted.numerator) > MAX_SAFE_JSON_INT or lifted.denominator > MAX_SAFE_JSON_INT:
        raise RatQError(f"Lifted fraction exceeds 2^53-1 safe cliff: {lifted}")
    return lifted


def format_rat_q(value: Fraction) -> str:
    """Format a Fraction canonically as `num/den` matching Lean `RatQ.toCanonicalString`."""
    return f"{value.numerator}/{value.denominator}"


def sum_q(xs: Sequence[Fraction]) -> Fraction:
    total = Fraction(0, 1)
    for x in xs:
        total += x
    return total


def dot_q(xs: Sequence[Fraction], ys: Sequence[Fraction]) -> Fraction:
    if len(xs) != len(ys):
        raise RatQError(f"Vector length mismatch in dot_q: {len(xs)} != {len(ys)}")
    total = Fraction(0, 1)
    for x, y in zip(xs, ys, strict=True):
        total += x * y
    return total


def zip_sub_q(xs: Sequence[Fraction], ys: Sequence[Fraction]) -> list[Fraction]:
    if len(xs) != len(ys):
        raise RatQError(f"Vector length mismatch in zip_sub_q: {len(xs)} != {len(ys)}")
    return [x - y for x, y in zip(xs, ys, strict=True)]


def tv_l1_q(xs: Sequence[Fraction], ys: Sequence[Fraction]) -> Fraction:
    if len(xs) != len(ys):
        raise RatQError(f"Vector length mismatch in tv_l1_q: {len(xs)} != {len(ys)}")
    total = Fraction(0, 1)
    for x, y in zip(xs, ys, strict=True):
        total += abs(x - y)
    return total


def harmonic_q(n: int) -> Fraction:
    """Exact nth harmonic number H_n = sum_{k=1}^n 1/k."""
    if n < 0:
        raise RatQError(f"Harmonic index must be non-negative, got {n}")
    total = Fraction(0, 1)
    for k in range(1, n + 1):
        total += Fraction(1, k)
    return total


def is_non_decreasing_q(xs: Sequence[Fraction]) -> bool:
    return all(xs[i] <= xs[i + 1] for i in range(len(xs) - 1))

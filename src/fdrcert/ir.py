"""Canonical exact rational `FDRCertIR` dataclasses and strict JSON/SHA-256 ingestion.

Mirrors the Lean 4.37.0 `FDRCert.Checkers` certificate structs (`FD1aCert`..`FD5bCert`)
one-to-one with strict unknown-key rejection and deterministic SHA-256 fingerprinting.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from fdrcert.rat_q import RatQError, format_rat_q, parse_nat, parse_rat_q

_IGNORED_ENVELOPE_KEYS = frozenset({"_meta", "toolSummary"})


class IRSchemaError(ValueError):
    """Raised when an IR payload has missing keys, unknown keys, or invalid types."""


def _validate_keys(data: dict[str, Any], required: frozenset[str], name: str) -> None:
    if not isinstance(data, dict):
        raise IRSchemaError(f"{name} payload must be a JSON object.")
    keys = set(data.keys()) - _IGNORED_ENVELOPE_KEYS
    unknown = sorted(keys - required)
    if unknown:
        raise IRSchemaError(f"{name} contains unknown schema key(s): {unknown}")
    missing = sorted(required - keys)
    if missing:
        raise IRSchemaError(f"{name} missing required schema key(s): {missing}")


def _parse_q_list(raw: Any, field: str) -> tuple[Fraction, ...]:
    if not isinstance(raw, (list, tuple)):
        raise IRSchemaError(f"Field '{field}' must be a sequence of RatQ values.")
    try:
        return tuple(parse_rat_q(item) for item in raw)
    except RatQError as exc:
        raise IRSchemaError(f"Invalid RatQ in '{field}': {exc}") from exc


def _parse_bool_list(raw: Any, field: str) -> tuple[bool, ...]:
    if not isinstance(raw, (list, tuple)):
        raise IRSchemaError(f"Field '{field}' must be a sequence of booleans.")
    out: list[bool] = []
    for item in raw:
        if not isinstance(item, bool):
            raise IRSchemaError(f"Field '{field}' requires exact bool items, got {type(item).__name__}")
        out.append(item)
    return tuple(out)


def _q(data: dict[str, Any], key: str) -> Fraction:
    try:
        return parse_rat_q(data[key])
    except RatQError as exc:
        raise IRSchemaError(f"Invalid RatQ in '{key}': {exc}") from exc


def _nat(data: dict[str, Any], key: str) -> int:
    try:
        return parse_nat(data[key])
    except RatQError as exc:
        raise IRSchemaError(f"Invalid Nat in '{key}': {exc}") from exc


@dataclass(frozen=True)
class FD1aCert:
    c: Fraction
    fw: Fraction
    f0: Fraction
    q0: Fraction
    beta: Fraction
    q: Fraction

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> FD1aCert:
        _validate_keys(data, frozenset({"c", "fw", "f0", "q0", "beta", "q"}), "FD1aCert")
        return cls(
            c=_q(data, "c"),
            fw=_q(data, "fw"),
            f0=_q(data, "f0"),
            q0=_q(data, "q0"),
            beta=_q(data, "beta"),
            q=_q(data, "q"),
        )

    def to_canonical_dict(self) -> dict[str, Any]:
        return {
            "beta": format_rat_q(self.beta),
            "c": format_rat_q(self.c),
            "f0": format_rat_q(self.f0),
            "fw": format_rat_q(self.fw),
            "q": format_rat_q(self.q),
            "q0": format_rat_q(self.q0),
        }


@dataclass(frozen=True)
class FD1bCert:
    m: int
    alpha: Fraction
    ws: tuple[Fraction, ...]
    ratios: tuple[Fraction, ...]
    q0: Fraction
    qr: Fraction
    beta: Fraction
    delta: Fraction

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> FD1bCert:
        _validate_keys(
            data,
            frozenset({"m", "alpha", "ws", "ratios", "q0", "qr", "beta", "delta"}),
            "FD1bCert",
        )
        return cls(
            m=_nat(data, "m"),
            alpha=_q(data, "alpha"),
            ws=_parse_q_list(data["ws"], "ws"),
            ratios=_parse_q_list(data["ratios"], "ratios"),
            q0=_q(data, "q0"),
            qr=_q(data, "qr"),
            beta=_q(data, "beta"),
            delta=_q(data, "delta"),
        )

    def to_canonical_dict(self) -> dict[str, Any]:
        return {
            "alpha": format_rat_q(self.alpha),
            "beta": format_rat_q(self.beta),
            "delta": format_rat_q(self.delta),
            "m": self.m,
            "q0": format_rat_q(self.q0),
            "qr": format_rat_q(self.qr),
            "ratios": [format_rat_q(x) for x in self.ratios],
            "ws": [format_rat_q(x) for x in self.ws],
        }


@dataclass(frozen=True)
class FD2aCert:
    m: int
    t: Fraction
    es: tuple[Fraction, ...]

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> FD2aCert:
        _validate_keys(data, frozenset({"m", "t", "es"}), "FD2aCert")
        return cls(
            m=_nat(data, "m"),
            t=_q(data, "t"),
            es=_parse_q_list(data["es"], "es"),
        )

    def to_canonical_dict(self) -> dict[str, Any]:
        return {
            "es": [format_rat_q(x) for x in self.es],
            "m": self.m,
            "t": format_rat_q(self.t),
        }


@dataclass(frozen=True)
class FD2bCert:
    m: int
    r: int
    j: int
    b: int
    alpha: Fraction
    pr: Fraction
    pj: Fraction
    gamma: Fraction
    gamma0: Fraction

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> FD2bCert:
        _validate_keys(
            data,
            frozenset({"m", "r", "j", "b", "alpha", "pr", "pj", "gamma", "gamma0"}),
            "FD2bCert",
        )
        return cls(
            m=_nat(data, "m"),
            r=_nat(data, "r"),
            j=_nat(data, "j"),
            b=_nat(data, "b"),
            alpha=_q(data, "alpha"),
            pr=_q(data, "pr"),
            pj=_q(data, "pj"),
            gamma=_q(data, "gamma"),
            gamma0=_q(data, "gamma0"),
        )

    def to_canonical_dict(self) -> dict[str, Any]:
        return {
            "alpha": format_rat_q(self.alpha),
            "b": self.b,
            "gamma": format_rat_q(self.gamma),
            "gamma0": format_rat_q(self.gamma0),
            "j": self.j,
            "m": self.m,
            "pj": format_rat_q(self.pj),
            "pr": format_rat_q(self.pr),
            "r": self.r,
        }


@dataclass(frozen=True)
class FD3aCert:
    m: int
    i: int
    r: int
    alpha: Fraction

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> FD3aCert:
        _validate_keys(data, frozenset({"m", "i", "r", "alpha"}), "FD3aCert")
        return cls(
            m=_nat(data, "m"),
            i=_nat(data, "i"),
            r=_nat(data, "r"),
            alpha=_q(data, "alpha"),
        )

    def to_canonical_dict(self) -> dict[str, Any]:
        return {
            "alpha": format_rat_q(self.alpha),
            "i": self.i,
            "m": self.m,
            "r": self.r,
        }


@dataclass(frozen=True)
class FD3bCert:
    alpha: Fraction
    ws: tuple[Fraction, ...]
    ds: tuple[bool, ...]
    m: int
    i: int
    level: Fraction

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> FD3bCert:
        _validate_keys(data, frozenset({"alpha", "ws", "ds", "m", "i", "level"}), "FD3bCert")
        return cls(
            alpha=_q(data, "alpha"),
            ws=_parse_q_list(data["ws"], "ws"),
            ds=_parse_bool_list(data["ds"], "ds"),
            m=_nat(data, "m"),
            i=_nat(data, "i"),
            level=_q(data, "level"),
        )

    def to_canonical_dict(self) -> dict[str, Any]:
        return {
            "alpha": format_rat_q(self.alpha),
            "ds": list(self.ds),
            "i": self.i,
            "level": format_rat_q(self.level),
            "m": self.m,
            "ws": [format_rat_q(x) for x in self.ws],
        }


@dataclass(frozen=True)
class FD4aCert:
    alpha: Fraction
    b: Fraction
    eps: Fraction
    iTot: Fraction

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> FD4aCert:
        _validate_keys(data, frozenset({"alpha", "b", "eps", "iTot"}), "FD4aCert")
        return cls(
            alpha=_q(data, "alpha"),
            b=_q(data, "b"),
            eps=_q(data, "eps"),
            iTot=_q(data, "iTot"),
        )

    def to_canonical_dict(self) -> dict[str, Any]:
        return {
            "alpha": format_rat_q(self.alpha),
            "b": format_rat_q(self.b),
            "eps": format_rat_q(self.eps),
            "iTot": format_rat_q(self.iTot),
        }


@dataclass(frozen=True)
class FD4bCert:
    nuPre: tuple[Fraction, ...]
    nuSuf: tuple[Fraction, ...]
    fPre: tuple[Fraction, ...]
    fSuf: tuple[Fraction, ...]
    alpha: Fraction

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> FD4bCert:
        _validate_keys(data, frozenset({"nuPre", "nuSuf", "fPre", "fSuf", "alpha"}), "FD4bCert")
        return cls(
            nuPre=_parse_q_list(data["nuPre"], "nuPre"),
            nuSuf=_parse_q_list(data["nuSuf"], "nuSuf"),
            fPre=_parse_q_list(data["fPre"], "fPre"),
            fSuf=_parse_q_list(data["fSuf"], "fSuf"),
            alpha=_q(data, "alpha"),
        )

    def to_canonical_dict(self) -> dict[str, Any]:
        return {
            "alpha": format_rat_q(self.alpha),
            "fPre": [format_rat_q(x) for x in self.fPre],
            "fSuf": [format_rat_q(x) for x in self.fSuf],
            "nuPre": [format_rat_q(x) for x in self.nuPre],
            "nuSuf": [format_rat_q(x) for x in self.nuSuf],
        }


@dataclass(frozen=True)
class FD5aCert:
    a: Fraction
    b: Fraction
    eps0: Fraction
    delta: Fraction
    rU: tuple[Fraction, ...]
    p: tuple[Fraction, ...]
    r: tuple[Fraction, ...]
    dp: tuple[Fraction, ...]
    dm: tuple[Fraction, ...]
    gp: tuple[Fraction, ...]
    gm: tuple[Fraction, ...]
    es: tuple[Fraction, ...]

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> FD5aCert:
        _validate_keys(
            data,
            frozenset({"a", "b", "eps0", "delta", "rU", "p", "r", "dp", "dm", "gp", "gm", "es"}),
            "FD5aCert",
        )
        return cls(
            a=_q(data, "a"),
            b=_q(data, "b"),
            eps0=_q(data, "eps0"),
            delta=_q(data, "delta"),
            rU=_parse_q_list(data["rU"], "rU"),
            p=_parse_q_list(data["p"], "p"),
            r=_parse_q_list(data["r"], "r"),
            dp=_parse_q_list(data["dp"], "dp"),
            dm=_parse_q_list(data["dm"], "dm"),
            gp=_parse_q_list(data["gp"], "gp"),
            gm=_parse_q_list(data["gm"], "gm"),
            es=_parse_q_list(data["es"], "es"),
        )

    def to_canonical_dict(self) -> dict[str, Any]:
        return {
            "a": format_rat_q(self.a),
            "b": format_rat_q(self.b),
            "delta": format_rat_q(self.delta),
            "dm": [format_rat_q(x) for x in self.dm],
            "dp": [format_rat_q(x) for x in self.dp],
            "eps0": format_rat_q(self.eps0),
            "es": [format_rat_q(x) for x in self.es],
            "gm": [format_rat_q(x) for x in self.gm],
            "gp": [format_rat_q(x) for x in self.gp],
            "p": [format_rat_q(x) for x in self.p],
            "r": [format_rat_q(x) for x in self.r],
            "rU": [format_rat_q(x) for x in self.rU],
        }


@dataclass(frozen=True)
class FD5bCert:
    lam: Fraction
    e1: Fraction
    e2: Fraction
    m0: Fraction
    es: tuple[Fraction, ...]

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> FD5bCert:
        _validate_keys(data, frozenset({"lam", "e1", "e2", "m0", "es"}), "FD5bCert")
        return cls(
            lam=_q(data, "lam"),
            e1=_q(data, "e1"),
            e2=_q(data, "e2"),
            m0=_q(data, "m0"),
            es=_parse_q_list(data["es"], "es"),
        )

    def to_canonical_dict(self) -> dict[str, Any]:
        return {
            "e1": format_rat_q(self.e1),
            "e2": format_rat_q(self.e2),
            "es": [format_rat_q(x) for x in self.es],
            "lam": format_rat_q(self.lam),
            "m0": format_rat_q(self.m0),
        }


FDRCertPayload = (
    FD1aCert
    | FD1bCert
    | FD2aCert
    | FD2bCert
    | FD3aCert
    | FD3bCert
    | FD4aCert
    | FD4bCert
    | FD5aCert
    | FD5bCert
)

PILLAR_CERT_CLASSES: dict[str, type[Any]] = {
    "FD1a": FD1aCert,
    "FD1b": FD1bCert,
    "FD2a": FD2aCert,
    "FD2b": FD2bCert,
    "FD3a": FD3aCert,
    "FD3b": FD3bCert,
    "FD4a": FD4aCert,
    "FD4b": FD4bCert,
    "FD5a": FD5aCert,
    "FD5b": FD5bCert,
}


def parse_pillar_payload(pillar: str, data: dict[str, Any]) -> FDRCertPayload:
    cls = PILLAR_CERT_CLASSES.get(pillar)
    if cls is None:
        raise IRSchemaError(f"Unknown FDRCert pillar: {pillar!r}")
    return cls.from_dict(data)


def canonical_json(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def sha256_canonical(obj: Any) -> str:
    return hashlib.sha256(canonical_json(obj).encode("utf-8")).hexdigest()

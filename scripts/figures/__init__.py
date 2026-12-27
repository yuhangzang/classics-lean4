"""Bilingual SVG figure generators for F001 (Kempe 1877)."""

from __future__ import annotations

from . import (
    hart_counterexample,
    inversion_overview,
    peaucellier_counterexample,
    trisector_counterexample,
)

FIGURES = {
    "inversion-overview": inversion_overview.render,
    "peaucellier-counterexample": peaucellier_counterexample.render,
    "hart-counterexample": hart_counterexample.render,
    "trisector-counterexample": trisector_counterexample.render,
}

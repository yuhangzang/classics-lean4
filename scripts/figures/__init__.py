"""Bilingual SVG figure generators for classics-lean4."""

from __future__ import annotations

from . import (
    bridge_overview,
    char_two_and_spurious,
    hart_counterexample,
    inversion_overview,
    peaucellier_counterexample,
    ten_solutions_lock,
    trisector_counterexample,
    universal_ring_bridge,
)

FIGURES = {
    "inversion-overview": inversion_overview.render,
    "peaucellier-counterexample": peaucellier_counterexample.render,
    "hart-counterexample": hart_counterexample.render,
    "trisector-counterexample": trisector_counterexample.render,
}

KRUPPA_DEMAZURE_FIGURES = {
    "bridge-overview": bridge_overview.render,
    "char-two-and-spurious": char_two_and_spurious.render,
    "universal-ring-bridge": universal_ring_bridge.render,
    "ten-solutions-lock": ten_solutions_lock.render,
}

SUITES = {
    "kempe": FIGURES,
    "kruppa-demazure": KRUPPA_DEMAZURE_FIGURES,
}

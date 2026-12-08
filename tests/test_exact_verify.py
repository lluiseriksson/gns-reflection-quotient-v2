"""Pytest suite for ARR-2026-2TBRDN2DE598KSXD v2 (zero-float exact verification)."""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_ast_zero_float_audit() -> None:
    assert ast_zero_float_audit.run_audit(ROOT) == []


def test_suite_1_factorization_and_partition() -> None:
    out = exact_verify.suite_1_factorization_and_partition()
    assert out["passed"] is True
    assert len(out["cases"]) == 7


def test_suite_2_three_regimes_and_witnesses() -> None:
    out = exact_verify.suite_2_three_regimes_and_witnesses()
    assert out["passed"] is True
    assert len(out["rows"]) == 9


def test_suite_3_null_basis_and_splitting() -> None:
    out = exact_verify.suite_3_null_basis_and_splitting()
    assert out["passed"] is True
    assert all(s["exact_reconstruction"] for s in out["summaries"])


def test_suite_4_shift_depth_helmert_unitary() -> None:
    out = exact_verify.suite_4_shift_depth_helmert_unitary()
    assert out["passed"] is True
    assert len(out["cases"]) == 3


def test_suite_5_perron_consistency_dichotomy() -> None:
    out = exact_verify.suite_5_perron_consistency_dichotomy()
    assert out["passed"] is True
    assert out["q2_field"]["open_defect_m3"] == 30
    assert out["q3_field"]["open_defect_m3"] == 360


def test_suite_6_axial_gauge_and_periodic_contrast() -> None:
    out = exact_verify.suite_6_axial_gauge_and_periodic_contrast()
    assert out["passed"] is True
    assert out["periodic_ring_value_on_open_null_witness"] == "16"

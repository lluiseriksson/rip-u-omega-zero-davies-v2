"""Pytest exact zero-float verification tests for ARR-2026-53WA9C4RB39JRRXF v2."""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_ast_zero_float_clean() -> None:
    res = ast_zero_float_audit.run_audit(ROOT)
    assert res["passed"] is True, f"Float violations found: {res['violations']}"
    assert res["violation_count"] == 0


def test_suite_1_delta_mono_and_refutation() -> None:
    res = exact_verify.verify_suite_1_delta_mono_and_refutation()
    assert res["degenerate_H_covariance"] is True
    assert res["noncomm_frechet_trace"] == "0"
    assert res["deltaX_exact_frobenius_loss"] == "-2/5"


def test_suite_2_fourier_envelope_and_falsifier() -> None:
    res = exact_verify.verify_suite_2_fourier_envelope_and_falsifier()
    assert res["l1_norm"] == "2/lam"
    assert res["zero_freq_saturation"] == "2*f_eps/lam"


def test_suite_3_dual_ripu_and_directionality() -> None:
    res = exact_verify.verify_suite_3_dual_ripu_and_directionality()
    assert res["qutrit_exact_ratio"] == "eta**2"
    assert res["qutrit_eta_1_32_ratio"] == "1/1024"
    assert res["qutrit_dark_subspace_loss"] == "0"
    assert res["boltzmann_prefactors"]["1/1"] == "2/1"
    assert res["boltzmann_prefactors"]["1/2"] == "25/32"


def test_suite_4_omega0_multichannel_and_sech() -> None:
    res = exact_verify.verify_suite_4_omega0_multichannel_and_sech()
    assert res["multichannel_E_exact"] == "20817/50"
    assert res["multichannel_nonzero_omega_E_exact"] == "118647/320"
    assert res["hamiltonian_skew_adjoint_re_zero"] is True
    assert res["v1_appendixA_refutation_E"] == "0"
    assert res["v1_appendixA_refutation_rhs"] == "1/4"
    assert res["paired_recovery_E"] == "1/2"
    assert res["sech_rational_table"] == {
        "1/1": "1",
        "1/2": "4/5",
        "1/3": "3/5",
        "1/4": "8/17",
        "1/5": "5/13",
    }


def test_suite_5_nonlinear_two_level_floor() -> None:
    res = exact_verify.verify_suite_5_nonlinear_two_level_floor()
    assert res["taylor_match_order_5"] is True
    assert len(res["strict_convexity_samples"]) == 4
    assert all(s["strictly_gt_1"] for s in res["strict_convexity_samples"])

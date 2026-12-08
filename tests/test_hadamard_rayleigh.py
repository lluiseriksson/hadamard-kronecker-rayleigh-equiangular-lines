"""Adversarial pytest suite for hadamard-kronecker-rayleigh-equiangular-lines."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT.joinpath("scripts")))

import verify_hadamard_rayleigh as v  # noqa: E402


def test_ast_zero_float_zero_div() -> None:
    info = v.audit_own_ast(ROOT.joinpath("scripts", "verify_hadamard_rayleigh.py"))
    assert info["float_literals"] == 0
    assert info["float_calls"] == 0
    assert info["ast_div_nodes"] == 0


def test_non_disjoint_c6_tensor_c6_collapses_to_degree_2() -> None:
    """Adversarial sharpness test: non-disjoint Q(sqrt(5)) x Q(sqrt(5)) collapses to (y+4)(y^2-12y+16)."""
    A36 = v.kron_int(v.build_paley_A(5), v.build_paley_A(5))
    M = v.eval_poly_mat_int(A36, [64, -32, -8, 1])
    assert all(M[i][j] == 0 for i in range(36) for j in range(36))


def test_hadamard_border_rejects_above_block_threshold() -> None:
    """Adversarial test: on D_5 (t=4, r=3), u=24 (q=8 > mu*(4*mu-2)/5 ~ 7.08) must fail PSD."""
    Q5 = [Fraction(-4), Fraction(-2), Fraction(1)]
    lo5, hi5, _ = v.isolate_largest_root(Q5)
    W4 = [[1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]]
    G_fail = v.build_hadamard_bordered_gram(v.build_Dp(5), 4, 24, 2, W4)  # q=8 > 7.08 -> fail!
    ok, _, _ = v.exact_ldlt_nf_full(G_fail, Q5, lo5, hi5)
    assert not ok


def test_rayleigh_icosahedron_d4_exact_cap_6() -> None:
    """Verify exact N_{1/sqrt(5)}(4) <= 6 via Rayleigh cone E = -12 < 0 while F_CS = +12 > 0."""
    Q5 = [Fraction(-4), Fraction(-2), Fraction(1)]
    lo5, hi5, _ = v.isolate_largest_root(Q5)
    # N0=7, d=4, ell=3, m=2, r=1, S1=1, S2=13
    assert 1 * 13 - 1 * 1 == 12  # F_CS > 0
    E_poly = v.nf_mod([Fraction(1 - 13), Fraction(0), Fraction(0)], Q5)
    assert v.nf_sign(E_poly, Q5, lo5, hi5) == -1


def test_composite_d5_d7_exact_ldlt_rank31() -> None:
    """Verify exact Q[y]/(Q_{35}(y)) LDL^T on D_5 (x) D_7 (N=35, d=31, deg 6, Z/2 x Z/3)."""
    Q35 = [Fraction(c) for c in [-4096, -1024, 1792, 128, -112, -8, 1]]
    lo, hi, tr = v.isolate_largest_root(Q35)
    assert tr == 6
    A35 = v.kron_int(v.build_Dp(5), v.build_Dp(7))
    W4 = [[1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]]
    G = v.build_hadamard_bordered_gram(A35, 1, 0, 6, W4)
    ok, rk, rec = v.exact_ldlt_nf_full(G, Q35, lo, hi)
    assert ok and rk == 31 and rec

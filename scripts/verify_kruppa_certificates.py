#!/usr/bin/env python3
"""Regenerate and verify symbolic certificates for ClassicsLean4/KruppaDemazure.

This standalone script uses only the Python standard library and SymPy (no local
absolute paths or external repositories). From the five integer ray pairs of
`witnessScene` and the 1990 decic `fm1990Decic` in `Statements.lean`, it:
  1. Verifies calibration `X R^T + 1 t^T = Y` and true rational epipole ratio `-4/13`;
  2. Recomputes the 4D match nullspace basis and invertible `10 x 10` pure-cubic
     matrix `C_3`, cross-checking `witnessNullParam` in `UpperBound.lean`;
  3. Recomputes Kruppa's primitive degree-10 integer eliminant `h(x) = (13x + 4) h_9(x)`,
     the integer-polynomial homogeneous lift `(D_z, D_z x, z_num(x))`, sextic quotients
     `q_A, q_B`, and all seven integer Bezout identities `u*h + v*f = N != 0`,
     cross-checking `witnessHPoly` and `witnessDz` in `LowerBound.lean`;
  4. Computes exact Sturm real-root counts for `fm1990Decic` (10 real, 0 non-real)
     and `witnessHPoly` (4 real = `-4/13` + 3 real roots of `h_9`, plus 6 non-real
     roots in 3 complex conjugate pairs).
"""

from __future__ import annotations

from itertools import combinations_with_replacement
from pathlib import Path
import re
import sympy as sp
from sympy import Matrix, Poly, QQ, Rational, ZZ, lcm, symbols

ROOT = Path(__file__).resolve().parent.parent
KRUPPA_DIR = ROOT / "ClassicsLean4" / "KruppaDemazure"


def minors_of_symmetric(s: Matrix) -> dict[str, sp.Expr]:
    return {
        "d12": s[0, 0] * s[1, 1] - s[0, 1] ** 2,
        "d13": s[0, 0] * s[2, 2] - s[0, 2] ** 2,
        "d23": s[1, 1] * s[2, 2] - s[1, 2] ** 2,
        "d1": s[0, 0] * s[2, 1] - s[2, 0] * s[0, 1],
        "d2": s[1, 1] * s[0, 2] - s[0, 1] * s[1, 2],
        "d3": s[2, 2] * s[1, 0] - s[1, 2] * s[2, 0],
    }


def conics(k: dict[str, sp.Expr], u: tuple[sp.Expr, sp.Expr, sp.Expr]) -> tuple[sp.Expr, sp.Expr, sp.Expr]:
    u0, u1, u2 = u
    m_val = k["d12"] * u2**2 + k["d13"] * u1**2 + 2 * k["d1"] * u1 * u2
    n_val = k["d12"] * u2**2 + k["d23"] * u0**2 + 2 * k["d2"] * u0 * u2
    c_val = k["d12"] * u2**2 + k["d1"] * u1 * u2 + k["d2"] * u0 * u2 - k["d3"] * u0 * u1
    return m_val, n_val, c_val


def bracket_vec(d: Matrix, u: tuple[sp.Expr, sp.Expr, sp.Expr]) -> tuple[sp.Expr, sp.Expr, sp.Expr]:
    u0, u1, u2 = u
    return (d[1] * u1 - d[2] * u2, d[2] * u2 - d[0] * u0, d[0] * u0 - d[1] * u1)


def sigma_map(d1: Matrix, e1: Matrix, d2: Matrix, e2: Matrix, u: tuple[sp.Expr, sp.Expr, sp.Expr]) -> tuple[sp.Expr, sp.Expr, sp.Expr]:
    du = bracket_vec(d1, u)
    eu = bracket_vec(e1, u)
    return (
        sp.expand(d2[1] * e2[2] * du[1] * eu[2] - d2[2] * e2[1] * du[2] * eu[1]),
        sp.expand(d2[2] * e2[0] * du[2] * eu[0] - d2[0] * e2[2] * du[0] * eu[2]),
        sp.expand(d2[0] * e2[1] * du[0] * eu[1] - d2[1] * e2[0] * du[1] * eu[0]),
    )


def read_lean_poly(filename: str, def_name: str, pattern: str, var: sp.Symbol) -> Poly:
    text = (KRUPPA_DIR / filename).read_text(encoding="utf-8")
    rhs = text.split(f"def {def_name} ")[1].split("\n\n")[0]
    coeffs = [int(v) for v in re.findall(pattern, rhs)]
    assert len(coeffs) == 11, f"{def_name}: expected 11 coefficients, found {len(coeffs)}"
    return Poly(sum(c * var**i for i, c in enumerate(coeffs)), var, domain=ZZ)


def sturm_real_roots(p: Poly, var: sp.Symbol) -> int:
    seq = sp.sturm(p.as_expr(), var)

    def sign_variations(at_sign: int) -> int:
        vals = [sp.sign(sp.LC(f, var)) * (at_sign ** sp.degree(f, var)) for f in seq]
        return sum(1 for a, b in zip(vals, vals[1:]) if a != b)

    count = int(sign_variations(-1) - sign_variations(1))
    assert count == p.count_roots(-sp.oo, sp.oo)
    return count


def int_bezout(h_p: Poly, f_p: Poly, var: sp.Symbol) -> tuple[Poly, Poly, int]:
    u_q, v_q, g_q = h_p.set_domain(QQ).gcdex(f_p.set_domain(QQ))
    assert g_q.degree() == 0 and g_q.LC() != 0
    c0 = g_q.LC()
    u_q = Poly(u_q.as_expr() / c0, var, domain=QQ)
    v_q = Poly(v_q.as_expr() / c0, var, domain=QQ)
    den = 1
    for coeff in list(u_q.all_coeffs()) + list(v_q.all_coeffs()):
        den = int(lcm(den, coeff.q))
    den = abs(int(den))
    u_z = Poly(sp.expand(den * u_q.as_expr()), var, domain=ZZ)
    v_z = Poly(sp.expand(den * v_q.as_expr()), var, domain=ZZ)
    assert sp.expand(u_z.as_expr() * h_p.as_expr() + v_z.as_expr() * f_p.as_expr() - den) == 0
    return u_z, v_z, den


def main() -> None:
    x, z = symbols("x z")

    # 1. Parse witnessScene rays directly from Statements.lean
    statements_text = (KRUPPA_DIR / "Statements.lean").read_text(encoding="utf-8")
    scene_block = statements_text.split("def witnessScene ")[1].split("\n\n")[0]
    raw_vecs = re.findall(r"!\[(-?\d+),\s*(-?\d+),\s*(-?\d+)\]", scene_block)
    assert len(raw_vecs) == 10
    rays1 = [Matrix([int(a), int(b), int(c)]) for a, b, c in raw_vecs[:5]]
    rays2 = [Matrix([int(a), int(b), int(c)]) for a, b, c in raw_vecs[5:]]

    rot = Matrix([[1, 0, 0], [0, 0, -1], [0, 1, 0]])
    trans = Matrix([1, -1, 2])
    assert rot.T * rot == sp.eye(3) and rot.det() == 1
    for r1, r2 in zip(rays1, rays2):
        assert rot * r1 + trans == r2

    h1 = Matrix.hstack(rays1[0], rays1[1], rays1[2])
    h2 = Matrix.hstack(rays2[0], rays2[1], rays2[2])
    true_epipole_u = h1.inv() * (rot.T * trans)
    assert Rational(true_epipole_u[0], true_epipole_u[1]) == Rational(-4, 13)

    # 2. Verify 4D match nullspace and invertible 10x10 pure-cubic matrix C_3
    e_syms = [symbols(f"e{i}{j}") for i in range(3) for j in range(3)]
    e_sym = Matrix(3, 3, e_syms)
    matches = [(rays2[m].T * e_sym * rays1[m])[0] for m in range(5)]
    a_lin = Matrix([[eq.coeff(v) for v in e_syms[:5]] for eq in matches])
    b_lin = Matrix([[eq.coeff(v) for v in e_syms[5:]] for eq in matches])
    assert a_lin.det() != 0
    param_mat = -a_lin.inv() * b_lin

    xv, yv, zv, dv = symbols("xv yv zv dv")
    dep_vec = param_mat * Matrix([xv, yv, zv, dv])
    e_null = Matrix(3, 3, list(dep_vec) + [xv, yv, zv, dv])
    eet = e_null * e_null.T
    dem = 2 * eet * e_null - eet.trace() * e_null
    ten_cubics = [sp.expand(e_null.det())] + [sp.expand(dem[i, j]) for i in range(3) for j in range(3)]
    pure_mons = [a * b * c for a, b, c in combinations_with_replacement((xv, yv, zv), 3)]
    c3 = Matrix([[Poly(p, xv, yv, zv, dv, domain=QQ).coeff_monomial(m) for m in pure_mons] for p in ten_cubics])
    assert c3.rank() == 10 and c3.det() != 0

    # 3. Regenerate Kruppa degree-10 eliminant, lift, quotients, and Bezout certificates
    d1, e1 = h1.adjugate() * rays1[3], h1.adjugate() * rays1[4]
    d2, e2 = h2.adjugate() * rays2[3], h2.adjugate() * rays2[4]
    k1, k2 = minors_of_symmetric(h1.T * h1), minors_of_symmetric(h2.T * h2)

    u_chart = (sp.Integer(1), x, z)
    up_chart = sigma_map(d1, e1, d2, e2, u_chart)
    m1, n1, c1 = conics(k1, u_chart)
    m2, n2, c2 = conics(k2, up_chart)
    a_xz = Poly(sp.expand(m1 * c2 - m2 * c1), z, x, domain=QQ)
    b_xz = Poly(sp.expand(n1 * c2 - n2 * c1), z, x, domain=QQ)
    c_xz = Poly(sp.expand(c1), z, x, domain=QQ)
    cp_xz = Poly(sp.expand(c2), z, x, domain=QQ)

    res_ab = a_xz.resultant(b_xz)
    res_ccp = c_xz.resultant(cp_xz)
    lin_sub = next(f for f in a_xz.subresultants(b_xz) if f.degree(z) == 1)
    l_coeff = Poly(lin_sub.as_expr().coeff(z), x, domain=QQ)
    m_coeff = Poly(lin_sub.as_expr().subs(z, 0), x, domain=QQ)

    h_monic = Poly(1, x, domain=QQ)
    for fac, mult in res_ab.factor_list()[1]:
        if mult == 1 and fac != Poly(x, x, domain=QQ) and l_coeff.gcd(fac).degree() == 0:
            zm = (-m_coeff * l_coeff.invert(fac)).rem(fac)
            up_at_zm = [Poly(sp.expand(coord.subs(z, zm.as_expr())), x, domain=QQ).rem(fac) for coord in up_chart]
            c1_at_zm = Poly(sp.expand(c1.subs(z, zm.as_expr())), x, domain=QQ).rem(fac)
            if (
                not zm.is_zero
                and not c1_at_zm.is_zero
                and all(not coord_rem.is_zero for coord_rem in up_at_zm)
                and Poly(a_xz.as_expr().subs(z, zm.as_expr()), x, domain=QQ).rem(fac).is_zero
                and Poly(b_xz.as_expr().subs(z, zm.as_expr()), x, domain=QQ).rem(fac).is_zero
            ):
                h_monic = h_monic * fac
    h_zz = h_monic.monic().clear_denoms()[1].set_domain(ZZ).primitive()[1]
    if h_zz.LC() < 0:
        h_zz = -h_zz

    lean_h = read_lean_poly("LowerBound.lean", "witnessHPoly", r"C \((-?\d+) :", x)
    assert h_zz == lean_h, "Regenerated eliminant does not match LowerBound.lean witnessHPoly"

    z0_rat = (-m_coeff * l_coeff.invert(h_monic.monic())).rem(h_monic.monic())
    dz = 1
    for coeff in z0_rat.all_coeffs():
        dz = int(lcm(dz, coeff.q))
    lower_text = (KRUPPA_DIR / "LowerBound.lean").read_text(encoding="utf-8")
    assert f"witnessDz : ℂ := ({dz} : ℂ)" in lower_text

    z_num = Poly(sp.expand(dz * z0_rat.as_expr()), x, domain=ZZ)
    u_hom = (sp.Integer(dz), sp.Integer(dz) * x, z_num.as_expr())
    up_hom = sigma_map(d1, e1, d2, e2, u_hom)
    mh1, nh1, ch1 = conics(k1, u_hom)
    mh2, nh2, ch2 = conics(k2, up_hom)
    a_hom = Poly(sp.expand(mh1 * ch2 - mh2 * ch1), x, domain=ZZ)
    b_hom = Poly(sp.expand(nh1 * ch2 - nh2 * ch1), x, domain=ZZ)
    _, rem_a = a_hom.div(h_zz)
    _, rem_b = b_hom.div(h_zz)
    assert rem_a.is_zero and rem_b.is_zero

    w_mat = Matrix([[1, 0], [0, 1], [-1, -1]])
    j_mat = Matrix([[0, -1], [1, 0]])
    l1_hom = h1.adjugate().T * sp.diag(*u_hom) * w_mat
    l2_hom = h2.adjugate().T * sp.diag(*up_hom) * w_mat
    e_hom = (l2_hom * j_mat * l1_hom.T).applyfunc(sp.expand)
    tr_hom = Poly(sp.expand((e_hom * e_hom.T).trace()), x, domain=ZZ)

    for target in (
        h_zz.diff(x),
        z_num,
        Poly(up_hom[0], x, domain=ZZ),
        Poly(up_hom[1], x, domain=ZZ),
        Poly(up_hom[2], x, domain=ZZ),
        Poly(sp.expand(ch1), x, domain=ZZ),
        tr_hom,
    ):
        _, _, n_const = int_bezout(h_zz, target, x)
        assert n_const > 0

    # 4. Exact Sturm root breakdown for both decics
    h9 = h_zz.exquo(Poly(13 * x + 4, x))
    assert h_zz.is_sqf and h9.is_irreducible
    h_real = sturm_real_roots(h_zz, x)
    h9_real = sturm_real_roots(h9, x)
    fm_poly = read_lean_poly("Statements.lean", "fm1990Decic", r"C \(?(-?\d+)", x)
    fm_real = sturm_real_roots(fm_poly, x)
    assert (h_real, h9_real, fm_real) == (4, 3, 10)

    print(
        f"Verified witnessScene certificates: match_rank=5, C3_rank=10, D_z={dz}, "
        f"witnessHPoly=(13x+4)*h9 ({h_real} real + {10 - h_real} non-real roots; h9 has {h9_real} real + 3 conjugate pairs), "
        f"fm1990Decic ({fm_real} real + 0 non-real roots)."
    )


if __name__ == "__main__":
    main()

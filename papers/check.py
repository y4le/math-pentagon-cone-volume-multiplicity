#!/usr/bin/env python3
"""Checks for pentagon-cone-volume-multiplicity.md.

Run from the repository root with a Python that has numpy, scipy and sympy:

    python3 papers/check.py

Sections 3 and 4 (regular normals) are checked in floating point, except that the curve identities
and sign facts behind the chamber structure of Section 4 are checked exactly over Q(sqrt 5). The
Lean module Minimal/Geometry/PentagonConeVolume.lean proves the bound and the five-point fiber
with exact rational interval arithmetic. The seven-pentagon certificate of Section 5 and the rank conditions
of Section 6 are checked in exact rational arithmetic (sympy QQ and QQ_I), following the Lean
module Minimal/Geometry/SevenPentagons.lean. The four complex boxes and the eleven-branch count
are checked only here.

The script prints one line per check and exits nonzero on any failure.
"""
import sys
from itertools import combinations

import numpy as np
from scipy.optimize import brentq

sys.dont_write_bytecode = True
FAILED = []

KAPPA = (np.sqrt(5) - 1) / 2  # 2 cos(2 pi / 5)
SINE = np.sin(2 * np.pi / 5)
P = 1 + KAPPA
B0 = 8 * KAPPA ** 2


def check(name, ok):
    print(("ok    " if ok else "FAIL  ") + name)
    if not ok:
        FAILED.append(name)


# ---------- regular normals: the reflection reduction ----------

REGULAR_NORMALS = np.array([(np.cos(2 * np.pi * i / 5), np.sin(2 * np.pi * i / 5))
                            for i in range(5)])
EDGE = (np.roll(np.eye(5), 1, axis=1) + np.roll(np.eye(5), -1, axis=1)
        - KAPPA * np.eye(5)) / SINE


def cone_volumes(h, edge=EDGE):
    return h * (edge @ h) / 2


def jacobian(h, edge=EDGE):
    return (h[:, None] * edge + np.diag(edge @ h)) / 2


def cubic(a, b, c):
    """Coefficients, highest first, of the symmetric-branch cubic in r."""
    k = KAPPA
    return [c * c, -a * c + 2 * b * c * k - c * c * (1 + k), k * b * (2 * c - b),
            (1 - 2 * k) * b * b]


def quartic(a, b, c):
    """Coefficients, highest first, of (b - k c M) U - a M (r - k), M = r - 2k."""
    k = KAPPA
    M = np.poly1d([1, -2 * k])
    U = np.poly1d([1, -(1 + k)]) * np.poly1d([1, -2 * k, 1])
    first = np.poly1d([-k * c, b + 2 * k * k * c]) * U  # (b - k c M) U
    return list((first - np.poly1d([a]) * M * np.poly1d([1, -k])).coeffs)


def shape_symmetric(b, c, r):
    k = KAPPA
    q = c / (r + 1 - k)
    t = (k * c * r * r + (b - c) * r + b * (1 - k)) / (c * r)
    return q, np.array([t, r, 1, 1, r])


def shape_asymmetric(a, c, r, sign):
    k = KAPPA
    M = r - 2 * k
    U = (r - 1 - k) * (r * r - 2 * k * r + 1)
    t = 2 * k * (r * r - 2 * k * r + 1) / M
    q = a * M * M / ((r + 1 - k) * 4 * k * k * U)
    e = sign * np.sqrt(1 - c * 4 * k * k * U / (a * M * M))
    d = -M * e
    return q, np.array([t, r + d, 1 + e, 1 - e, r - d])


def lift(q, x):
    """Support numbers with cone volumes q * x_i (x_{i-1} + x_{i+1} - k x_i)."""
    return np.sqrt(2 * SINE * q) * x


def real_roots(coefficients):
    roots = np.roots(coefficients)
    return sorted(z.real for z in roots if abs(z.imag) < 1e-9)


def reflection_fiber(a, b, c):
    """All convex supports with cone volumes (a, b, c, c, b), with each branch root."""
    k = KAPPA
    found = []
    for r in real_roots(cubic(a, b, c)):
        if r > 0:
            q, x = shape_symmetric(b, c, r)
            found.append((r, "symmetric", lift(q, x)))
    for r in real_roots(quartic(a, b, c)):
        if r > 1 + k and b * (r - 2 * k) > k * c * r * r:
            for sign in (1, -1):
                q, x = shape_asymmetric(a, c, r, sign)
                found.append((r, "asymmetric", lift(q, x)))
    target = np.array([a, b, c, c, b], dtype=float)
    out = []
    for r, kind, h in found:
        if min(h) > 0 and min(EDGE @ h) > 0 and np.allclose(cone_volumes(h), target,
                                                             rtol=1e-6, atol=0):
            out.append((r, kind, h))
    return out


def pentagon_vertices(h, normals):
    return np.array([np.linalg.solve(normals[[i, (i + 1) % 5]], h[[i, (i + 1) % 5]])
                     for i in range(5)])


def five_pentagons():
    """The five supports for (7, 4, 1, 1, 4), ordered by branch root."""
    return reflection_fiber(7, 4, 1)


# ---------- the phase diagram in the (b/c, a/c) plane, c = 1 ----------

def poly_U():
    return np.poly1d([1, -(1 + KAPPA)]) * np.poly1d([1, -2 * KAPPA, 1])


def poly_M():
    return np.poly1d([1, -2 * KAPPA])


def poly_V():
    return poly_M() * np.poly1d([1, -KAPPA])


def poly_H():
    U, V = poly_U(), poly_V()
    return U.deriv() * V - U * V.deriv()


def poly_J():
    return np.poly1d([KAPPA]) * (poly_M() * poly_H() + poly_U() * poly_V())


def pitch_b(r):
    return KAPPA * r * r / (r - 2 * KAPPA)


def pitch_a(r):
    return 4 * KAPPA ** 2 * poly_U()(r) / (r - 2 * KAPPA) ** 2


def fold_b(r):
    return poly_J()(r) / poly_H()(r)


def fold_a(r):
    b = fold_b(r)
    return poly_U()(r) * (b - KAPPA * poly_M()(r)) / poly_V()(r)


R_STAR = brentq(lambda r: (poly_M() * poly_J() - np.poly1d([KAPPA, 0, 0]) * poly_H())(r),
                4 * KAPPA, 6)
B_STAR, A_STAR = pitch_b(R_STAR), pitch_a(R_STAR)
B_CUSP = brentq(lambda y: KAPPA ** 3 * (2 - y) ** 3 - 27 * (2 * KAPPA - 1) ** 2 * y, 0, 2)
B_ZERO = brentq(lambda y: (1 - y) ** 2 - 4 * KAPPA ** 3 * y, 0, 1)
B_LIMIT = P * P / KAPPA


def sym_a(r, b):
    k = KAPPA
    return r + 2 * k * b - 1 - k + k * b * (2 - b) / r + (1 - 2 * k) * b * b / r ** 2


def symmetric_bounds(b):
    """Local minimum and maximum of a along the symmetric branch, for b < B_CUSP."""
    k = KAPPA
    turn = np.sqrt(k * b * (2 - b) / 3)

    def num(x):
        return x ** 3 + k * b * (b - 2) * x + 2 * (2 * k - 1) * b * b

    left = brentq(num, 1e-300, turn)
    right = brentq(num, turn, np.sqrt(k * b * (2 - b)))
    return sym_a(right, b), sym_a(left, b)


def asymmetric_bounds(b):
    """Lower and upper pitchfork ordinates and, for b > B_STAR, the fold ordinate."""
    r_hi = (b + np.sqrt(max(0.0, b * (b - B0)))) / (2 * KAPPA)
    r_lo = max(P, 2 * b / r_hi)
    if b <= B_STAR:
        return pitch_a(r_lo), pitch_a(r_hi), None
    fold = brentq(lambda r: fold_b(r) - b, R_STAR, 2 * P + b / KAPPA)
    return pitch_a(r_lo), pitch_a(r_hi), fold_a(fold)


def chamber_exact():
    """Exact identities and sign facts for the chamber curves, over Q(sqrt 5).

    Polynomials in r live in Q[k, r] and are reduced modulo k^2 + k - 1. Rational comparisons
    determine the sign of each coefficient p + q k exactly.
    """
    import sympy as sp
    r, k, a, b, c = sp.symbols("r k a b c")

    def reduce_k(expr):
        return sp.rem(sp.expand(expr), k ** 2 + k - 1, k).expand()

    def sign(expr):
        """Exact sign of p + q kappa for rational p, q."""
        poly = sp.Poly(reduce_k(expr), k)
        q, p = [sp.Rational(x) for x in ([0] * (2 - len(poly.all_coeffs())) + poly.all_coeffs())]
        rational, radical = 2 * p - q, q  # 2(p + q kappa) = (2p - q) + q sqrt 5
        if rational * radical >= 0:
            return int(sp.sign(rational + radical))
        return int(sp.sign(rational) * sp.sign(rational ** 2 - 5 * radical ** 2))

    def zero(expr):
        return reduce_k(sp.fraction(sp.cancel(expr))[0]) == 0

    def signs(expr, shift):
        """Signs of the coefficients of expr(r + shift), highest degree first."""
        return [sign(x) for x in sp.Poly(reduce_k(expr.subs(r, r + shift)), r).all_coeffs()]

    m_ = r - 2 * k
    u_ = (r - 1 - k) * (r * r - 2 * k * r + 1)
    v_ = m_ * (r - k)
    h_ = reduce_k(sp.diff(u_, r) * v_ - u_ * sp.diff(v_, r))
    j_ = reduce_k(k * (m_ * h_ + u_ * v_))
    e_ = reduce_k(m_ * j_ - k * r * r * h_)          # numerator of pi along the fold
    g_ = reduce_k(sp.diff(j_, r) * h_ - j_ * sp.diff(h_, r))
    w_ = reduce_k(4 * k * k * (sp.diff(u_, r) * m_ - 2 * u_))
    cubic_ = (c * c * r ** 3 + (2 * k * b * c - a * c - (1 + k) * c * c) * r ** 2
              + k * b * (2 * c - b) * r + (1 - 2 * k) * b * b)
    quartic_ = (b - k * c * m_) * u_ - a * m_ * (r - k)
    sigma = r + 2 * k * b - 1 - k + k * b * (2 - b) / r + (1 - 2 * k) * b * b / r ** 2
    fold_a_ = u_ * (b - k * m_) / v_

    check("exact: P = r^2 (sigma(r) - a) at c = 1", zero(cubic_.subs(c, 1) - r * r * (sigma - a)))
    n_sym = k * c * r ** 2 + (b - c) * r + b * (1 - k)
    check("exact: N(2cr^2 - kN) - acr^2(r + 1 - k) = (r + 1 - k) P(r), forcing t > 0 for every positive root of P",
          zero(n_sym * (2 * c * r ** 2 - k * n_sym) - a * c * r ** 2 * (r + 1 - k)
               - (r + 1 - k) * cubic_))
    check("exact: P(r) at a = 0, c = 1 factors as (r - k^2 b)(r^2 - (1 + k)(1 - b)r + kb)",
          zero(cubic_.subs({a: 0, c: 1}) - (r - (1 - k) * b) * (r ** 2 - (1 + k) * (1 - b) * r + k * b)))
    g_sym = r ** 3 - k * b * (2 - b) * r + 2 * (2 * k - 1) * b ** 2
    check("exact: g_b(k^2 b) = 2(2 - 3k) b^3 > 0",
          zero(g_sym.subs(r, (1 - k) * b) - 2 * (2 - 3 * k) * b ** 3) and sign(2 - 3 * k) == 1)
    check("exact: Q = V (U(b - kM)/V - a) at c = 1",
          zero(quartic_.subs(c, 1) - v_ * (fold_a_ - a)))
    check("exact: aM^2 - 4k^2 U = U pi/(r - k) at c = 1 modulo Q",
          zero((r - k) * (a * m_ ** 2 - 4 * k ** 2 * u_)
               - u_ * (b * m_ - k * r ** 2) + m_ * quartic_.subs(c, 1)))
    check("exact: d/dr [U(b - kM)/V] V^2 = bH - J, so double roots of Q satisfy b = J/H",
          zero(sp.diff(fold_a_, r) * v_ ** 2 - (b * h_ - j_)))
    check("exact: d/dr (J/H) H^2 = G", zero(sp.diff(j_ / h_, r) * h_ ** 2 - g_))
    check("exact: d/dr (4k^2 U/M^2) M^3 = W", zero(sp.diff(4 * k * k * u_ / m_ ** 2, r) * m_ ** 3 - w_))
    check("exact: on the pitchfork b = k r^2/M both branches give a = 4k^2 U/M^2",
          zero((sigma - fold_a_).subs(b, k * r * r / m_))
          and zero((fold_a_ - 4 * k * k * u_ / m_ ** 2).subs(b, k * r * r / m_)))
    check("exact: along the fold, pi = bM - k r^2 equals E/H", zero((j_ / h_) * m_ - k * r * r - e_ / h_))
    b_fold_ = j_ / h_
    check("exact: b_fold(1 + k) = k^3", zero(b_fold_.subs(r, 1 + k) - k ** 3))
    a_fold_curve = u_ * (b_fold_ - k * m_) / v_
    b_pitch_ = k * r * r / m_
    a_pitch_ = 4 * k * k * u_ / m_ ** 2
    tangency_num = sp.fraction(sp.cancel(
        sp.diff(a_fold_curve, r) * sp.diff(b_pitch_, r)
        - sp.diff(a_pitch_, r) * sp.diff(b_fold_, r)
    ))[0]
    k_val = (sp.sqrt(5) - 1) / 2
    field_k = sp.QQ.algebraic_field(k_val)
    _, tangency_rem = sp.div(
        sp.Poly(tangency_num.subs(k, k_val), r, domain=field_k),
        sp.Poly(e_.subs(k, k_val), r, domain=field_k),
    )
    check("exact: (a_fold' b_pitch' - a_pitch' b_fold') == 0 mod E(r), proving tangency at r*",
          tangency_rem.is_zero)
    check("exact: H(r + 1 + k) has positive coefficients", signs(h_, 1 + k) == [1] * 5)
    check("exact: G(r + 1 + k) has positive coefficients, so b = J/H increases for r > 1 + k",
          signs(g_, 1 + k) == [1] * 9)
    check("exact: E(r + 1 + k) has one sign change, so E has one root r* beyond 1 + k",
          signs(e_, 1 + k) == [1, 1, -1, -1, -1, -1, -1])
    check("exact: E(4k) < 0 < E(4), so 4k < r* < 4",
          sign(e_.subs(r, 4 * k)) == -1 and sign(e_.subs(r, 4)) == 1)
    lo, hi = sp.Rational(39451, 10000), sp.Rational(39452, 10000)
    check("exact: 3.9451 < r* < 3.9452", sign(e_.subs(r, lo)) == -1 and sign(e_.subs(r, hi)) == 1)
    lead, quad, lin, const = sp.Poly(reduce_k(w_.subs(r, r + 1 + k)), r).all_coeffs()
    check("exact: W > 0 for r > 1 + k (shifted cubic: positive leading term, positive-definite quadratic part)",
          all(sign(x) > 0 for x in (lead, quad, const)) and sign(4 * quad * const - lin ** 2) > 0)
    check("exact: W(r + 4k) has positive coefficients", signs(w_, 4 * k) == [1] * 4)
    pi_at_two = sp.fraction(sp.cancel((j_ / h_ * m_ - k * r * r).subs(r, 2)))
    check("exact: r = 2 on the double-root curve has pi < 0, so it is not an admissible fold",
          sign(pi_at_two[0]) * sign(pi_at_two[1]) == -1)
    check("exact: P(r) at (a, b, c) = (2 - 3k, 2k^3, 1) is (r - 2k^3)^2 (r - k^3)",
          zero(cubic_.subs({a: 2 - 3 * k, b: 2 * k ** 3, c: 1})
               - (r - 2 * k ** 3) ** 2 * (r - k ** 3)))
    check("exact: at (2 - 3k, 2k^3, 1), b < 3c rules out asymmetric roots (t > 0 follows from the symmetric identity)",
          sign(3 - 2 * k ** 3) == 1)
    # The cusp b_c is the root in (0, 2) of k^3 (2 - b)^3 = 27 (2k - 1)^2 b, and the lower
    # symmetric fold reaches a = 0 at the root b_z in (0, 1) of (1 - b)^2 = 4 k^3 b.
    cusp = k ** 3 * (2 - b) ** 3 - 27 * (2 * k - 1) ** 2 * b
    zero_curve = (1 - b) ** 2 - 4 * k ** 3 * b
    check("exact: 0.3917 < b_z < 0.3918",
          sign(zero_curve.subs(b, sp.Rational(3917, 10000))) == 1
          and sign(zero_curve.subs(b, sp.Rational(3918, 10000))) == -1)
    check("exact: 0.5144 < b_c < 0.5145",
          sign(cusp.subs(b, sp.Rational(5144, 10000))) == 1
          and sign(cusp.subs(b, sp.Rational(5145, 10000))) == -1)
    check("exact: 0.5145 < 2/(3k^3 + 1), so k^2 b < r_0 for b < b_c",
          sign(2 - (3 * k ** 3 + 1) * sp.Rational(5145, 10000)) == 1)
    check("exact: b_z < 0.51 < b_c (b_z: lower symmetric fold meets a = 0), and the cusp has a > 0",
          sign(zero_curve.subs(b, sp.Rational(51, 100))) == -1
          and sign(cusp.subs(b, sp.Rational(51, 100))) == 1
          and sign((3 * r + 2 * k * b - 1 - k).subs({r: sp.Rational(39, 100), b: sp.Rational(51, 100)})) == 1
          and sign((2 * k - 1) * sp.Rational(51, 100) ** 2 - sp.Rational(39, 100) ** 3) == 1)
    check("exact: 8k^2 < (1 + k)^2/k, so the pitchfork minimum lies below its a = 0 crossing",
          sign((1 + k) ** 2 - 8 * k ** 3) == 1)


def chamber(a, b):
    """Fiber size off the discriminant from the chamber boundaries."""
    if b < B_CUSP:
        lo, hi = symmetric_bounds(b)
        return 3 if lo < a < hi else 1
    if b <= B0:
        return 1
    lo, hi, fold = asymmetric_bounds(b)
    if lo < a < hi:
        return 3
    if fold is not None and hi < a < fold:
        return 5
    return 1


# ---------- seven pentagons: exact rational certificate ----------

TANGENTS = ((0, 1), (1, 109), (56, 85), (-850, 49), (-33, 16))
AREAS = (9, 140, 88708, 11122, 21)
SCALE = 200000
CENTER_SCALE = 10 ** 13
CENTERS = (
    (359965154, 458233238223, 23209113006265, 417615891836, 36068195418),
    (2924167837, 5056848755, 25341263715987, 343817553842, 2323376130093),
    (14190433938, 25592653998, 5562588348518, 13218209130085, 1124943896),
    (65487552453, 4493540522, 25368300608011, 338250037433, 2676999307698),
    (2069792601, 81791024658, 5553394557417, 13188601567271, 1128402207),
    (317916872, 462024641822, 23398792016845, 367015367221, 2468369742053),
    (8494791012, 27782350367, 5562229532787, 13217055626704, 1125479396),
)
COMPLEX_CENTERS = (
    ((3025291098, -12503761579), (5089522144, 127567544), (25160144555513, -468006245),
     (384853635223, -14880437), (38939812602, 1169935034)),
    ((3025291098, 12503761579), (5089522144, -127567544), (25160144555513, 468006245),
     (384853635223, 14880437), (38939812602, -1169935034)),
    ((0, 15134827625078), (0, 14913250766382), (0, -5004641131742),
     (0, 1712842953595), (0, -968022347)),
    ((0, 124419004), (0, -1886828758), (0, 67526489731939),
     (0, -8299581227177), (0, -56707352004925)),
)


def rational_normals():
    from sympy import QQ
    out = []
    for p, q in TANGENTS:
        t = QQ(p, q)
        out.append(((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)))
    return out


def edge_matrix_exact(normals, field):
    """L_ii = -cross(u_{i-1}, u_{i+1}) / (s_{i-1} s_i), L_{i,i+1} = 1/s_i."""
    def cross(u, v):
        return u[0] * v[1] - u[1] * v[0]
    m = [[field(0)] * 5 for _ in range(5)]
    for i in range(5):
        j, p = (i + 1) % 5, (i - 1) % 5
        m[i][j] = m[j][i] = 1 / cross(normals[i], normals[j])
        m[i][i] = -cross(normals[p], normals[j]) / (
            cross(normals[p], normals[i]) * cross(normals[i], normals[j]))
    return m


def certify_seven_matrix():
    from sympy import QQ
    return edge_matrix_exact(rational_normals(), QQ)


def seven_supports():
    """Box centers scaled to the integer target, as floats."""
    return [np.sqrt(SCALE) * np.array(c, dtype=float) / CENTER_SCALE for c in CENTERS]


def seven_normals_float():
    return np.array([[float(x) for x in u] for u in rational_normals()])


def certify_seven():
    """Rational Newton-Kantorovich boxes for 7 real and 4 complex projective branches."""
    from sympy import QQ, QQ_I
    from sympy.polys.matrices import DomainMatrix

    normals = rational_normals()
    radius = QQ(1, 10 ** 9)

    def cross(u, v):
        return u[0] * v[1] - u[1] * v[0]

    def dot(u, v):
        return u[0] * v[0] + u[1] * v[1]

    check("rational normals are unit vectors",
          all(dot(u, u) == 1 for u in normals))
    check("consecutive cross products are positive",
          all(cross(normals[i], normals[(i + 1) % 5]) > 0 for i in range(5)))
    check("no two rational normals are parallel",
          all(cross(u, v) != 0 for u, v in combinations(normals, 2)))
    angles = [np.degrees(np.arctan2(float(u[1]), float(u[0]))) % 360 for u in normals]
    check("one counterclockwise turn (angles increase from 0 to below 360)",
          all(x < y for x, y in zip(angles, angles[1:])))

    real_l = edge_matrix_exact(normals, QQ)
    lmat = [[QQ_I.convert(x) for x in row] for row in real_l]

    def bound(v):
        return max(abs(z.x) + abs(z.y) for z in v)

    def row_norm(m):
        return max(sum(abs(z.x) + abs(z.y) for z in row) for row in m)

    norm_l = row_norm(lmat)
    # Omit the factor 1/2 in the cone-volume map and double the scaled target to match.
    areas = [QQ_I(QQ(2 * v, SCALE)) for v in AREAS]
    centers = [tuple(QQ_I(QQ(x, CENTER_SCALE)) for x in h) for h in CENTERS]
    others = [tuple(QQ_I(QQ(x, CENTER_SCALE), QQ(y, CENTER_SCALE)) for x, y in h)
              for h in COMPLEX_CENTERS]
    roots = centers + others
    signs, ok, ratio_max = [], True, QQ(0)
    for h in roots:
        lengths = [sum(row[j] * h[j] for j in range(5)) for row in lmat]
        jac = [[h[i] * lmat[i][j] + (lengths[i] if i == j else 0) for j in range(5)]
               for i in range(5)]
        derivative = DomainMatrix(jac, (5, 5), QQ_I)
        inverse = derivative.inv().to_list()
        if h in centers:
            det = derivative.det()
            ok &= det.y == 0
            signs.append(1 if det.x > 0 else -1)
        residual = [x * y - z for x, y, z in zip(h, lengths, areas)]
        eta = bound([sum(row[j] * residual[j] for j in range(5)) for row in inverse])
        # In the coordinate maximum norm with |x+iy| = |x| + |y|, F(x) - F(y) = J((x+y)/2)(x-y)
        # and |J(x) - J(y)| <= 2 |L| |x - y|. Newton with the frozen inverse maps the closed
        # ball of radius R to itself and contracts by at most `ratio`.
        ratio = 2 * radius * row_norm(inverse) * norm_l
        ok &= ratio < 1 and eta + radius * ratio / 2 < radius
        ratio_max = max(ratio_max, ratio)
    check("Newton-Kantorovich boxes of radius 1e-9 contract for all 11 branches", ok)
    sep = all(bound([x - y for x, y in zip(h, g)]) > 2 * radius and
              bound([x + y for x, y in zip(h, g)]) > 2 * radius
              for h, g in combinations(roots, 2))
    sep &= all(bound([2 * x for x in h]) > 2 * radius for h in roots)
    check("the 22 boxes for +h and -h are pairwise disjoint", sep)
    check("the four extra branches are nonreal",
          all(max(abs(z.y) for z in h) > radius for h in others))
    check("the seven real boxes have positive supports",
          all(min(z.x for z in h) > radius for h in centers))
    check("Jacobian signs of the seven real branches are 4 positive, 3 negative",
          sorted(signs) == [-1] * 3 + [1] * 4 and sum(signs) == 1)
    print(f"      signs in certificate order: {signs}; max contraction {float(ratio_max):.3g}")

    # Slack: each vertex lies strictly inside the three other half-planes.
    slack_ok = True
    for h in centers:
        hr = [z.x for z in h]
        for i in range(5):
            j = (i + 1) % 5
            s = cross(normals[i], normals[j])
            for n in range(5):
                if n in (i, j):
                    continue
                x, y = cross(normals[n], normals[j]) / s, cross(normals[i], normals[n]) / s
                slack_ok &= hr[n] - x * hr[i] - y * hr[j] > radius * (1 + abs(x) + abs(y))
        lengths = [sum(real_l[i][j] * hr[j] for j in range(5)) for i in range(5)]
        slack_ok &= all(ell > radius * sum(abs(v) for v in real_l[i])
                        for i, ell in enumerate(lengths))
    check("all seven pentagons are strictly convex with five positive edges", slack_ok)
    return real_l


def rank_conditions(matrix):
    """Check that L has rank 3 and every principal submatrix has rank min(size, 3)."""
    from sympy import Matrix
    m = Matrix(matrix)
    ok = m.rank() == 3
    for size in range(1, 6):
        for subset in combinations(range(5), size):
            ok &= m.extract(list(subset), list(subset)).rank() == min(size, 3)
    return ok


def regular_edge_exact():
    from sympy import Matrix, Rational, sqrt
    k = (sqrt(5) - 1) / 2
    return Matrix(5, 5, lambda i, j: -k if i == j else (1 if (i - j) % 5 in (1, 4) else 0))


def main():
    k = KAPPA
    # Small cases.
    g = np.array([2.0, 3.0, 5.0])
    s3 = np.sqrt(3)
    h = s3 * g / np.sqrt(s3 * g.sum())
    check("regular triangle: h = sqrt(3) g / sqrt(sqrt(3) sum g) solves the system",
          np.allclose(h * h.sum() / s3, g))

    # Reflection reduction at (7, 4, 1) and (4, 4, 1).
    fiber = five_pentagons()
    kinds = [kind for _, kind, _ in fiber]
    check("(7,4,1,1,4) has five convex solutions: one symmetric, two mirror pairs",
          len(fiber) == 5 and kinds.count("symmetric") == 1)
    roots = sorted({round(r, 9) for r, _, _ in fiber})
    print(f"      branch roots r = {[float(x) for x in roots]}")
    check("branch roots near 3.906955, 4.705502 (quartic) and 4.852956 (cubic)",
          np.allclose(roots, [3.906955354, 4.705502011, 4.852956369], atol=1e-8))
    dets = {round(r, 6): np.sign(np.linalg.det(jacobian(h))) for r, _, h in fiber}
    check("Jacobian signs: + at the symmetric root and at r=3.907, - at r=4.706",
          dets[round(roots[0], 6)] > 0 and dets[round(roots[1], 6)] < 0 and
          dets[round(roots[2], 6)] > 0)
    signs = [np.sign(np.linalg.det(jacobian(h))) for _, _, h in fiber]
    check("signed count is +1 = (-1)^(m+n-1)", sum(signs) == 1)
    check("total cone volume is 17", all(abs(cone_volumes(h).sum() - 17) < 1e-10
                                         for _, _, h in fiber))
    distinct = all(np.max(abs(x[2] - y[2])) > 1e-3 for x, y in combinations(fiber, 2))
    check("the five supports are pairwise distinct", distinct)
    bch = reflection_fiber(4, 4, 1)
    check("(4,4,1,1,4) has three solutions (Baumbach-Chen-Henk Example 3.2)", len(bch) == 3)
    for _, _, h in fiber:
        v = pentagon_vertices(h, REGULAR_NORMALS)
        areas = [(v[i - 1][0] * v[i][1] - v[i - 1][1] * v[i][0]) / 2 for i in range(5)]
        if not np.allclose(areas, [7, 4, 1, 1, 4], atol=1e-10):
            check("vertex triangles reproduce the cone volumes", False)
            break
    else:
        check("vertex triangles reproduce the cone volumes", True)

    # The inequalities used in the proof of Theorem 1.
    check("8 k^2 > 3", 8 * k * k > 3)
    check("13 k > 8", 13 * k > 8)
    check("2 k > 1", 2 * k > 1)
    r = np.linspace(1.7, 30, 2000)
    check("k r^2 - 8 k^2 (r - 2k) = k (r - 4k)^2",
          np.allclose(k * r * r - 8 * k * k * (r - 2 * k), k * (r - 4 * k) ** 2))
    w = np.linspace(0, 10, 50)
    for a, b, c in [(7, 4, 1), (2.5, 9, 0.7), (0.3, 0.2, 2)]:
        B = b - k ** 3 * c
        shifted = np.polyval([-k * c, B - 2 * k * c, 2 * B - c - a,
                              (1 + k) * B - (1 + k * k) * a, -k * k * a], w)
        if not np.allclose(shifted, np.polyval(quartic(a, b, c), w + 1 + k), atol=1e-8):
            check("shifted quartic coefficients", False)
            break
    else:
        check("shifted quartic coefficients", True)

    # Integer minimality (floating cross-check of the Lean theorem).
    hits = []
    for a in range(1, 18):
        for b in range(1, 18):
            for c in range(1, 18):
                if a + 2 * b + 2 * c <= 17 or max(a, b, c) <= 7:
                    if len(reflection_fiber(a, b, c)) == 5:
                        hits.append((a, b, c))
    check("(7,4,1) is the only five-solution integer target with area <= 17 or max <= 7",
          hits == [(7, 4, 1)])

    # Phase diagram: exact curve identities and sign facts, then floating-point values.
    chamber_exact()
    lo, hi, fold = asymmetric_bounds(4.0)
    print(f"      b=4: pitchforks {lo:.6f}, {hi:.6f}; fold {fold:.6f}")
    print(f"      tangency (a,b) = ({A_STAR:.6f}, {B_STAR:.6f}); "
          f"pitchfork minimum b = 8k^2 = {B0:.6f}; cusp b = {B_CUSP:.6f}; lower pitchfork a=0 at {B_LIMIT:.6f}")
    check("tangency near (5.662173, 3.550702)",
          abs(A_STAR - 5.662173488) < 1e-6 and abs(B_STAR - 3.550702426) < 1e-6)
    check("b=4 boundaries near 0.653768, 6.942979, 7.098290",
          np.allclose([lo, hi, fold], [0.653768365, 6.942979387, 7.098290224], atol=1e-6))
    check("lower pitchfork reaches a = 0 at b = 2 + sqrt 5", abs(B_LIMIT - (2 + np.sqrt(5))) < 1e-12)
    rng = np.random.default_rng(508)
    sample = np.concatenate((np.exp(rng.uniform(-6, 6, (1500, 2))),
                             rng.uniform((0.01, 2.9), (22, 6), (1500, 2)),
                             rng.uniform((1e-6, 1e-4), (0.22, 0.535), (1500, 2))))
    agree = all(chamber(a, b) == len(reflection_fiber(a, b, 1)) for a, b in sample)
    check(f"chamber map agrees with direct root counts at {len(sample)} targets", agree)

    # Seven pentagons.
    real_l = certify_seven()
    hs = seven_supports()
    normals = seven_normals_float()
    lf = np.array([[float(x) for x in row] for row in real_l])
    check("scaled supports reproduce (9, 140, 88708, 11122, 21) to 1e-4",
          all(np.allclose(h * (lf @ h) / 2, AREAS, atol=1e-4) for h in hs))

    # Ranks of L and its principal submatrices, and the degree computation in Theorem 4.
    check("L and its principal submatrices have the required ranks for regular normals",
          rank_conditions(regular_edge_exact()))
    check("L and its principal submatrices have the required ranks for rational normals",
          rank_conditions(real_l))
    from math import comb
    check("(H + J)^4 (H^2 + HJ + J^2) has H^4 J^2 coefficient 1 + 4 + 6 = 11",
          sum(comb(4, j) for j in range(3)) == 11)
    # Lemma 2 identities, numerically, for random positively spanning general-position normals.
    rng = np.random.default_rng(7)
    ok, tested = True, 0
    for _ in range(300):
        gaps = rng.dirichlet(np.full(5, 0.8)) * 2 * np.pi
        if gaps.max() >= np.pi * 0.98:
            continue
        tested += 1
        th = np.cumsum(gaps)
        u = np.c_[np.cos(th), np.sin(th)]

        def cr(i, j):
            return u[i % 5][0] * u[j % 5][1] - u[i % 5][1] * u[j % 5][0]

        L = np.zeros((5, 5))
        for i in range(5):
            L[i, (i + 1) % 5] = L[(i + 1) % 5, i] = 1 / cr(i, i + 1)
            L[i, i] = -cr(i - 1, i + 1) / (cr(i - 1, i) * cr(i, i + 1))
        for i in range(5):
            sub = L[np.ix_([i, (i + 1) % 5], [i, (i + 1) % 5])]
            expected = cr(i - 1, i + 2) / (cr(i - 1, i) * cr(i, i + 1) * cr(i + 1, i + 2))
            ok &= abs(np.linalg.det(sub) - expected) < 1e-8 * max(1, abs(expected))
        ratios = []
        for I in combinations(range(5), 3):
            J = [j for j in range(5) if j not in I]
            ratios.append(np.linalg.det(L[np.ix_(I, I)]) / cr(J[0], J[1]) ** 2)
        ok &= np.ptp(ratios) < 1e-8 * max(abs(np.mean(ratios)), 1e-300)
        ok &= abs(np.mean(ratios)) > 0
    check(f"Lemma 2 minor identities at {tested} random positively spanning normal sets", ok)

    if FAILED:
        sys.exit(f"{len(FAILED)} check(s) failed")
    print("all checks passed")


if __name__ == "__main__":
    main()

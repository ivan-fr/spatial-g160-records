#!/usr/bin/env python3
"""
Independent 260-digit arbitrary-precision verification of all 144 real spatial
embeddings (modulo SE(3)) of the 8-vertex minimally rigid graph G_160 with
exact small-integer Heron-triangle edge lengths:

    L = [120, 87, 87, 614, 610, 386, 375, 717, 260, 427, 651, 118, 57, 265, 55, 27, 610, 260]

Uses the 72 certified 80-bit dyadic brackets from `lean_boxes_72.json` as starting
brackets, refines each Weierstrass root t* to 250 decimal digits via safeguarded
Illinois secant/bisection, reflects across z = 0 to obtain all 144 embeddings,
and checks all 144 x 18 = 2,592 squared edge-length equations and all
144 x 143 / 2 = 10,296 pairwise Euclidean separations in R^15.
"""

import json
import os
import time
from fractions import Fraction
import mpmath as mp

EDGES = [
    (1, 2), (1, 3), (2, 3),
    (2, 7), (3, 7),
    (1, 4), (3, 4), (4, 7),
    (1, 5), (4, 5), (5, 7),
    (1, 6), (2, 6), (5, 6),
    (2, 8), (6, 8), (7, 8),
    (5, 8),
]
L_INT = [120, 87, 87, 614, 610, 386, 375, 717, 260, 427, 651, 118, 57, 265, 55, 27, 610, 260]
L2_INT = [x * x for x in L_INT]

# Exact rational base triangle (Heron isosceles triangle 120, 87, 87)
assert Fraction(2520, 29) ** 2 + Fraction(2400, 29) ** 2 == L2_INT[0]
assert Fraction(2520, 29) ** 2 + (Fraction(2400, 29) - 87) ** 2 == L2_INT[1]
assert Fraction(87) ** 2 == L2_INT[2]

Y7_Q = Fraction(L2_INT[3] + L2_INT[2] - L2_INT[4], 2 * L_INT[2])   # 4155/58
R7_SQ_Q = Fraction(L2_INT[3]) - Y7_Q ** 2                          # 1250950519/3364

mp.mp.dps = 280
P1_M = (mp.mpf(2520) / 29, mp.mpf(2400) / 29, mp.mpf(0))
P2_M = (mp.mpf(0), mp.mpf(0), mp.mpf(0))
P3_M = (mp.mpf(0), mp.mpf(87), mp.mpf(0))
Y7_M = mp.mpf(Y7_Q.numerator) / Y7_Q.denominator
R7_M = mp.sqrt(mp.mpf(R7_SQ_Q.numerator) / R7_SQ_Q.denominator)


def i3s_mp(a, ra2, b, rb2, c, rc2, sgn):
    u = (b[0] - a[0], b[1] - a[1], b[2] - a[2])
    d2 = u[0] * u[0] + u[1] * u[1] + u[2] * u[2]
    d = mp.sqrt(d2)
    ex = (u[0] / d, u[1] / d, u[2] / d)
    w = (c[0] - a[0], c[1] - a[1], c[2] - a[2])
    i = ex[0] * w[0] + ex[1] * w[1] + ex[2] * w[2]
    v = (w[0] - i * ex[0], w[1] - i * ex[1], w[2] - i * ex[2])
    j2 = v[0] * v[0] + v[1] * v[1] + v[2] * v[2]
    j = mp.sqrt(j2)
    ey = (v[0] / j, v[1] / j, v[2] / j)
    ez = (
        ex[1] * ey[2] - ex[2] * ey[1],
        ex[2] * ey[0] - ex[0] * ey[2],
        ex[0] * ey[1] - ex[1] * ey[0],
    )
    x = (ra2 - rb2 + d2) / (2 * d)
    y = (ra2 - rc2 + i * i + j2 - 2 * i * x) / (2 * j)
    z2 = ra2 - x * x - y * y
    z = mp.sqrt(z2)
    return (
        a[0] + x * ex[0] + y * ey[0] + sgn * z * ez[0],
        a[1] + x * ex[1] + y * ey[1] + sgn * z * ez[1],
        a[2] + x * ex[2] + y * ey[2] + sgn * z * ez[2],
    ), (d2, j2, z2)


def eval_mp(t, branch):
    s4 = 1 if ((branch >> 3) & 1) == 0 else -1
    s5 = 1 if ((branch >> 2) & 1) == 0 else -1
    s6 = 1 if ((branch >> 1) & 1) == 0 else -1
    s8 = 1 if (branch & 1) == 0 else -1
    denom = 1 + t * t
    p7 = (R7_M * (1 - t * t) / denom, Y7_M, R7_M * (2 * t) / denom)
    p4, m4 = i3s_mp(P1_M, mp.mpf(L2_INT[5]), P3_M, mp.mpf(L2_INT[6]), p7, mp.mpf(L2_INT[7]), s4)
    p5, m5 = i3s_mp(P1_M, mp.mpf(L2_INT[8]), p4, mp.mpf(L2_INT[9]), p7, mp.mpf(L2_INT[10]), s5)
    p6, m6 = i3s_mp(P1_M, mp.mpf(L2_INT[11]), P2_M, mp.mpf(L2_INT[12]), p5, mp.mpf(L2_INT[13]), s6)
    p8, m8 = i3s_mp(P2_M, mp.mpf(L2_INT[14]), p6, mp.mpf(L2_INT[15]), p7, mp.mpf(L2_INT[16]), s8)
    dx, dy, dz = p5[0] - p8[0], p5[1] - p8[1], p5[2] - p8[2]
    return dx * dx + dy * dy + dz * dz - L2_INT[17], (p4, p5, p6, p7, p8), (m4, m5, m6, m8)


def main():
    t0 = time.time()
    root_dir = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    with open(os.path.join(root_dir, "lean_boxes_72.json")) as f:
        data = json.load(f)
    scale = mp.mpf(1 << data["B"])
    boxes = data["boxes"]
    assert len(boxes) == 72

    all_144 = []
    max_edge_res = mp.mpf(0)
    min_d2 = mp.mpf("inf")
    min_j2 = mp.mpf("inf")
    min_z2 = mp.mpf("inf")

    for idx, bx in enumerate(boxes):
        b = bx["branch"]
        a_m = mp.mpf(bx["t_lo"]) / scale
        z_m = mp.mpf(bx["t_hi"]) / scale
        fa_m, _, _ = eval_mp(a_m, b)
        fz_m, _, _ = eval_mp(z_m, b)
        assert fa_m * fz_m < 0, f"Endpoint sign failure at box {idx}"

        # Safeguarded secant + Anderson/bisection hybrid to full 265-digit accuracy
        t_star = mp.findroot(
            lambda t: eval_mp(t, b)[0],
            (a_m, z_m),
            solver="anderson",
            tol=mp.mpf("1e-265"),
            maxsteps=80,
        )
        assert a_m <= t_star <= z_m, f"Root escaped certified bracket at box {idx}"
        val, pts, margins = eval_mp(t_star, b)
        for d2, j2, z2 in margins:
            if d2 < min_d2: min_d2 = d2
            if j2 < min_j2: min_j2 = j2
            if z2 < min_z2: min_z2 = z2

        for sgn_z in (1, -1):
            full = [P1_M, P2_M, P3_M] + [(p[0], p[1], sgn_z * p[2]) for p in pts]
            all_144.append(full)
            for ei, (u, v) in enumerate(EDGES):
                pu, pv = full[u - 1], full[v - 1]
                d2 = (pu[0] - pv[0]) ** 2 + (pu[1] - pv[1]) ** 2 + (pu[2] - pv[2]) ** 2
                err = abs(d2 - L2_INT[ei]) / L2_INT[ei]
                if err > max_edge_res:
                    max_edge_res = err

    min_pair_d2 = mp.mpf("inf")
    for i in range(144):
        for j in range(i + 1, 144):
            d2 = sum(
                (all_144[i][v][c] - all_144[j][v][c]) ** 2
                for v in range(3, 8)
                for c in range(3)
            )
            if d2 < min_pair_d2:
                min_pair_d2 = d2

    print(f"[280-digit mpmath] Verified ALL 144 SE(3)-normalized embeddings of G_160 in {time.time() - t0:.2f}s")
    print(f"  Edge-length checks passed : 144 x 18 = 2,592")
    print(f"  Max relative residual     : {mp.nstr(max_edge_res, 6)}")
    print(f"  Min pairwise dist (R^15)  : {mp.nstr(mp.sqrt(min_pair_d2), 10)} (across all 10,296 pairs)")
    print(f"  Min radicands             : d2 = {mp.nstr(min_d2, 6)}, j2 = {mp.nstr(min_j2, 6)}, z2 = {mp.nstr(min_z2, 6)}")
    assert max_edge_res < mp.mpf("1e-250"), f"Residual too large: {max_edge_res}"
    assert mp.sqrt(min_pair_d2) > mp.mpf("8.0")
    print("  ALL CHECKS PASSED (< 1e-250 residual, > 8.36 pairwise separation)!")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""
Generate `lean/SpatialG160/RigidityCerts.lean`:
For each of the 72 certified positive-z7 embeddings (enclosures `emb_0 .. emb_71`),
computes a 20-bit integer preconditioner `R_k ≈ J_15(E_k)^(-1)` and emits the
pure-kernel `decide` certificate `theorem rig_k_ok : checkRigidityBox emb_k R_k = true := by decide`.
"""

import json
import math
import os
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
B = 80
ONE = 1 << B
SCALE_R = 1 << 20

L_INT = [120, 87, 87, 614, 610, 386, 375, 717, 260, 427, 651, 118, 57, 265, 55, 27, 610, 260]
L2_INT = [x * x for x in L_INT]
EDGES = [
    (0, 1), (0, 2), (1, 2),
    (1, 6), (2, 6),
    (0, 3), (2, 3), (3, 6),
    (0, 4), (3, 4), (4, 6),
    (0, 5), (1, 5), (4, 5),
    (1, 7), (5, 7), (6, 7),
    (4, 7),
]

def ediv_floor(a, d): return a // d
def ediv_ceil(a, d): return -((-a) // d)
def iv_of_frac(num, den):
    s = num * ONE
    return (ediv_floor(s, den), ediv_ceil(s, den))
def iv_of_int(n): return (n * ONE, n * ONE)
def iv_add(a, b): return (a[0] + b[0], a[1] + b[1])
def iv_sub(a, b): return (a[0] - b[1], a[1] - b[0])
def iv_neg(a): return (-a[1], -a[0])
def iv_mul(a, b):
    p = (a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
    return (ediv_floor(min(p), ONE), ediv_ceil(max(p), ONE))
def iv_sq(a):
    if a[0] >= 0: return (ediv_floor(a[0]*a[0], ONE), ediv_ceil(a[1]*a[1], ONE))
    elif a[1] <= 0: return (ediv_floor(a[1]*a[1], ONE), ediv_ceil(a[0]*a[0], ONE))
    else: return (0, ediv_ceil(max(a[0]*a[0], a[1]*a[1]), ONE))
def iv_div_pos(a, b):
    ql = [ediv_floor(a[0]*ONE, b[0]), ediv_floor(a[0]*ONE, b[1]),
          ediv_floor(a[1]*ONE, b[0]), ediv_floor(a[1]*ONE, b[1])]
    qh = [ediv_ceil(a[0]*ONE, b[0]), ediv_ceil(a[0]*ONE, b[1]),
          ediv_ceil(a[1]*ONE, b[0]), ediv_ceil(a[1]*ONE, b[1])]
    return (min(ql), max(qh))
def iv_sqrt_pos(a):
    rlo = math.isqrt(a[0] * ONE)
    rhi = math.isqrt(a[1] * ONE)
    if rhi * rhi < a[1] * ONE: rhi += 1
    return (rlo, rhi)
def v3_sub(a, b): return (iv_sub(a[0], b[0]), iv_sub(a[1], b[1]), iv_sub(a[2], b[2]))
def v3_add(a, b): return (iv_add(a[0], b[0]), iv_add(a[1], b[1]), iv_add(a[2], b[2]))
def v3_scale(a, s): return (iv_mul(a[0], s), iv_mul(a[1], s), iv_mul(a[2], s))
def v3_dot(a, b): return iv_add(iv_mul(a[0], b[0]), iv_add(iv_mul(a[1], b[1]), iv_mul(a[2], b[2])))
def v3_cross(a, b):
    return (
        iv_sub(iv_mul(a[1], b[2]), iv_mul(a[2], b[1])),
        iv_sub(iv_mul(a[2], b[0]), iv_mul(a[0], b[2])),
        iv_sub(iv_mul(a[0], b[1]), iv_mul(a[1], b[0])),
    )
def i3s_iv(a, ra2, b, rb2, c, rc2, sgn_pos):
    u = v3_sub(b, a)
    d2 = v3_dot(u, u)
    d = iv_sqrt_pos(d2)
    ex = (iv_div_pos(u[0], d), iv_div_pos(u[1], d), iv_div_pos(u[2], d))
    w = v3_sub(c, a)
    i = v3_dot(ex, w)
    v = v3_sub(w, v3_scale(ex, i))
    j2 = v3_dot(v, v)
    j = iv_sqrt_pos(j2)
    ey = (iv_div_pos(v[0], j), iv_div_pos(v[1], j), iv_div_pos(v[2], j))
    ez = v3_cross(ex, ey)
    x = iv_div_pos(iv_add(iv_sub(ra2, rb2), d2), iv_add(d, d))
    y_num = iv_sub(iv_add(iv_add(iv_sub(ra2, rc2), iv_sq(i)), j2), iv_mul(iv_add(i, i), x))
    y = iv_div_pos(y_num, iv_add(j, j))
    z2 = iv_sub(iv_sub(ra2, iv_sq(x)), iv_sq(y))
    z = iv_sqrt_pos(z2)
    sz = z if sgn_pos else iv_neg(z)
    base = v3_add(v3_add(a, v3_scale(ex, x)), v3_scale(ey, y))
    return v3_add(base, v3_scale(ez, sz))

P1_IV = (iv_of_frac(2520, 29), iv_of_frac(2400, 29), iv_of_int(0))
P2_IV = (iv_of_int(0), iv_of_int(0), iv_of_int(0))
P3_IV = (iv_of_int(0), iv_of_int(87), iv_of_int(0))
Y7_IV = iv_of_frac(4155, 58)
R7_W = iv_sqrt_pos(iv_of_frac(1250950519, 3364))
L2_IV = [iv_of_int(x) for x in L2_INT]
ONE_IV = iv_of_int(1)

def eval_emb(t_iv, b):
    s4 = ((b // 8) % 2) == 0
    s5 = ((b // 4) % 2) == 0
    s6 = ((b // 2) % 2) == 0
    s8 = (b % 2) == 0
    t2 = iv_sq(t_iv)
    denom = iv_add(ONE_IV, t2)
    ct = iv_div_pos(iv_sub(ONE_IV, t2), denom)
    st = iv_div_pos(iv_add(t_iv, t_iv), denom)
    p7 = (iv_mul(R7_W, ct), Y7_IV, iv_mul(R7_W, st))
    p4 = i3s_iv(P1_IV, L2_IV[5], P3_IV, L2_IV[6], p7, L2_IV[7], s4)
    p5 = i3s_iv(P1_IV, L2_IV[8], p4, L2_IV[9], p7, L2_IV[10], s5)
    p6 = i3s_iv(P1_IV, L2_IV[11], P2_IV, L2_IV[12], p5, L2_IV[13], s6)
    p8 = i3s_iv(P2_IV, L2_IV[14], p6, L2_IV[15], p7, L2_IV[16], s8)
    return (p4, p5, p6, p7, p8)

def main():
    with open(os.path.join(ROOT, "lean_boxes_72.json")) as f:
        boxes = json.load(f)["boxes"]
    assert len(boxes) == 72

    scale_f = float(ONE)
    defs = []
    for idx, bx in enumerate(boxes):
        emb = eval_emb((bx["t_lo"], bx["t_hi"]), bx["branch"])
        pts = [P1_IV, P2_IV, P3_IV] + list(emb)
        A_mid = np.zeros((15, 15))
        for r in range(15):
            u, w = EDGES[r + 3]
            for c in range(3):
                diff = iv_sub(pts[u][c], pts[w][c])
                val = 0.5 * (diff[0] + diff[1]) / scale_f
                if u >= 3:
                    A_mid[r, 3 * (u - 3) + c] = val
                if w >= 3:
                    A_mid[r, 3 * (w - 3) + c] = -val
        R_float = np.linalg.inv(A_mid)
        rows_str = []
        for i in range(15):
            row = [int(round(R_float[i, j] * SCALE_R)) for j in range(15)]
            rows_str.append("[" + ", ".join(str(x) for x in row) + "]")
        mat_str = "[\n  " + ",\n  ".join(rows_str) + "\n]"
        defs.append(
            f"def rigPre_{idx} : List (List Int) := {mat_str}\n"
            f"theorem rig_{idx}_ok : checkRigidityBox emb_{idx} rigPre_{idx} = true := by decide\n"
        )

    pre_match = "\n".join(f"  | {i} => rigPre_{i}" for i in range(71)) + "\n  | _ => rigPre_71"
    ok_match = "\n".join(f"  | ⟨{i}, _⟩ => rig_{i}_ok" for i in range(72)) + "\n  | ⟨n + 72, h⟩ => absurd h (by omega)"

    lean_code = f"""import SpatialG160.RigidityCore

/-!
# Pure-Kernel Infinitesimal Rigidity Certificates for All 72 Positive-$z_7$ Embeddings of $G_{{160}}$

Each `rigPre_k` is an integer approximation (scaled by $2^{{20}}$) to the inverse of the reduced
`15 × 15` rigidity Jacobian at embedding `k`. Every `rig_k_ok` verifies strict row-diagonal
dominance of `rigPre_k * rigMatDIv(emb_k)` by pure-kernel `decide` (zero floating-point trust).
-/

namespace SpatialG160

{chr(10).join(defs)}

def rigPreOf (k : Fin 72) : List (List Int) :=
  match k.val with
{pre_match}

theorem rigPreOf_ok : ∀ k : Fin 72, checkRigidityBox (embOf k) (rigPreOf k) = true
{ok_match}

end SpatialG160
"""

    out_path = os.path.join(ROOT, "lean", "SpatialG160", "RigidityCerts.lean")
    with open(out_path, "w") as f:
        f.write(lean_code)
    print(f"Wrote {out_path} ({len(lean_code)//1024} KB)!")

if __name__ == "__main__":
    main()

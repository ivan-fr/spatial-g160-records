import time
import math
import mpmath as mp
import sympy as sp

mp.mp.dps = 80  # first check at 80 digits, then we'll do 250 digits!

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
assert len(L_INT) == 18

# 1. Exact integer base triangle coordinates!
# Place p2 = (0, 0, 0), p1 = (120, 0, 0), p3 = (60, 63, 0)
# Check: |p1-p2|^2 = 120^2, |p1-p3|^2 = 60^2+63^2 = 7569 = 87^2, |p2-p3|^2 = 60^2+63^2 = 87^2!
p2 = (mp.mpf(0), mp.mpf(0), mp.mpf(0))
p1 = (mp.mpf(120), mp.mpf(0), mp.mpf(0))
p3 = (mp.mpf(60), mp.mpf(63), mp.mpf(0))
assert 60**2 + 63**2 == 87**2
print("Base triangle exact integers: p2=(0,0,0), p1=(120,0,0), p3=(60,63,0) -> (120, 87, 87) OK!")

# 2. Compute exact degree-80 resultant R_80(y1) and R_80(y4) using SymPy!
t0 = time.time()
y1, y2, y3, y4 = sp.symbols('y1 y2 y3 y4')
dmap = {e: sp.Integer(v*v) for e, v in zip(EDGES, L_INT)}
dmap[(1, 7)] = y1
dmap[(1, 8)] = y2
dmap[(2, 4)] = y3
dmap[(2, 5)] = y4

def cm5(verts):
    M = sp.zeros(6, 6)
    for i in range(1, 6):
        M[0, i] = 1; M[i, 0] = 1
    for i in range(5):
        for j in range(5):
            if i != j:
                u, v = verts[i], verts[j]
                M[i+1, j+1] = dmap[(min(u, v), max(u, v))]
    return sp.expand(M.det())

E1 = cm5([1, 2, 3, 4, 7])
E2 = cm5([1, 2, 4, 5, 7])
E3 = cm5([1, 2, 5, 6, 8])
E4 = cm5([1, 2, 5, 7, 8])
print(f"Built 4 exact integer CM5 polynomials in {time.time()-t0:.2f}s")

t1 = time.time()
C_left = sp.Poly(sp.resultant(E1, E2, y3), y1, y4, domain='ZZ')
C_right = sp.Poly(sp.resultant(E3, E4, y2), y1, y4, domain='ZZ')
# Divide out exact integer content!
C_left = C_left.primitive()[1]
C_right = C_right.primitive()[1]
print(f"Built primitive C_left (deg {C_left.degree(y1)},{C_left.degree(y4)}, {len(C_left.terms())} terms) & C_right (deg {C_right.degree(y1)},{C_right.degree(y4)}, {len(C_right.terms())} terms) in {time.time()-t1:.2f}s")

# Note: resultant of degree-(8,4) and degree-(4,8) in ZZ[y1][y4] is a 12x12 Sylvester determinant over ZZ[y1]!
# Compute R_80(y1) directly via Sylvester det over ZZ[y1] (using SymPy DomainMatrix / resultant)!
t2 = time.time()
R80_y1 = sp.Poly(sp.resultant(C_left.as_expr(), C_right.as_expr(), y4), y1, domain='ZZ')
_, R80_y1 = R80_y1.primitive()
max_bits = max(int(abs(c)).bit_length() for c in R80_y1.all_coeffs())
print(f"Computed exact primitive R_80(y1) of degree {R80_y1.degree()} in {time.time()-t2:.2f}s (max coeff {max_bits} bits, ~{int(max_bits*0.30103)} digits)!")

# Save exact R_80(y1) integer coefficients for pandroots & pandrealpcs!
coeffs = [int(c) for c in R80_y1.all_coeffs()] # highest degree first
import os
root_dir = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
with open(os.path.join(root_dir, 'r80_y1_coeffs.txt'), 'w') as f:
    for c in coeffs:
        f.write(f"{c}\n")
print("Saved r80_y1_coeffs.txt!")

# Quick check of Sturm / real root count of R_80(y1) via SymPy count_roots!
t3 = time.time()
n_real_y1 = sp.Poly(R80_y1, y1).count_roots()
print(f"EXACT algebraic real root count of R_80(y1) (Sturm/Collins-Akritas): {n_real_y1} / {R80_y1.degree()} in {time.time()-t3:.2f}s!!")

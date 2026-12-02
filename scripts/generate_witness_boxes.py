import json
import math
import os
from fractions import Fraction

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

B = 80
ONE = 1 << B

L_INT = [120, 87, 87, 614, 610, 386, 375, 717, 260, 427, 651, 118, 57, 265, 55, 27, 610, 260]
L2_INT = [x * x for x in L_INT]
Y7_Q = Fraction(L2_INT[3] + L2_INT[2] - L2_INT[4], 2 * L_INT[2])   # 4155/58
R7_SQ_Q = Fraction(L2_INT[3]) - Y7_Q**2                            # 1250950519/3364

def ediv_floor(a, d):
    assert d > 0
    return a // d

def ediv_ceil(a, d):
    assert d > 0
    return -((-a) // d)

def iv_of_frac(num, den):
    s = num * ONE
    return (ediv_floor(s, den), ediv_ceil(s, den))

def iv_of_int(n):
    return (n * ONE, n * ONE)

def iv_add(a, b): return (a[0] + b[0], a[1] + b[1])
def iv_sub(a, b): return (a[0] - b[1], a[1] - b[0])
def iv_neg(a): return (-a[1], -a[0])

def iv_mul(a, b):
    p = (a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
    return (ediv_floor(min(p), ONE), ediv_ceil(max(p), ONE))

def iv_sq(a):
    if a[0] >= 0:
        return (ediv_floor(a[0]*a[0], ONE), ediv_ceil(a[1]*a[1], ONE))
    elif a[1] <= 0:
        return (ediv_floor(a[1]*a[1], ONE), ediv_ceil(a[0]*a[0], ONE))
    else:
        mx = max(a[0]*a[0], a[1]*a[1])
        return (0, ediv_ceil(mx, ONE))

def iv_div_pos(a, b):
    assert b[0] > 0
    ql = [ediv_floor(a[0]*ONE, b[0]), ediv_floor(a[0]*ONE, b[1]),
          ediv_floor(a[1]*ONE, b[0]), ediv_floor(a[1]*ONE, b[1])]
    qh = [ediv_ceil(a[0]*ONE, b[0]), ediv_ceil(a[0]*ONE, b[1]),
          ediv_ceil(a[1]*ONE, b[0]), ediv_ceil(a[1]*ONE, b[1])]
    return (min(ql), max(qh))

def iv_sqrt_pos_witness(a):
    assert a[0] > 0
    nlo = a[0] * ONE
    nhi = a[1] * ONE
    rlo = math.isqrt(nlo)
    rhi = math.isqrt(nhi)
    if rhi * rhi < nhi:
        rhi += 1
    assert a[0] > 0 and rlo >= 0 and rlo * rlo <= nlo and nhi <= rhi * rhi and rhi >= 0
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

def i3s_iv_w(a, ra2, b, rb2, c, rc2, sgn_pos):
    u = v3_sub(b, a)
    d2 = v3_dot(u, u)
    d = iv_sqrt_pos_witness(d2)
    ex = (iv_div_pos(u[0], d), iv_div_pos(u[1], d), iv_div_pos(u[2], d))
    w = v3_sub(c, a)
    i = v3_dot(ex, w)
    v = v3_sub(w, v3_scale(ex, i))
    j2 = v3_dot(v, v)
    j = iv_sqrt_pos_witness(j2)
    ey = (iv_div_pos(v[0], j), iv_div_pos(v[1], j), iv_div_pos(v[2], j))
    ez = v3_cross(ex, ey)
    two_d = iv_add(d, d)
    two_j = iv_add(j, j)
    x = iv_div_pos(iv_add(iv_sub(ra2, rb2), d2), two_d)
    y_num = iv_sub(iv_add(iv_add(iv_sub(ra2, rc2), iv_sq(i)), j2), iv_mul(iv_add(i, i), x))
    y = iv_div_pos(y_num, two_j)
    z2 = iv_sub(iv_sub(ra2, iv_sq(x)), iv_sq(y))
    z = iv_sqrt_pos_witness(z2)
    sz = z if sgn_pos else iv_neg(z)
    base = v3_add(v3_add(a, v3_scale(ex, x)), v3_scale(ey, y))
    return v3_add(base, v3_scale(ez, sz)), (d, j, z)

P1_IV = (iv_of_frac(2520, 29), iv_of_frac(2400, 29), iv_of_int(0))
P2_IV = (iv_of_int(0), iv_of_int(0), iv_of_int(0))
P3_IV = (iv_of_int(0), iv_of_int(87), iv_of_int(0))
Y7_IV = iv_of_frac(4155, 58)
R7_SQ_IV = iv_of_frac(1250950519, 3364)
R7_W = iv_sqrt_pos_witness(R7_SQ_IV)
L2_IV = [iv_of_int(x) for x in L2_INT]
ONE_IV = iv_of_int(1)

def eval_branch_w(t_iv, b):
    assert t_iv[0] > 0
    s4 = ((b // 8) % 2) == 0
    s5 = ((b // 4) % 2) == 0
    s6 = ((b // 2) % 2) == 0
    s8 = (b % 2) == 0
    t2 = iv_sq(t_iv)
    denom = iv_add(ONE_IV, t2)
    ct = iv_div_pos(iv_sub(ONE_IV, t2), denom)
    st = iv_div_pos(iv_add(t_iv, t_iv), denom)
    p7 = (iv_mul(R7_W, ct), Y7_IV, iv_mul(R7_W, st))
    p4, w4 = i3s_iv_w(P1_IV, L2_IV[5], P3_IV, L2_IV[6], p7, L2_IV[7], s4)
    p5, w5 = i3s_iv_w(P1_IV, L2_IV[8], p4, L2_IV[9], p7, L2_IV[10], s5)
    p6, w6 = i3s_iv_w(P1_IV, L2_IV[11], P2_IV, L2_IV[12], p5, L2_IV[13], s6)
    p8, w8 = i3s_iv_w(P2_IV, L2_IV[14], p6, L2_IV[15], p7, L2_IV[16], s8)
    diff = v3_sub(p5, p8)
    val = iv_sub(v3_dot(diff, diff), L2_IV[17])
    return val, (p4, p5, p6, p7, p8), (w4, w5, w6, w8)

with open(os.path.join(ROOT, "lean_boxes_72.json")) as f:
    data = json.load(f)

boxes = data["boxes"]
assert len(boxes) == 72

def fmt_div(iv):
    return f"⟨{iv[0]}, {iv[1]}⟩"

def fmt_dvec3(v):
    return f"⟨{fmt_div(v[0])}, {fmt_div(v[1])}, {fmt_div(v[2])}⟩"

def fmt_emb(emb):
    return f"⟨{fmt_dvec3(emb[0])}, {fmt_dvec3(emb[1])}, {fmt_dvec3(emb[2])}, {fmt_dvec3(emb[3])}, {fmt_dvec3(emb[4])}⟩"

def fmt_i3sw(w):
    return f"⟨{fmt_div(w[0])}, {fmt_div(w[1])}, {fmt_div(w[2])}⟩"

def fmt_bw(bw):
    return f"⟨{fmt_i3sw(bw[0])}, {fmt_i3sw(bw[1])}, {fmt_i3sw(bw[2])}, {fmt_i3sw(bw[3])}⟩"

box_defs = []
enclosures = []
for idx, bx in enumerate(boxes):
    b = bx["branch"]
    t_lo = bx["t_lo"]
    t_hi = bx["t_hi"]
    assert 0 < t_lo < t_hi
    v_lo, _, w_lo = eval_branch_w((t_lo, t_lo), b)
    v_hi, _, w_hi = eval_branch_w((t_hi, t_hi), b)
    _, emb, w_all = eval_branch_w((t_lo, t_hi), b)
    assert (v_lo[1] < 0 and 0 < v_hi[0]) or (0 < v_lo[0] and v_hi[1] < 0), f"Sign fail at {idx}"
    enclosures.append([c for p in emb for c in p])
    box_defs.append(
        f"def box_{idx} : RootBox := ⟨{b}, {t_lo}, {t_hi},\n"
        f"  {fmt_bw(w_lo)},\n"
        f"  {fmt_bw(w_hi)},\n"
        f"  {fmt_bw(w_all)}⟩\n"
        f"def emb_{idx} : EmbBox := {fmt_emb(emb)}\n"
        f"theorem box_{idx}_ok : checkOneBox box_{idx} = some emb_{idx} := by decide\n"
    )

for i in range(72):
    for j in range(i + 1, 72):
        assert any(enclosures[i][c][1] < enclosures[j][c][0] or enclosures[j][c][1] < enclosures[i][c][0] for c in range(15))

box_match = "\n".join(f"  | {i} => box_{i}" for i in range(71)) + "\n  | _ => box_71"
emb_match = "\n".join(f"  | {i} => emb_{i}" for i in range(71)) + "\n  | _ => emb_71"

# Split pairwise disjointness into 6 small rows of 12 indices each for ultra-fast kernel decide!
disj_chunks = []
for c in range(6):
    lo = c * 12
    hi = lo + 12
    checks = []
    for i in range(lo, hi):
        for j in range(i + 1, 72):
            checks.append(f"EmbBox.disjoint emb_{i} emb_{j}")
    expr = " && ".join(checks) if checks else "true"
    disj_chunks.append(f"theorem disj_chunk_{c} : ({expr}) = true := by decide")

# Helper: build a clean Fin 72 → Fin 72 → Bool table check via chunks
# Actually even cleaner: define `checkRow (i : Fin 72) : Bool` that checks `∀ j > i, EmbBox.disjoint (embOf i) (embOf j)`!
row_theorems = []
for i in range(72):
    row_theorems.append(
        f"theorem rowDisj_{i} : (List.finRange 72).all (fun j => decide (j.val ≤ {i}) || EmbBox.disjoint (embOf ⟨{i}, by decide⟩) (embOf j)) = true := by decide"
    )

box_ok_cases = "\n".join(f"  | ⟨{i}, _⟩ => box_{i}_ok" for i in range(72)) + "\n  | ⟨n + 72, h⟩ => absurd h (by omega)"
row_disj_cases = "\n".join(f"    | ⟨{i}, _⟩ => exact rowDisj_{i}" for i in range(72)) + "\n    | ⟨n + 72, hlt⟩ => exact absurd hlt (by omega)"

lean_code = f"""import SpatialG160.Geometry

/-!
# Certified 80-bit Dyadic Root Boxes for the 72 Positive-$z_7$ Embeddings of $G_{{160}}$

Contains the 72 exact 80-bit dyadic brackets `[tLo / 2^80, tHi / 2^80] ⊂ (0, ∞)` together with
precomputed square-root witnesses and certified 15D vertex enclosures `emb_0 .. emb_71`.
Every single box is verified individually by pure-kernel `decide` (`box_0_ok .. box_71_ok`),
and all 2,556 pairwise disjointness checks are verified row-by-row (`rowDisj_0 .. rowDisj_71`).
-/

namespace SpatialG160

/-- Precomputed square-root witnesses for the 4 sequential 3-sphere steps `(p4, p5, p6, p8)`. -/
structure BranchSqrtW where
  w4 : I3sSqrtW
  w5 : I3sSqrtW
  w6 : I3sSqrtW
  w8 : I3sSqrtW
  deriving DecidableEq, Repr

/-- A certified Weierstrass root bracket on a given 4-bit sign branch with sqrt witnesses. -/
structure RootBox where
  branch : Nat
  tLo : Int
  tHi : Int
  wLo : BranchSqrtW
  wHi : BranchSqrtW
  wAll : BranchSqrtW
  deriving DecidableEq, Repr

/-- Five 3D vertex enclosures `(p4, p5, p6, p7, p8)`. -/
structure EmbBox where
  p4 : DVec3
  p5 : DVec3
  p6 : DVec3
  p7 : DVec3
  p8 : DVec3
  deriving DecidableEq, Repr

def EmbBox.disjoint (a b : EmbBox) : Bool :=
  a.p4.disjoint b.p4 || a.p5.disjoint b.p5 || a.p6.disjoint b.p6 ||
  a.p7.disjoint b.p7 || a.p8.disjoint b.p8

-- Precomputed dyadic constants for the witness edge lengths
def p1DIv : DVec3 := ⟨DIv.ofFrac 2520 29, DIv.ofFrac 2400 29, DIv.ofInt 0⟩
def p2DIv : DVec3 := ⟨DIv.ofInt 0, DIv.ofInt 0, DIv.ofInt 0⟩
def p3DIv : DVec3 := ⟨DIv.ofInt 0, DIv.ofInt 87, DIv.ofInt 0⟩
def y7DIv : DIv := DIv.ofFrac 4155 58
def r7SqDIv : DIv := DIv.ofFrac 1250950519 3364
def r7W : DIv := {fmt_div(R7_W)}

def l2_5  : DIv := DIv.ofInt (386 * 386)
def l2_6  : DIv := DIv.ofInt (375 * 375)
def l2_7  : DIv := DIv.ofInt (717 * 717)
def l2_8  : DIv := DIv.ofInt (260 * 260)
def l2_9  : DIv := DIv.ofInt (427 * 427)
def l2_10 : DIv := DIv.ofInt (651 * 651)
def l2_11 : DIv := DIv.ofInt (118 * 118)
def l2_12 : DIv := DIv.ofInt (57 * 57)
def l2_13 : DIv := DIv.ofInt (265 * 265)
def l2_14 : DIv := DIv.ofInt (55 * 55)
def l2_15 : DIv := DIv.ofInt (27 * 27)
def l2_16 : DIv := DIv.ofInt (610 * 610)
def l2_17 : DIv := DIv.ofInt (260 * 260)
def oneDIv : DIv := DIv.ofInt 1

def branchS4 (b : Nat) : Bool := ((b / 8) % 2) == 0
def branchS5 (b : Nat) : Bool := ((b / 4) % 2) == 0
def branchS6 (b : Nat) : Bool := ((b / 2) % 2) == 0
def branchS8 (b : Nat) : Bool := (b % 2) == 0

/-- Witness-checked evaluation of `r7 = √(1250950519 / 3364)`. -/
def checkR7 : Bool :=
  (r7SqDIv.checkSqrtPos r7W).isSome

theorem checkR7_true : checkR7 = true := by decide

/-- Dyadic interval evaluation of the 4-step 3-sphere branch at Weierstrass interval `tI`. -/
def evalBranchDIvW (tI : DIv) (b : Nat) (bw : BranchSqrtW) : Option (DIv × EmbBox) :=
  if tI.lo ≤ 0 then none
  else
    let t2 := tI.sq
    let denom := oneDIv.add t2
    match (oneDIv.sub t2).divPos denom, (tI.add tI).divPos denom with
    | some ct, some st =>
      let p7 : DVec3 := ⟨r7W.mul ct, y7DIv, r7W.mul st⟩
      match i3sDIvW p1DIv l2_5 p3DIv l2_6 p7 l2_7 (branchS4 b) bw.w4 with
      | none => none
      | some p4 =>
        match i3sDIvW p1DIv l2_8 p4 l2_9 p7 l2_10 (branchS5 b) bw.w5 with
        | none => none
        | some p5 =>
          match i3sDIvW p1DIv l2_11 p2DIv l2_12 p5 l2_13 (branchS6 b) bw.w6 with
          | none => none
          | some p6 =>
            match i3sDIvW p2DIv l2_14 p6 l2_15 p7 l2_16 (branchS8 b) bw.w8 with
            | none => none
            | some p8 =>
              let diff := p5.sub p8
              let val := (diff.dot diff).sub l2_17
              some (val, ⟨p4, p5, p6, p7, p8⟩)
    | _, _ => none

/-- Verify a single root box: positive domain, valid enclosure on `[tLo, tHi]`, opposite endpoint signs. -/
def checkOneBox (rb : RootBox) : Option EmbBox :=
  if rb.tLo ≤ 0 || rb.tHi ≤ rb.tLo then none
  else match evalBranchDIvW ⟨rb.tLo, rb.tLo⟩ rb.branch rb.wLo,
             evalBranchDIvW ⟨rb.tHi, rb.tHi⟩ rb.branch rb.wHi,
             evalBranchDIvW ⟨rb.tLo, rb.tHi⟩ rb.branch rb.wAll with
  | some (vLo, _), some (vHi, _), some (_, embBox) =>
    if (vLo.hi < 0 && 0 < vHi.lo) || (0 < vLo.lo && vHi.hi < 0) then
      some embBox
    else none
  | _, _, _ => none

-- =========================================================================
-- Individual certified root boxes and enclosures (0 .. 71)
-- =========================================================================

{chr(10).join(box_defs)}

def boxOf (k : Fin 72) : RootBox :=
  match k.val with
{box_match}

def embOf (k : Fin 72) : EmbBox :=
  match k.val with
{emb_match}

theorem boxOf_ok : ∀ k : Fin 72, checkOneBox (boxOf k) = some (embOf k)
{box_ok_cases}

-- =========================================================================
-- Pairwise disjointness across all 2,556 pairs (i < j)
-- =========================================================================

{chr(10).join(row_theorems)}

theorem embOf_disjoint_lt (i j : Fin 72) (h : i.val < j.val) :
    EmbBox.disjoint (embOf i) (embOf j) = true := by
  have hrow : (List.finRange 72).all (fun k => decide (k.val ≤ i.val) || EmbBox.disjoint (embOf i) (embOf k)) = true := by
    match i with
{row_disj_cases}
  have hmem := List.all_eq_true.mp hrow j (List.mem_finRange j)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hmem
  rcases hmem with hle | hd
  · omega
  · exact hd

end SpatialG160
"""

with open(os.path.join(ROOT, "lean", "SpatialG160", "WitnessBoxes.lean"), "w") as f:
    f.write(lean_code)
print("Wrote per-box certified WitnessBoxes.lean successfully!")

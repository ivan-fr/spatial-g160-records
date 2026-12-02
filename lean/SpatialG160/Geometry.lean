import Mathlib.Topology.Order.IntermediateValue
import SpatialG160.DyadicIv

/-!
# Spatial Geometry of $G_{160}$, Exact 3-Sphere Intersection, and $SE(3)$ Normalization

Defines the 8-vertex, 18-edge minimally rigid spatial graph $G_{160}$, our exact Heron-triangle
integer edge-length witness `witnessLen`, direct-isometry normalization ($SE(3)$ fixing the base
triangle $(1, 2, 3)$), the algebraic 3-sphere intersection `intersect3Spheres` with exact
distance specification and continuity, and its sound dyadic-interval lift `i3sDIv`.
-/

namespace SpatialG160

-- =========================================================================
-- 3D real vector operations
-- =========================================================================

def vadd (a b : R3) : R3 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
def vsub (a b : R3) : R3 := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)
def vscale (a : R3) (s : ℝ) : R3 := (a.1 * s, a.2.1 * s, a.2.2 * s)
def vdot (a b : R3) : ℝ := a.1 * b.1 + (a.2.1 * b.2.1 + a.2.2 * b.2.2)
def vcross (a b : R3) : R3 :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1,
   a.2.2 * b.1 - a.1 * b.2.2,
   a.1 * b.2.1 - a.2.1 * b.1)

def distSq (a b : R3) : ℝ := vdot (vsub a b) (vsub a b)

lemma DVec3.mem_add {a b : DVec3} {p q : R3} (hp : a.Mem p) (hq : b.Mem q) :
    (a.add b).Mem (vadd p q) :=
  ⟨DIv.mem_add hp.1 hq.1, DIv.mem_add hp.2.1 hq.2.1, DIv.mem_add hp.2.2 hq.2.2⟩

lemma DVec3.mem_sub {a b : DVec3} {p q : R3} (hp : a.Mem p) (hq : b.Mem q) :
    (a.sub b).Mem (vsub p q) :=
  ⟨DIv.mem_sub hp.1 hq.1, DIv.mem_sub hp.2.1 hq.2.1, DIv.mem_sub hp.2.2 hq.2.2⟩

lemma DVec3.mem_scale {a : DVec3} {s : DIv} {p : R3} {r : ℝ} (hp : a.Mem p) (hr : s.Mem r) :
    (a.scale s).Mem (vscale p r) :=
  ⟨DIv.mem_mul hp.1 hr, DIv.mem_mul hp.2.1 hr, DIv.mem_mul hp.2.2 hr⟩

lemma DVec3.mem_dot {a b : DVec3} {p q : R3} (hp : a.Mem p) (hq : b.Mem q) :
    (a.dot b).Mem (vdot p q) :=
  DIv.mem_add (DIv.mem_mul hp.1 hq.1) (DIv.mem_add (DIv.mem_mul hp.2.1 hq.2.1) (DIv.mem_mul hp.2.2 hq.2.2))

lemma DVec3.mem_cross {a b : DVec3} {p q : R3} (hp : a.Mem p) (hq : b.Mem q) :
    (a.cross b).Mem (vcross p q) :=
  ⟨DIv.mem_sub (DIv.mem_mul hp.2.1 hq.2.2) (DIv.mem_mul hp.2.2 hq.2.1),
   DIv.mem_sub (DIv.mem_mul hp.2.2 hq.1) (DIv.mem_mul hp.1 hq.2.2),
   DIv.mem_sub (DIv.mem_mul hp.1 hq.2.1) (DIv.mem_mul hp.2.1 hq.1)⟩

-- =========================================================================
-- The 8-vertex, 18-edge graph G160 and our exact integer Heron witness
-- =========================================================================

/-- The 18 edges of $G_{160}$ (0-indexed vertices `0..7` corresponding to `1..8`). -/
def G160Edges (e : Fin 18) : Fin 8 × Fin 8 :=
  match e.val with
  | 0  => (0, 1)  -- (1,2)
  | 1  => (0, 2)  -- (1,3)
  | 2  => (1, 2)  -- (2,3)
  | 3  => (1, 6)  -- (2,7)
  | 4  => (2, 6)  -- (3,7)
  | 5  => (0, 3)  -- (1,4)
  | 6  => (2, 3)  -- (3,4)
  | 7  => (3, 6)  -- (4,7)
  | 8  => (0, 4)  -- (1,5)
  | 9  => (3, 4)  -- (4,5)
  | 10 => (4, 6)  -- (5,7)
  | 11 => (0, 5)  -- (1,6)
  | 12 => (1, 5)  -- (2,6)
  | 13 => (4, 5)  -- (5,6)
  | 14 => (1, 7)  -- (2,8)
  | 15 => (5, 7)  -- (6,8)
  | 16 => (6, 7)  -- (7,8)
  | _  => (4, 7)  -- (5,8)

/-- Our exact integer edge-length witness for $G_{160}$ (all lengths ≤ 717). -/
def witnessLen (e : Fin 18) : Nat :=
  match e.val with
  | 0  => 120
  | 1  => 87
  | 2  => 87
  | 3  => 614
  | 4  => 610
  | 5  => 386
  | 6  => 375
  | 7  => 717
  | 8  => 260
  | 9  => 427
  | 10 => 651
  | 11 => 118
  | 12 => 57
  | 13 => 265
  | 14 => 55
  | 15 => 27
  | 16 => 610
  | _  => 260

/-- Exact rational coordinates of the Heron base triangle `(120, 87, 87)`. -/
noncomputable def baseP1 : R3 := ((2520 : ℝ) / 29, (2400 : ℝ) / 29, 0)
def baseP2 : R3 := (0, 0, 0)
def baseP3 : R3 := (0, 87, 0)

/-- An $SE(3)$-normalized real spatial embedding of $G_{160}$ with edge lengths `witnessLen`. -/
def IsNormalizedEmbedding (E : Fin 8 → R3) : Prop :=
  E 0 = baseP1 ∧ E 1 = baseP2 ∧ E 2 = baseP3 ∧
  ∀ e : Fin 18, distSq (E (G160Edges e).1) (E (G160Edges e).2) = ((witnessLen e : ℝ)) ^ 2

/-- Reflection across the `z = 0` plane containing the base triangle `(1, 2, 3)`. -/
def reflectZ (E : Fin 8 → R3) : Fin 8 → R3 :=
  fun i => ((E i).1, (E i).2.1, -(E i).2.2)

lemma distSq_reflectZ (a b : R3) :
    distSq (a.1, a.2.1, -a.2.2) (b.1, b.2.1, -b.2.2) = distSq a b := by
  unfold distSq vdot vsub
  ring

lemma reflectZ_isNormalizedEmbedding {E : Fin 8 → R3} (hE : IsNormalizedEmbedding E) :
    IsNormalizedEmbedding (reflectZ E) := by
  rcases hE with ⟨h0, h1, h2, hedge⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [reflectZ, h0, baseP1]
  · simp [reflectZ, h1, baseP2]
  · simp [reflectZ, h2, baseP3]
  · intro e
    simpa [reflectZ, distSq_reflectZ] using hedge e

/-- Action of a rigid motion `(R, v) ∈ SE(3)` on `ℝ³`. -/
def applySE3 (R : Fin 3 → Fin 3 → ℝ) (v : R3) (p : R3) : R3 :=
  (R 0 0 * p.1 + R 0 1 * p.2.1 + R 0 2 * p.2.2 + v.1,
   R 1 0 * p.1 + R 1 1 * p.2.1 + R 1 2 * p.2.2 + v.2.1,
   R 2 0 * p.1 + R 2 1 * p.2.1 + R 2 2 * p.2.2 + v.2.2)

/-- Rigidity of the base triangle under $SE(3)$: any proper orthogonal transformation
`R ∈ SO(3)` and translation `v ∈ ℝ³` fixing `baseP1, baseP2, baseP3` is the identity. -/
theorem se3_fixing_base_is_id
    (R : Fin 3 → Fin 3 → ℝ) (v : R3)
    (horth : ∀ i j : Fin 3, R 0 i * R 0 j + R 1 i * R 1 j + R 2 i * R 2 j = if i = j then 1 else 0)
    (hdet : R 0 0 * (R 1 1 * R 2 2 - R 1 2 * R 2 1)
          - R 0 1 * (R 1 0 * R 2 2 - R 1 2 * R 2 0)
          + R 0 2 * (R 1 0 * R 2 1 - R 1 1 * R 2 0) = 1)
    (hfix1 : applySE3 R v baseP1 = baseP1)
    (hfix2 : applySE3 R v baseP2 = baseP2)
    (hfix3 : applySE3 R v baseP3 = baseP3) :
    ∀ p : R3, applySE3 R v p = p := by
  have hv : v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2 = 0 := by
    simp only [applySE3, baseP2, mul_zero, add_zero, zero_add, Prod.mk.injEq] at hfix2
    exact hfix2
  have hc1 : R 0 1 = 0 ∧ R 1 1 = 1 ∧ R 2 1 = 0 := by
    simp only [applySE3, baseP3, hv.1, hv.2.1, hv.2.2, mul_zero, add_zero, zero_add, Prod.mk.injEq] at hfix3
    refine ⟨by linarith, by linarith, by linarith⟩
  have hc0 : R 0 0 = 1 ∧ R 1 0 = 0 ∧ R 2 0 = 0 := by
    simp only [applySE3, baseP1, hv.1, hv.2.1, hv.2.2, hc1.1, hc1.2.1, hc1.2.2,
               mul_zero, zero_mul, one_mul, add_zero, Prod.mk.injEq] at hfix1
    refine ⟨by linarith, by linarith, by linarith⟩
  have hc2_0 : R 0 2 = 0 := by
    have h := horth 0 2
    simp only [hc0.1, hc0.2.1, hc0.2.2, one_mul, zero_mul, add_zero] at h
    simpa using h
  have hc2_1 : R 1 2 = 0 := by
    have h := horth 1 2
    simp only [hc1.1, hc1.2.1, hc1.2.2, one_mul, zero_mul, zero_add, add_zero] at h
    simpa using h
  have hc2_2 : R 2 2 = 1 := by
    simp only [hc0.1, hc0.2.1, hc0.2.2, hc1.1, hc1.2.1, hc1.2.2, hc2_0, hc2_1] at hdet
    linarith
  intro p
  simp only [applySE3, hv.1, hv.2.1, hv.2.2, hc0.1, hc0.2.1, hc0.2.2,
             hc1.1, hc1.2.1, hc1.2.2, hc2_0, hc2_1, hc2_2,
             one_mul, zero_mul, add_zero, zero_add]

-- =========================================================================
-- Exact 3-sphere intersection in ℝ and its algebraic specification
-- =========================================================================

/-- Exact closed-form intersection of 3 spheres `(a, √ra2)`, `(b, √rb2)`, `(c, √rc2)` with sign `sgn ∈ {-1, 1}`. -/
noncomputable def intersect3Spheres (a : R3) (ra2 : ℝ) (b : R3) (rb2 : ℝ) (c : R3) (rc2 : ℝ) (sgn : ℝ) : R3 :=
  let u := vsub b a
  let d2 := vdot u u
  let d := Real.sqrt d2
  let ex : R3 := (u.1 / d, u.2.1 / d, u.2.2 / d)
  let w := vsub c a
  let i := vdot ex w
  let v := vsub w (vscale ex i)
  let j2 := vdot v v
  let j := Real.sqrt j2
  let ey : R3 := (v.1 / j, v.2.1 / j, v.2.2 / j)
  let ez := vcross ex ey
  let x := (ra2 - rb2 + d2) / (2 * d)
  let y := (ra2 - rc2 + i * i + j2 - 2 * i * x) / (2 * j)
  let z2 := ra2 - x * x - y * y
  let z := Real.sqrt z2
  vadd (vadd (vadd a (vscale ex x)) (vscale ey y)) (vscale ez (sgn * z))

/-- Intermediate quantities of `intersect3Spheres` for non-degeneracy checks. -/
noncomputable def i3sD2 (a b : R3) : ℝ := vdot (vsub b a) (vsub b a)

noncomputable def i3sJ2 (a b c : R3) : ℝ :=
  let u := vsub b a
  let d := Real.sqrt (vdot u u)
  let ex : R3 := (u.1 / d, u.2.1 / d, u.2.2 / d)
  let w := vsub c a
  let i := vdot ex w
  let v := vsub w (vscale ex i)
  vdot v v

noncomputable def i3sZ2 (a : R3) (ra2 : ℝ) (b : R3) (rb2 : ℝ) (c : R3) (rc2 : ℝ) : ℝ :=
  let u := vsub b a
  let d2 := vdot u u
  let d := Real.sqrt d2
  let ex : R3 := (u.1 / d, u.2.1 / d, u.2.2 / d)
  let w := vsub c a
  let i := vdot ex w
  let v := vsub w (vscale ex i)
  let j2 := vdot v v
  let j := Real.sqrt j2
  let x := (ra2 - rb2 + d2) / (2 * d)
  let y := (ra2 - rc2 + i * i + j2 - 2 * i * x) / (2 * j)
  ra2 - x * x - y * y

/-- Algebraic specification: whenever `d2 > 0`, `j2 > 0`, `z2 ≥ 0`, and `sgn² = 1`,
`intersect3Spheres` lies on all three spheres exactly. -/
theorem intersect3Spheres_spec (a : R3) (ra2 : ℝ) (b : R3) (rb2 : ℝ) (c : R3) (rc2 : ℝ) (sgn : ℝ)
    (hd2 : 0 < i3sD2 a b) (hj2 : 0 < i3sJ2 a b c) (hz2 : 0 ≤ i3sZ2 a ra2 b rb2 c rc2)
    (hsgn : sgn * sgn = 1) :
    let p := intersect3Spheres a ra2 b rb2 c rc2 sgn
    distSq p a = ra2 ∧ distSq p b = rb2 ∧ distSq p c = rc2 := by
  dsimp only [intersect3Spheres, i3sD2, i3sJ2, i3sZ2] at *
  set u := vsub b a
  set d2 := vdot u u
  set d := Real.sqrt d2
  set ex : R3 := (u.1 / d, u.2.1 / d, u.2.2 / d)
  set w := vsub c a
  set i := vdot ex w
  set v := vsub w (vscale ex i)
  set j2 := vdot v v
  set j := Real.sqrt j2
  set ey : R3 := (v.1 / j, v.2.1 / j, v.2.2 / j)
  set ez := vcross ex ey
  set x := (ra2 - rb2 + d2) / (2 * d)
  set y := (ra2 - rc2 + i * i + j2 - 2 * i * x) / (2 * j)
  set z2 := ra2 - x * x - y * y
  set z := Real.sqrt z2
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hd2
  have hj_pos : 0 < j := Real.sqrt_pos.mpr hj2
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hj_ne : j ≠ 0 := ne_of_gt hj_pos
  have hd_sq : d * d = d2 := Real.mul_self_sqrt (le_of_lt hd2)
  have hj_sq : j * j = j2 := Real.mul_self_sqrt (le_of_lt hj2)
  have hz_sq : z * z = z2 := Real.mul_self_sqrt hz2
  -- Orthonormality of (ex, ey, ez)
  have hex_norm : vdot ex ex = 1 := by
    have h1 : vdot ex ex * (d * d) = d2 := by
      dsimp only [ex, d2]; unfold vdot; field_simp
    rw [hd_sq] at h1
    exact (eq_div_iff (ne_of_gt hd2)).mpr h1 |>.trans (div_self (ne_of_gt hd2))
  have hv_ortho : vdot ex v = 0 := by
    have h1 : vdot ex v = vdot ex w - i * vdot ex ex := by
      dsimp only [v]; unfold vdot vsub vscale; ring
    rw [h1, hex_norm, mul_one]; dsimp only [i]; ring
  have hex_ey : vdot ex ey = 0 := by
    have h1 : vdot ex ey * j = vdot ex v := by
      dsimp only [ey]; unfold vdot; field_simp
    rw [hv_ortho] at h1
    exact (mul_eq_zero.mp h1).resolve_right hj_ne
  have hey_norm : vdot ey ey = 1 := by
    have h1 : vdot ey ey * (j * j) = j2 := by
      dsimp only [ey, j2]; unfold vdot; field_simp
    rw [hj_sq] at h1
    exact (eq_div_iff (ne_of_gt hj2)).mpr h1 |>.trans (div_self (ne_of_gt hj2))
  have hex_ez : vdot ex ez = 0 := by
    dsimp only [ez]; unfold vdot vcross; ring
  have hey_ez : vdot ey ez = 0 := by
    dsimp only [ez]; unfold vdot vcross; ring
  have hez_norm : vdot ez ez = 1 := by
    have hlag : vdot ez ez = vdot ex ex * vdot ey ey - vdot ex ey * vdot ex ey := by
      dsimp only [ez]; unfold vdot vcross; ring
    rw [hlag, hex_norm, hey_norm, hex_ey]; ring
  -- Projections of u and w
  have hu_ex : vdot ex u = d := by
    have h1 : vdot ex u * d = d2 := by
      dsimp only [ex, d2]; unfold vdot; field_simp
    rw [← hd_sq] at h1
    exact mul_right_cancel₀ hd_ne h1
  have hu_ey : vdot ey u = 0 := by
    have h1 : vdot ey u = d * vdot ex ey := by
      dsimp only [ex]; unfold vdot; field_simp
    rw [h1, hex_ey, mul_zero]
  have hu_ez : vdot ez u = 0 := by
    have h1 : vdot ez u = d * vdot ex ez := by
      dsimp only [ex]; unfold vdot; field_simp
    rw [h1, hex_ez, mul_zero]
  have hw_ey : vdot ey w = j := by
    have h1 : vdot ey w = vdot ey v + i * vdot ex ey := by
      dsimp only [v]; unfold vdot vsub vscale; ring
    have h2 : vdot ey v * j = j2 := by
      dsimp only [ey, j2]; unfold vdot; field_simp
    rw [← hj_sq] at h2
    have h3 : vdot ey v = j := mul_right_cancel₀ hj_ne h2
    rw [h1, h3, hex_ey]; ring
  have hw_ez : vdot ez w = 0 := by
    have h1 : vdot ez w = vdot ez v + i * vdot ex ez := by
      dsimp only [v]; unfold vdot vsub vscale; ring
    have h2 : vdot ez v = j * vdot ey ez := by
      dsimp only [ey]; unfold vdot; field_simp
    rw [h1, h2, hey_ez, hex_ez]; ring
  have hw_norm : vdot w w = i * i + j2 := by
    have h1 : vdot w w = vdot v v + 2 * i * vdot ex v + i * i * vdot ex ex := by
      dsimp only [v]; unfold vdot vsub vscale; ring
    rw [h1, hv_ortho, hex_norm]; dsimp only [j2]; ring
  -- Expand distances via orthonormal frame
  set off := vadd (vadd (vscale ex x) (vscale ey y)) (vscale ez (sgn * z))
  have hoff_norm : vdot off off = ra2 := by
    have hexp : vdot off off =
        x * x * vdot ex ex + y * y * vdot ey ey + (sgn * z) * (sgn * z) * vdot ez ez +
        2 * x * y * vdot ex ey + 2 * x * (sgn * z) * vdot ex ez + 2 * y * (sgn * z) * vdot ey ez := by
      dsimp only [off]; unfold vdot vadd vscale; ring
    rw [hexp, hex_norm, hey_norm, hez_norm, hex_ey, hex_ez, hey_ez]
    have hsz : (sgn * z) * (sgn * z) = z2 := by
      calc (sgn * z) * (sgn * z) = (sgn * sgn) * (z * z) := by ring
      _ = 1 * z2 := by rw [hsgn, hz_sq]
      _ = z2 := one_mul z2
    rw [hsz]; dsimp only [z2]; ring
  have hp_sub_a : vsub (vadd (vadd (vadd a (vscale ex x)) (vscale ey y)) (vscale ez (sgn * z))) a = off := by
    dsimp only [off]; unfold vsub vadd vscale; ext <;> ring
  refine ⟨?_, ?_, ?_⟩
  · unfold distSq
    rw [hp_sub_a, hoff_norm]
  · have hsub : distSq (vadd (vadd (vadd a (vscale ex x)) (vscale ey y)) (vscale ez (sgn * z))) b =
        vdot off off - 2 * (x * vdot ex u + y * vdot ey u + (sgn * z) * vdot ez u) + vdot u u := by
      dsimp only [off, u]; unfold distSq vdot vsub vadd vscale; ring
    rw [hsub, hoff_norm, hu_ex, hu_ey, hu_ez]
    have h2xd : 2 * x * d = ra2 - rb2 + d2 := by
      have hne : (2 : ℝ) * d ≠ 0 := mul_ne_zero two_ne_zero hd_ne
      calc 2 * x * d = x * (2 * d) := by ring
      _ = (ra2 - rb2 + d2) / (2 * d) * (2 * d) := rfl
      _ = ra2 - rb2 + d2 := div_mul_cancel₀ _ hne
    dsimp only [d2] at h2xd ⊢
    linarith
  · have hsub : distSq (vadd (vadd (vadd a (vscale ex x)) (vscale ey y)) (vscale ez (sgn * z))) c =
        vdot off off - 2 * (x * vdot ex w + y * vdot ey w + (sgn * z) * vdot ez w) + vdot w w := by
      dsimp only [off, w]; unfold distSq vdot vsub vadd vscale; ring
    rw [hsub, hoff_norm, hw_ey, hw_ez, hw_norm]
    have h2yj : 2 * y * j = ra2 - rc2 + i * i + j2 - 2 * i * x := by
      have hne : (2 : ℝ) * j ≠ 0 := mul_ne_zero two_ne_zero hj_ne
      calc 2 * y * j = y * (2 * j) := by ring
      _ = (ra2 - rc2 + i * i + j2 - 2 * i * x) / (2 * j) * (2 * j) := rfl
      _ = ra2 - rc2 + i * i + j2 - 2 * i * x := div_mul_cancel₀ _ hne
    dsimp only [i] at h2yj ⊢
    linarith

/-- Continuity of `intersect3Spheres` on any set `S` where `d2 > 0`, `j2 > 0`. -/
lemma continuousOn_vadd {S : Set ℝ} {f g : ℝ → R3} (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun t => vadd (f t) (g t)) S := by
  have f1 := continuous_fst.comp_continuousOn hf
  have f2 := (continuous_fst.comp continuous_snd).comp_continuousOn hf
  have f3 := (continuous_snd.comp continuous_snd).comp_continuousOn hf
  have g1 := continuous_fst.comp_continuousOn hg
  have g2 := (continuous_fst.comp continuous_snd).comp_continuousOn hg
  have g3 := (continuous_snd.comp continuous_snd).comp_continuousOn hg
  exact (f1.add g1).prodMk ((f2.add g2).prodMk (f3.add g3))

lemma continuousOn_vsub {S : Set ℝ} {f g : ℝ → R3} (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun t => vsub (f t) (g t)) S := by
  have f1 := continuous_fst.comp_continuousOn hf
  have f2 := (continuous_fst.comp continuous_snd).comp_continuousOn hf
  have f3 := (continuous_snd.comp continuous_snd).comp_continuousOn hf
  have g1 := continuous_fst.comp_continuousOn hg
  have g2 := (continuous_fst.comp continuous_snd).comp_continuousOn hg
  have g3 := (continuous_snd.comp continuous_snd).comp_continuousOn hg
  exact (f1.sub g1).prodMk ((f2.sub g2).prodMk (f3.sub g3))

lemma continuousOn_vscale {S : Set ℝ} {f : ℝ → R3} {s : ℝ → ℝ} (hf : ContinuousOn f S) (hs : ContinuousOn s S) :
    ContinuousOn (fun t => vscale (f t) (s t)) S := by
  have f1 := continuous_fst.comp_continuousOn hf
  have f2 := (continuous_fst.comp continuous_snd).comp_continuousOn hf
  have f3 := (continuous_snd.comp continuous_snd).comp_continuousOn hf
  exact (f1.mul hs).prodMk ((f2.mul hs).prodMk (f3.mul hs))

lemma continuousOn_vdot {S : Set ℝ} {f g : ℝ → R3} (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun t => vdot (f t) (g t)) S := by
  have f1 := continuous_fst.comp_continuousOn hf
  have f2 := (continuous_fst.comp continuous_snd).comp_continuousOn hf
  have f3 := (continuous_snd.comp continuous_snd).comp_continuousOn hf
  have g1 := continuous_fst.comp_continuousOn hg
  have g2 := (continuous_fst.comp continuous_snd).comp_continuousOn hg
  have g3 := (continuous_snd.comp continuous_snd).comp_continuousOn hg
  exact (f1.mul g1).add ((f2.mul g2).add (f3.mul g3))

lemma continuousOn_vcross {S : Set ℝ} {f g : ℝ → R3} (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun t => vcross (f t) (g t)) S := by
  have f1 := continuous_fst.comp_continuousOn hf
  have f2 := (continuous_fst.comp continuous_snd).comp_continuousOn hf
  have f3 := (continuous_snd.comp continuous_snd).comp_continuousOn hf
  have g1 := continuous_fst.comp_continuousOn hg
  have g2 := (continuous_fst.comp continuous_snd).comp_continuousOn hg
  have g3 := (continuous_snd.comp continuous_snd).comp_continuousOn hg
  exact ((f2.mul g3).sub (f3.mul g2)).prodMk (((f3.mul g1).sub (f1.mul g3)).prodMk ((f1.mul g2).sub (f2.mul g1)))

lemma continuousOn_vdiv {S : Set ℝ} {f : ℝ → R3} {s : ℝ → ℝ}
    (hf : ContinuousOn f S) (hs : ContinuousOn s S) (hne : ∀ t ∈ S, s t ≠ 0) :
    ContinuousOn (fun t => ((f t).1 / s t, (f t).2.1 / s t, (f t).2.2 / s t)) S := by
  have f1 := continuous_fst.comp_continuousOn hf
  have f2 := (continuous_fst.comp continuous_snd).comp_continuousOn hf
  have f3 := (continuous_snd.comp continuous_snd).comp_continuousOn hf
  exact (f1.div hs hne).prodMk ((f2.div hs hne).prodMk (f3.div hs hne))

lemma intersect3Spheres_continuousOn {S : Set ℝ}
    {a b c : ℝ → R3} (ra2 rb2 rc2 sgn : ℝ)
    (ha : ContinuousOn a S) (hb : ContinuousOn b S) (hc : ContinuousOn c S)
    (hd : ∀ t ∈ S, 0 < i3sD2 (a t) (b t))
    (hj : ∀ t ∈ S, 0 < i3sJ2 (a t) (b t) (c t)) :
    ContinuousOn (fun t => intersect3Spheres (a t) ra2 (b t) rb2 (c t) rc2 sgn) S := by
  let u : ℝ → R3 := fun t => vsub (b t) (a t)
  let d2 : ℝ → ℝ := fun t => vdot (u t) (u t)
  let d : ℝ → ℝ := fun t => Real.sqrt (d2 t)
  let ex : ℝ → R3 := fun t => ((u t).1 / d t, (u t).2.1 / d t, (u t).2.2 / d t)
  let w : ℝ → R3 := fun t => vsub (c t) (a t)
  let i : ℝ → ℝ := fun t => vdot (ex t) (w t)
  let v : ℝ → R3 := fun t => vsub (w t) (vscale (ex t) (i t))
  let j2 : ℝ → ℝ := fun t => vdot (v t) (v t)
  let j : ℝ → ℝ := fun t => Real.sqrt (j2 t)
  let ey : ℝ → R3 := fun t => ((v t).1 / j t, (v t).2.1 / j t, (v t).2.2 / j t)
  let ez : ℝ → R3 := fun t => vcross (ex t) (ey t)
  let x : ℝ → ℝ := fun t => (ra2 - rb2 + d2 t) / (2 * d t)
  let y : ℝ → ℝ := fun t => (ra2 - rc2 + i t * i t + j2 t - 2 * i t * x t) / (2 * j t)
  let z2 : ℝ → ℝ := fun t => ra2 - x t * x t - y t * y t
  let z : ℝ → ℝ := fun t => Real.sqrt (z2 t)
  have hu : ContinuousOn u S := continuousOn_vsub hb ha
  have hd2_c : ContinuousOn d2 S := continuousOn_vdot hu hu
  have hd_c : ContinuousOn d S := Real.continuous_sqrt.comp_continuousOn hd2_c
  have hd_ne : ∀ t ∈ S, d t ≠ 0 := fun t ht => ne_of_gt (Real.sqrt_pos.mpr (hd t ht))
  have hex : ContinuousOn ex S := continuousOn_vdiv hu hd_c hd_ne
  have hw : ContinuousOn w S := continuousOn_vsub hc ha
  have hi : ContinuousOn i S := continuousOn_vdot hex hw
  have hv : ContinuousOn v S := continuousOn_vsub hw (continuousOn_vscale hex hi)
  have hj2_c : ContinuousOn j2 S := continuousOn_vdot hv hv
  have hj_c : ContinuousOn j S := Real.continuous_sqrt.comp_continuousOn hj2_c
  have hj_ne : ∀ t ∈ S, j t ≠ 0 := fun t ht => ne_of_gt (Real.sqrt_pos.mpr (hj t ht))
  have hey : ContinuousOn ey S := continuousOn_vdiv hv hj_c hj_ne
  have hez : ContinuousOn ez S := continuousOn_vcross hex hey
  have hx : ContinuousOn x S :=
    (continuousOn_const.add hd2_c).div (continuousOn_const.mul hd_c) (fun t ht => mul_ne_zero two_ne_zero (hd_ne t ht))
  have hy : ContinuousOn y S :=
    (((continuousOn_const.add (hi.mul hi)).add hj2_c).sub ((continuousOn_const.mul hi).mul hx)).div
      (continuousOn_const.mul hj_c) (fun t ht => mul_ne_zero two_ne_zero (hj_ne t ht))
  have hz2_c : ContinuousOn z2 S := (continuousOn_const.sub (hx.mul hx)).sub (hy.mul hy)
  have hz_c : ContinuousOn z S := Real.continuous_sqrt.comp_continuousOn hz2_c
  exact continuousOn_vadd
    (continuousOn_vadd (continuousOn_vadd ha (continuousOn_vscale hex hx)) (continuousOn_vscale hey hy))
    (continuousOn_vscale hez (continuousOn_const.mul hz_c))

-- =========================================================================
-- Dyadic-interval 3-sphere solver `i3sDIv` and its soundness theorem
-- =========================================================================

def i3sDIv (a : DVec3) (ra2 : DIv) (b : DVec3) (rb2 : DIv) (c : DVec3) (rc2 : DIv) (sgnPos : Bool) : Option DVec3 :=
  let u := b.sub a
  let d2 := u.dot u
  match d2.sqrtPos with
  | none => none
  | some d =>
    match u.x.divPos d, u.y.divPos d, u.z.divPos d with
    | some ex1, some ex2, some ex3 =>
      let ex : DVec3 := ⟨ex1, ex2, ex3⟩
      let w := c.sub a
      let i := ex.dot w
      let v := w.sub (ex.scale i)
      let j2 := v.dot v
      match j2.sqrtPos with
      | none => none
      | some j =>
        match v.x.divPos j, v.y.divPos j, v.z.divPos j with
        | some ey1, some ey2, some ey3 =>
          let ey : DVec3 := ⟨ey1, ey2, ey3⟩
          let ez := ex.cross ey
          let twoD := d.add d
          let twoJ := j.add j
          match ((ra2.sub rb2).add d2).divPos twoD with
          | none => none
          | some x =>
            let yNum := (((ra2.sub rc2).add i.sq).add j2).sub ((i.add i).mul x)
            match yNum.divPos twoJ with
            | none => none
            | some y =>
              let z2 := (ra2.sub x.sq).sub y.sq
              match z2.sqrtPos with
              | none => none
              | some z =>
                let sz := if sgnPos then z else z.neg
                let base := (a.add (ex.scale x)).add (ey.scale y)
                some (base.add (ez.scale sz))
        | _, _, _ => none
    | _, _, _ => none

lemma i3sDIv_sound {a b c out : DVec3} {ra2 rb2 rc2 : DIv} {sgnPos : Bool}
    {pa pb pc : R3} {rra2 rrb2 rrc2 : ℝ}
    (ha : a.Mem pa) (hb : b.Mem pb) (hc : c.Mem pc)
    (hra : ra2.Mem rra2) (hrb : rb2.Mem rrb2) (hrc : rc2.Mem rrc2)
    (heq : i3sDIv a ra2 b rb2 c rc2 sgnPos = some out) :
    0 < i3sD2 pa pb ∧
    0 < i3sJ2 pa pb pc ∧
    0 < i3sZ2 pa rra2 pb rrb2 pc rrc2 ∧
    out.Mem (intersect3Spheres pa rra2 pb rrb2 pc rrc2 (if sgnPos then 1 else -1)) := by
  unfold i3sDIv at heq
  dsimp only at heq
  set uI := b.sub a
  set d2I := uI.dot uI
  have hu : uI.Mem (vsub pb pa) := DVec3.mem_sub hb ha
  have hd2M : d2I.Mem (i3sD2 pa pb) := DVec3.mem_dot hu hu
  cases hd : d2I.sqrtPos with
  | none => simp [hd] at heq
  | some dI =>
    simp only [hd] at heq
    have ⟨hd2_pos, hdM⟩ := DIv.mem_sqrtPos hd2M hd
    cases hx1 : uI.x.divPos dI with
    | none => simp [hx1] at heq
    | some ex1 =>
      cases hx2 : uI.y.divPos dI with
      | none => simp [hx1, hx2] at heq
      | some ex2 =>
        cases hx3 : uI.z.divPos dI with
        | none => simp [hx1, hx2, hx3] at heq
        | some ex3 =>
          simp only [hx1, hx2, hx3] at heq
          have hexM : (DVec3.mk ex1 ex2 ex3).Mem
              ((vsub pb pa).1 / Real.sqrt (i3sD2 pa pb),
               (vsub pb pa).2.1 / Real.sqrt (i3sD2 pa pb),
               (vsub pb pa).2.2 / Real.sqrt (i3sD2 pa pb)) :=
            ⟨(DIv.mem_divPos hu.1 hdM hx1).2,
             (DIv.mem_divPos hu.2.1 hdM hx2).2,
             (DIv.mem_divPos hu.2.2 hdM hx3).2⟩
          set exR : R3 := ((vsub pb pa).1 / Real.sqrt (i3sD2 pa pb),
                           (vsub pb pa).2.1 / Real.sqrt (i3sD2 pa pb),
                           (vsub pb pa).2.2 / Real.sqrt (i3sD2 pa pb))
          set wI := c.sub a
          have hwM : wI.Mem (vsub pc pa) := DVec3.mem_sub hc ha
          set iI := (DVec3.mk ex1 ex2 ex3).dot wI
          have hiM : iI.Mem (vdot exR (vsub pc pa)) := DVec3.mem_dot hexM hwM
          set vI := wI.sub ((DVec3.mk ex1 ex2 ex3).scale iI)
          have hvM : vI.Mem (vsub (vsub pc pa) (vscale exR (vdot exR (vsub pc pa)))) :=
            DVec3.mem_sub hwM (DVec3.mem_scale hexM hiM)
          set j2I := vI.dot vI
          have hj2M : j2I.Mem (i3sJ2 pa pb pc) := DVec3.mem_dot hvM hvM
          cases hj : j2I.sqrtPos with
          | none => simp [hj] at heq
          | some jI =>
            simp only [hj] at heq
            have ⟨hj2_pos, hjM⟩ := DIv.mem_sqrtPos hj2M hj
            cases hy1 : vI.x.divPos jI with
            | none => simp [hy1] at heq
            | some ey1 =>
              cases hy2 : vI.y.divPos jI with
              | none => simp [hy1, hy2] at heq
              | some ey2 =>
                cases hy3 : vI.z.divPos jI with
                | none => simp [hy1, hy2, hy3] at heq
                | some ey3 =>
                  simp only [hy1, hy2, hy3] at heq
                  set vR := vsub (vsub pc pa) (vscale exR (vdot exR (vsub pc pa)))
                  set eyR : R3 := (vR.1 / Real.sqrt (i3sJ2 pa pb pc),
                                   vR.2.1 / Real.sqrt (i3sJ2 pa pb pc),
                                   vR.2.2 / Real.sqrt (i3sJ2 pa pb pc))
                  have heyM : (DVec3.mk ey1 ey2 ey3).Mem eyR :=
                    ⟨(DIv.mem_divPos hvM.1 hjM hy1).2,
                     (DIv.mem_divPos hvM.2.1 hjM hy2).2,
                     (DIv.mem_divPos hvM.2.2 hjM hy3).2⟩
                  have hezM : ((DVec3.mk ex1 ex2 ex3).cross (DVec3.mk ey1 ey2 ey3)).Mem (vcross exR eyR) :=
                    DVec3.mem_cross hexM heyM
                  have h2dM : (dI.add dI).Mem (2 * Real.sqrt (i3sD2 pa pb)) := by
                    simpa [two_mul] using DIv.mem_add hdM hdM
                  have h2jM : (jI.add jI).Mem (2 * Real.sqrt (i3sJ2 pa pb pc)) := by
                    simpa [two_mul] using DIv.mem_add hjM hjM
                  cases hxdiv : ((ra2.sub rb2).add d2I).divPos (dI.add dI) with
                  | none => simp [hxdiv] at heq
                  | some xI =>
                    simp only [hxdiv] at heq
                    set xR := (rra2 - rrb2 + i3sD2 pa pb) / (2 * Real.sqrt (i3sD2 pa pb))
                    have hxM : xI.Mem xR :=
                      (DIv.mem_divPos (DIv.mem_add (DIv.mem_sub hra hrb) hd2M) h2dM hxdiv).2
                    set iR := vdot exR (vsub pc pa)
                    have h2iM : (iI.add iI).Mem (2 * iR) := by
                      simpa [two_mul] using DIv.mem_add hiM hiM
                    set yNumI := (((ra2.sub rc2).add iI.sq).add j2I).sub ((iI.add iI).mul xI)
                    have hyNumM : yNumI.Mem (rra2 - rrc2 + iR * iR + i3sJ2 pa pb pc - 2 * iR * xR) := by
                      have h1 := DIv.mem_sub (DIv.mem_add (DIv.mem_add (DIv.mem_sub hra hrc) (DIv.mem_sq hiM)) hj2M)
                                             (DIv.mem_mul h2iM hxM)
                      simpa [mul_assoc] using h1
                    cases hydiv : yNumI.divPos (jI.add jI) with
                    | none => simp [hydiv] at heq
                    | some yI =>
                      simp only [hydiv] at heq
                      set yR := (rra2 - rrc2 + iR * iR + i3sJ2 pa pb pc - 2 * iR * xR) / (2 * Real.sqrt (i3sJ2 pa pb pc))
                      have hyM : yI.Mem yR := (DIv.mem_divPos hyNumM h2jM hydiv).2
                      set z2I := (ra2.sub xI.sq).sub yI.sq
                      have hz2M : z2I.Mem (i3sZ2 pa rra2 pb rrb2 pc rrc2) :=
                        DIv.mem_sub (DIv.mem_sub hra (DIv.mem_sq hxM)) (DIv.mem_sq hyM)
                      cases hz : z2I.sqrtPos with
                      | none => simp [hz] at heq
                      | some zI =>
                        simp only [hz, Option.some.injEq] at heq
                        subst heq
                        have ⟨hz2_pos, hzM⟩ := DIv.mem_sqrtPos hz2M hz
                        refine ⟨hd2_pos, hj2_pos, hz2_pos, ?_⟩
                        have hszM : (if sgnPos then zI else zI.neg).Mem
                            ((if sgnPos then (1 : ℝ) else -1) * Real.sqrt (i3sZ2 pa rra2 pb rrb2 pc rrc2)) := by
                          cases sgnPos <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
                          · exact DIv.mem_neg hzM
                          · exact hzM
                        exact DVec3.mem_add
                          (DVec3.mem_add (DVec3.mem_add ha (DVec3.mem_scale hexM hxM)) (DVec3.mem_scale heyM hyM))
                          (DVec3.mem_scale hezM hszM)

-- =========================================================================
-- Witness-checked 3-sphere solver `i3sDIvW` (fast kernel reduction, no `Nat.sqrt`)
-- =========================================================================

/-- Precomputed dyadic square-root witnesses `(d, j, z)` for one 3-sphere intersection. -/
structure I3sSqrtW where
  wD : DIv
  wJ : DIv
  wZ : DIv
  deriving DecidableEq, Repr

def i3sDIvW (a : DVec3) (ra2 : DIv) (b : DVec3) (rb2 : DIv) (c : DVec3) (rc2 : DIv)
    (sgnPos : Bool) (sw : I3sSqrtW) : Option DVec3 :=
  let u := b.sub a
  let d2 := u.dot u
  match d2.checkSqrtPos sw.wD with
  | none => none
  | some d =>
    match u.x.divPos d, u.y.divPos d, u.z.divPos d with
    | some ex1, some ex2, some ex3 =>
      let ex : DVec3 := ⟨ex1, ex2, ex3⟩
      let w := c.sub a
      let i := ex.dot w
      let v := w.sub (ex.scale i)
      let j2 := v.dot v
      match j2.checkSqrtPos sw.wJ with
      | none => none
      | some j =>
        match v.x.divPos j, v.y.divPos j, v.z.divPos j with
        | some ey1, some ey2, some ey3 =>
          let ey : DVec3 := ⟨ey1, ey2, ey3⟩
          let ez := ex.cross ey
          let twoD := d.add d
          let twoJ := j.add j
          match ((ra2.sub rb2).add d2).divPos twoD with
          | none => none
          | some x =>
            let yNum := (((ra2.sub rc2).add i.sq).add j2).sub ((i.add i).mul x)
            match yNum.divPos twoJ with
            | none => none
            | some y =>
              let z2 := (ra2.sub x.sq).sub y.sq
              match z2.checkSqrtPos sw.wZ with
              | none => none
              | some z =>
                let sz := if sgnPos then z else z.neg
                let base := (a.add (ex.scale x)).add (ey.scale y)
                some (base.add (ez.scale sz))
        | _, _, _ => none
    | _, _, _ => none

lemma i3sDIvW_sound {a b c out : DVec3} {ra2 rb2 rc2 : DIv} {sgnPos : Bool} {sw : I3sSqrtW}
    {pa pb pc : R3} {rra2 rrb2 rrc2 : ℝ}
    (ha : a.Mem pa) (hb : b.Mem pb) (hc : c.Mem pc)
    (hra : ra2.Mem rra2) (hrb : rb2.Mem rrb2) (hrc : rc2.Mem rrc2)
    (heq : i3sDIvW a ra2 b rb2 c rc2 sgnPos sw = some out) :
    0 < i3sD2 pa pb ∧
    0 < i3sJ2 pa pb pc ∧
    0 < i3sZ2 pa rra2 pb rrb2 pc rrc2 ∧
    out.Mem (intersect3Spheres pa rra2 pb rrb2 pc rrc2 (if sgnPos then 1 else -1)) := by
  unfold i3sDIvW at heq
  dsimp only at heq
  set uI := b.sub a
  set d2I := uI.dot uI
  have hu : uI.Mem (vsub pb pa) := DVec3.mem_sub hb ha
  have hd2M : d2I.Mem (i3sD2 pa pb) := DVec3.mem_dot hu hu
  cases hd : d2I.checkSqrtPos sw.wD with
  | none => simp [hd] at heq
  | some dI =>
    simp only [hd] at heq
    have ⟨hd2_pos, hdM⟩ := DIv.mem_checkSqrtPos hd2M hd
    cases hx1 : uI.x.divPos dI with
    | none => simp [hx1] at heq
    | some ex1 =>
      cases hx2 : uI.y.divPos dI with
      | none => simp [hx1, hx2] at heq
      | some ex2 =>
        cases hx3 : uI.z.divPos dI with
        | none => simp [hx1, hx2, hx3] at heq
        | some ex3 =>
          simp only [hx1, hx2, hx3] at heq
          have hexM : (DVec3.mk ex1 ex2 ex3).Mem
              ((vsub pb pa).1 / Real.sqrt (i3sD2 pa pb),
               (vsub pb pa).2.1 / Real.sqrt (i3sD2 pa pb),
               (vsub pb pa).2.2 / Real.sqrt (i3sD2 pa pb)) :=
            ⟨(DIv.mem_divPos hu.1 hdM hx1).2,
             (DIv.mem_divPos hu.2.1 hdM hx2).2,
             (DIv.mem_divPos hu.2.2 hdM hx3).2⟩
          set exR : R3 := ((vsub pb pa).1 / Real.sqrt (i3sD2 pa pb),
                           (vsub pb pa).2.1 / Real.sqrt (i3sD2 pa pb),
                           (vsub pb pa).2.2 / Real.sqrt (i3sD2 pa pb))
          set wI := c.sub a
          have hwM : wI.Mem (vsub pc pa) := DVec3.mem_sub hc ha
          set iI := (DVec3.mk ex1 ex2 ex3).dot wI
          have hiM : iI.Mem (vdot exR (vsub pc pa)) := DVec3.mem_dot hexM hwM
          set vI := wI.sub ((DVec3.mk ex1 ex2 ex3).scale iI)
          have hvM : vI.Mem (vsub (vsub pc pa) (vscale exR (vdot exR (vsub pc pa)))) :=
            DVec3.mem_sub hwM (DVec3.mem_scale hexM hiM)
          set j2I := vI.dot vI
          have hj2M : j2I.Mem (i3sJ2 pa pb pc) := DVec3.mem_dot hvM hvM
          cases hj : j2I.checkSqrtPos sw.wJ with
          | none => simp [hj] at heq
          | some jI =>
            simp only [hj] at heq
            have ⟨hj2_pos, hjM⟩ := DIv.mem_checkSqrtPos hj2M hj
            cases hy1 : vI.x.divPos jI with
            | none => simp [hy1] at heq
            | some ey1 =>
              cases hy2 : vI.y.divPos jI with
              | none => simp [hy1, hy2] at heq
              | some ey2 =>
                cases hy3 : vI.z.divPos jI with
                | none => simp [hy1, hy2, hy3] at heq
                | some ey3 =>
                  simp only [hy1, hy2, hy3] at heq
                  set vR := vsub (vsub pc pa) (vscale exR (vdot exR (vsub pc pa)))
                  set eyR : R3 := (vR.1 / Real.sqrt (i3sJ2 pa pb pc),
                                   vR.2.1 / Real.sqrt (i3sJ2 pa pb pc),
                                   vR.2.2 / Real.sqrt (i3sJ2 pa pb pc))
                  have heyM : (DVec3.mk ey1 ey2 ey3).Mem eyR :=
                    ⟨(DIv.mem_divPos hvM.1 hjM hy1).2,
                     (DIv.mem_divPos hvM.2.1 hjM hy2).2,
                     (DIv.mem_divPos hvM.2.2 hjM hy3).2⟩
                  have hezM : ((DVec3.mk ex1 ex2 ex3).cross (DVec3.mk ey1 ey2 ey3)).Mem (vcross exR eyR) :=
                    DVec3.mem_cross hexM heyM
                  have h2dM : (dI.add dI).Mem (2 * Real.sqrt (i3sD2 pa pb)) := by
                    simpa [two_mul] using DIv.mem_add hdM hdM
                  have h2jM : (jI.add jI).Mem (2 * Real.sqrt (i3sJ2 pa pb pc)) := by
                    simpa [two_mul] using DIv.mem_add hjM hjM
                  cases hxdiv : ((ra2.sub rb2).add d2I).divPos (dI.add dI) with
                  | none => simp [hxdiv] at heq
                  | some xI =>
                    simp only [hxdiv] at heq
                    set xR := (rra2 - rrb2 + i3sD2 pa pb) / (2 * Real.sqrt (i3sD2 pa pb))
                    have hxM : xI.Mem xR :=
                      (DIv.mem_divPos (DIv.mem_add (DIv.mem_sub hra hrb) hd2M) h2dM hxdiv).2
                    set iR := vdot exR (vsub pc pa)
                    have h2iM : (iI.add iI).Mem (2 * iR) := by
                      simpa [two_mul] using DIv.mem_add hiM hiM
                    set yNumI := (((ra2.sub rc2).add iI.sq).add j2I).sub ((iI.add iI).mul xI)
                    have hyNumM : yNumI.Mem (rra2 - rrc2 + iR * iR + i3sJ2 pa pb pc - 2 * iR * xR) := by
                      have h1 := DIv.mem_sub (DIv.mem_add (DIv.mem_add (DIv.mem_sub hra hrc) (DIv.mem_sq hiM)) hj2M)
                                             (DIv.mem_mul h2iM hxM)
                      simpa [mul_assoc] using h1
                    cases hydiv : yNumI.divPos (jI.add jI) with
                    | none => simp [hydiv] at heq
                    | some yI =>
                      simp only [hydiv] at heq
                      set yR := (rra2 - rrc2 + iR * iR + i3sJ2 pa pb pc - 2 * iR * xR) / (2 * Real.sqrt (i3sJ2 pa pb pc))
                      have hyM : yI.Mem yR := (DIv.mem_divPos hyNumM h2jM hydiv).2
                      set z2I := (ra2.sub xI.sq).sub yI.sq
                      have hz2M : z2I.Mem (i3sZ2 pa rra2 pb rrb2 pc rrc2) :=
                        DIv.mem_sub (DIv.mem_sub hra (DIv.mem_sq hxM)) (DIv.mem_sq hyM)
                      cases hz : z2I.checkSqrtPos sw.wZ with
                      | none => simp [hz] at heq
                      | some zI =>
                        simp only [hz, Option.some.injEq] at heq
                        subst heq
                        have ⟨hz2_pos, hzM⟩ := DIv.mem_checkSqrtPos hz2M hz
                        refine ⟨hd2_pos, hj2_pos, hz2_pos, ?_⟩
                        have hszM : (if sgnPos then zI else zI.neg).Mem
                            ((if sgnPos then (1 : ℝ) else -1) * Real.sqrt (i3sZ2 pa rra2 pb rrb2 pc rrc2)) := by
                          cases sgnPos <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
                          · exact DIv.mem_neg hzM
                          · exact hzM
                        exact DVec3.mem_add
                          (DVec3.mem_add (DVec3.mem_add ha (DVec3.mem_scale hexM hxM)) (DVec3.mem_scale heyM hyM))
                          (DVec3.mem_scale hezM hszM)

end SpatialG160

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import SpatialG160.Embeddings144

/-!
# Exact Infinitesimal Rigidity Framework and Certified Diagonal Dominance

Defines infinitesimal flexes, trivial rigid motions (`ω × p + c`), infinitesimal rigidity,
and surjectivity of the rigidity map (edge independence / minimality) for arbitrary spatial
bar-and-joint frameworks in `ℝ³`.

Provides the exact integer-preconditioned interval matrix checker `checkRigidityBox` and proves
that `checkRigidityBox eb R = true` unconditionally implies that the reduced `15 × 15` rigidity
Jacobian of any normalized $G_{160}$ embedding `E` enclosed in `eb` is bijective (via
Levy–Desplanques strict diagonal dominance and finite-dimensional rank-nullity), hence `E` is
both infinitesimally rigid and minimally rigid (edge-independent).
-/

namespace SpatialG160

-- =========================================================================
-- General spatial infinitesimal rigidity definitions
-- =========================================================================

/-- Edge-length first-order constraint `(p u - p w) · (v u - v w)`. -/
def edgeVel {V : Type*} (p v : V → R3) (e : V × V) : ℝ :=
  vdot (vsub (p e.1) (p e.2)) (vsub (v e.1) (v e.2))

/-- `v` is an infinitesimal flex of the framework `(V, edges, p)` in `ℝ³`. -/
def IsInfinitesimalFlex {V E : Type*} (edges : E → V × V) (p v : V → R3) : Prop :=
  ∀ e : E, edgeVel p v (edges e) = 0

/-- `v` is a trivial infinitesimal rigid motion `v(u) = ω × p(u) + c` in `se(3)`. -/
def IsTrivialFlex {V : Type*} (p v : V → R3) : Prop :=
  ∃ ω c : R3, ∀ u : V, v u = vadd (vcross ω (p u)) c

/-- A spatial framework is infinitesimally rigid iff every infinitesimal flex is trivial. -/
def IsInfinitesimallyRigid {V E : Type*} (edges : E → V × V) (p : V → R3) : Prop :=
  ∀ v : V → R3, IsInfinitesimalFlex edges p v → IsTrivialFlex p v

/-- The rigidity map `v ↦ (e ↦ edgeVel p v (edges e))` is surjective (edges are independent). -/
def RigidityMapSurjective {V E : Type*} (edges : E → V × V) (p : V → R3) : Prop :=
  ∀ δ : E → ℝ, ∃ v : V → R3, ∀ e : E, edgeVel p v (edges e) = δ e

/-- Every trivial infinitesimal rigid motion has zero edge velocities on every pair. -/
lemma edgeVel_trivial {V : Type*} (p : V → R3) (ω c : R3) (u w : V) :
    edgeVel p (fun x => vadd (vcross ω (p x)) c) (u, w) = 0 := by
  unfold edgeVel vdot vsub vadd vcross
  ring

/-- Surjectivity of the rigidity map implies removing any edge creates a non-trivial flex. -/
theorem nonTrivialFlex_without_edge {V E : Type*} [DecidableEq E]
    (edges : E → V × V) (p : V → R3)
    (hsurj : RigidityMapSurjective edges p) (e0 : E) :
    ∃ v : V → R3, (∀ e : E, e ≠ e0 → edgeVel p v (edges e) = 0) ∧ ¬ IsTrivialFlex p v := by
  obtain ⟨v, hv⟩ := hsurj (fun e => if e = e0 then 1 else 0)
  refine ⟨v, ?_, ?_⟩
  · intro e hne
    simpa [hne] using hv e
  · rintro ⟨ω, c, htriv⟩
    have hv_eq : v = fun x => vadd (vcross ω (p x)) c := funext htriv
    have h1 : edgeVel p v (edges e0) = 1 := by simpa using hv e0
    have h0 : edgeVel p v (edges e0) = 0 := by
      rw [hv_eq]
      exact edgeVel_trivial p ω c (edges e0).1 (edges e0).2
    linarith

-- =========================================================================
-- Exact Heron base triangle `(baseP1, baseP2, baseP3)` rigidity & surjectivity
-- =========================================================================

/-- Any infinitesimal flex on the base triangle `(baseP1, baseP2, baseP3)` extends uniquely
to a trivial infinitesimal rigid motion `(ω, c) ∈ se(3)`. -/
lemma base_triangle_trivial_flex (v0 v1 v2 : R3)
    (h01 : vdot (vsub baseP1 baseP2) (vsub v0 v1) = 0)
    (h02 : vdot (vsub baseP1 baseP3) (vsub v0 v2) = 0)
    (h12 : vdot (vsub baseP2 baseP3) (vsub v1 v2) = 0) :
    ∃ ω c : R3,
      v0 = vadd (vcross ω baseP1) c ∧
      v1 = vadd (vcross ω baseP2) c ∧
      v2 = vadd (vcross ω baseP3) c := by
  simp only [vdot, vsub, baseP1, baseP2, baseP3] at h01 h02 h12
  let ω1 : ℝ := (v2.2.2 - v1.2.2) / 87
  let ω3 : ℝ := -(v2.1 - v1.1) / 87
  let ω2 : ℝ := (2400 * ω1 - 29 * (v0.2.2 - v1.2.2)) / 2520
  refine ⟨(ω1, ω2, ω3), v1, ?_, ?_, ?_⟩
  · simp only [vadd, vcross, baseP1, Prod.mk.injEq]
    dsimp only [ω1, ω2, ω3]
    ext <;> linarith
  · simp only [vadd, vcross, baseP2, mul_zero, sub_self, zero_add]
  · simp only [vadd, vcross, baseP3, Prod.mk.injEq]
    dsimp only [ω1, ω2, ω3]
    ext <;> linarith

/-- The 3 base-triangle edge constraints are linearly independent (surjective onto `ℝ³`). -/
lemma base_triangle_surjective (d0 d1 d2 : ℝ) :
    ∃ v0 v1 v2 : R3,
      vdot (vsub baseP1 baseP2) (vsub v0 v1) = d0 ∧
      vdot (vsub baseP1 baseP3) (vsub v0 v2) = d1 ∧
      vdot (vsub baseP2 baseP3) (vsub v1 v2) = d2 := by
  let v1 : R3 := (0, 0, 0)
  let v2 : R3 := (0, d2 / 87, 0)
  let vy0 : ℝ := (d0 - d1 - (2400 / 29 - 87) * (d2 / 87)) / 87
  let vx0 : ℝ := (d0 - (2400 / 29) * vy0) / (2520 / 29)
  let v0 : R3 := (vx0, vy0, 0)
  refine ⟨v0, v1, v2, ?_, ?_, ?_⟩
  · unfold vdot vsub baseP1 baseP2; dsimp only [v0, v1, vx0, vy0]; ring
  · unfold vdot vsub baseP1 baseP3; dsimp only [v0, v2, vx0, vy0]; ring
  · unfold vdot vsub baseP2 baseP3; dsimp only [v1, v2]; ring

-- =========================================================================
-- Interval linear-algebra primitives (`scaleInt`, `absLo`, `absHi`)
-- =========================================================================

/-- Exact integer scaling of a dyadic interval (no division, no rounding). -/
def DIv.scaleInt (a : DIv) (c : Int) : DIv :=
  if 0 ≤ c then ⟨c * a.lo, c * a.hi⟩ else ⟨c * a.hi, c * a.lo⟩

lemma DIv.mem_scaleInt {a : DIv} {x : ℝ} (hx : a.Mem x) (c : Int) :
    (a.scaleInt c).Mem ((c : ℝ) * x) := by
  unfold DIv.Mem DIv.scaleInt at *
  split_ifs with hc
  · have hcR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    simp only [Int.cast_mul]
    constructor <;> nlinarith [hx.1, hx.2]
  · have hcR : (c : ℝ) ≤ (0 : ℝ) := by
      have : c ≤ 0 := by omega
      exact_mod_cast this
    simp only [Int.cast_mul]
    constructor <;> nlinarith [hx.1, hx.2]

/-- Exact integer lower bound on `|x| * 2^80` for `x ∈ a`. -/
def DIv.absLo (a : DIv) : Int :=
  if 0 < a.lo then a.lo else if a.hi < 0 then -a.hi else 0

/-- Exact integer upper bound on `|x| * 2^80` for `x ∈ a`. -/
def DIv.absHi (a : DIv) : Int :=
  max (max a.lo (-a.lo)) (max a.hi (-a.hi))

lemma DIv.absLo_le {a : DIv} {x : ℝ} (hx : a.Mem x) :
    (a.absLo : ℝ) ≤ |x| * SCALE_R := by
  unfold DIv.absLo
  have hS := scale_r_pos
  have hmul : |x| * SCALE_R = |x * SCALE_R| := by
    rw [abs_mul, abs_of_pos hS]
  rw [hmul]
  split_ifs with h1 h2
  · have h1R : (0 : ℝ) < (a.lo : ℝ) := Int.cast_pos.mpr h1
    rw [abs_of_pos (lt_of_lt_of_le h1R hx.1)]
    exact hx.1
  · have h2R : (a.hi : ℝ) < (0 : ℝ) := Int.cast_lt_zero.mpr h2
    rw [abs_of_neg (lt_of_le_of_lt hx.2 h2R)]
    simp only [Int.cast_neg]
    linarith [hx.2]
  · simp only [Int.cast_zero]
    exact abs_nonneg _

lemma DIv.le_absHi {a : DIv} {x : ℝ} (hx : a.Mem x) :
    |x| * SCALE_R ≤ (a.absHi : ℝ) := by
  unfold DIv.absHi
  have hS := scale_r_pos
  have hmul : |x| * SCALE_R = |x * SCALE_R| := by
    rw [abs_mul, abs_of_pos hS]
  rw [hmul]
  have h1 : (a.lo : ℝ) ≤ (max (max a.lo (-a.lo)) (max a.hi (-a.hi)) : Int) := by
    exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : (-(a.lo : ℝ)) ≤ (max (max a.lo (-a.lo)) (max a.hi (-a.hi)) : Int) := by
    have : (-a.lo : Int) ≤ max (max a.lo (-a.lo)) (max a.hi (-a.hi)) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    exact_mod_cast this
  have h3 : (a.hi : ℝ) ≤ (max (max a.lo (-a.lo)) (max a.hi (-a.hi)) : Int) := by
    exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
  have h4 : (-(a.hi : ℝ)) ≤ (max (max a.lo (-a.lo)) (max a.hi (-a.hi)) : Int) := by
    have : (-a.hi : Int) ≤ max (max a.lo (-a.lo)) (max a.hi (-a.hi)) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    exact_mod_cast this
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2]

-- =========================================================================
-- Levy–Desplanques strict diagonal dominance ⇒ injectivity ⇒ bijectivity
-- =========================================================================

theorem injective_of_strictDiagDom {n : Nat} [NeZero n]
    (M : Fin n → Fin n → ℝ)
    (hdom : ∀ i : Fin n, (∑ j ∈ Finset.univ.erase i, |M i j|) < |M i i|)
    {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, (∑ j : Fin n, M i j * x j) = 0) :
    x = 0 := by
  by_contra hne
  have hex : ∃ i : Fin n, x i ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hne (funext hall)
  obtain ⟨i0, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun i => |x i|) Finset.univ_nonempty
  have hxi0_pos : 0 < |x i0| := by
    rcases hex with ⟨j, hj⟩
    exact lt_of_lt_of_le (abs_pos.mpr hj) (hmax j (Finset.mem_univ j))
  have hrow := hx i0
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hrow
  have heq : M i0 i0 * x i0 = -(∑ j ∈ Finset.univ.erase i0, M i0 j * x j) := by linarith
  have habs : |M i0 i0| * |x i0| = |∑ j ∈ Finset.univ.erase i0, M i0 j * x j| := by
    rw [← abs_mul, heq, abs_neg]
  have htri : |∑ j ∈ Finset.univ.erase i0, M i0 j * x j| ≤
      ∑ j ∈ Finset.univ.erase i0, |M i0 j| * |x j| := by
    calc |∑ j ∈ Finset.univ.erase i0, M i0 j * x j|
        ≤ ∑ j ∈ Finset.univ.erase i0, |M i0 j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.univ.erase i0, |M i0 j| * |x j| := by
          apply Finset.sum_congr rfl; intro j _; exact abs_mul _ _
  have hbound : ∑ j ∈ Finset.univ.erase i0, |M i0 j| * |x j| ≤
      (∑ j ∈ Finset.univ.erase i0, |M i0 j|) * |x i0| := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left (hmax j (Finset.mem_univ j)) (abs_nonneg _)
  have hlt : (∑ j ∈ Finset.univ.erase i0, |M i0 j|) * |x i0| < |M i0 i0| * |x i0| :=
    mul_lt_mul_of_pos_right (hdom i0) hxi0_pos
  linarith

-- =========================================================================
-- Reduced 15 × 15 rigidity matrix of G160 (both exact ℝ and interval `DIv`)
-- =========================================================================

def r3Coord (p : R3) (c : Nat) : ℝ :=
  match c with
  | 0 => p.1
  | 1 => p.2.1
  | _ => p.2.2

def dvec3Coord (v : DVec3) (c : Nat) : DIv :=
  match c with
  | 0 => v.x
  | 1 => v.y
  | _ => v.z

lemma dvec3Coord_mem {v : DVec3} {p : R3} (h : v.Mem p) (c : Nat) :
    (dvec3Coord v c).Mem (r3Coord p c) := by
  cases c with
  | zero => exact h.1
  | succ c =>
    cases c with
    | zero => exact h.2.1
    | succ _ => exact h.2.2

def embPointDIv (eb : EmbBox) (v : Fin 8) : DVec3 :=
  match v.val with
  | 0 => p1DIv
  | 1 => p2DIv
  | 2 => p3DIv
  | 3 => eb.p4
  | 4 => eb.p5
  | 5 => eb.p6
  | 6 => eb.p7
  | _ => eb.p8

lemma embPointDIv_mem {eb : EmbBox} {E : Fin 8 → R3}
    (hnorm : IsNormalizedEmbedding E) (heb : eb.Mem E) (v : Fin 8) :
    (embPointDIv eb v).Mem (E v) := by
  rcases hnorm with ⟨h0, h1, h2, _⟩
  fin_cases v
  · change p1DIv.Mem (E 0); rw [h0]
    exact ⟨by simpa [p1DIv, baseP1] using DIv.mem_ofFrac 2520 29 (by decide),
           by simpa [p1DIv, baseP1] using DIv.mem_ofFrac 2400 29 (by decide),
           by simpa [p1DIv, baseP1] using DIv.mem_ofInt 0⟩
  · change p2DIv.Mem (E 1); rw [h1]
    exact ⟨by simpa [p2DIv, baseP2] using DIv.mem_ofInt 0,
           by simpa [p2DIv, baseP2] using DIv.mem_ofInt 0,
           by simpa [p2DIv, baseP2] using DIv.mem_ofInt 0⟩
  · change p3DIv.Mem (E 2); rw [h2]
    exact ⟨by simpa [p3DIv, baseP3] using DIv.mem_ofInt 0,
           by simpa [p3DIv, baseP3] using DIv.mem_ofInt 87,
           by simpa [p3DIv, baseP3] using DIv.mem_ofInt 0⟩
  · exact heb.1
  · exact heb.2.1
  · exact heb.2.2.1
  · exact heb.2.2.2.1
  · exact heb.2.2.2.2

/-- Exact entry `(r, j)` of the reduced `15 × 15` rigidity matrix of $G_{160}$ at `E`. -/
def rigMat (E : Fin 8 → R3) (r j : Fin 15) : ℝ :=
  let e := G160Edges ⟨r.val + 3, by omega⟩
  let vCol : Nat := j.val / 3 + 3
  let c : Nat := j.val % 3
  let diff := r3Coord (E e.1) c - r3Coord (E e.2) c
  if e.1.val = vCol then diff
  else if e.2.val = vCol then -diff
  else 0

/-- Interval entry `(r, j)` enclosing `rigMat E r j`. -/
def rigMatDIv (eb : EmbBox) (r j : Fin 15) : DIv :=
  let e := G160Edges ⟨r.val + 3, by omega⟩
  let vCol : Nat := j.val / 3 + 3
  let c : Nat := j.val % 3
  if e.1.val == vCol then
    (dvec3Coord (embPointDIv eb e.1) c).sub (dvec3Coord (embPointDIv eb e.2) c)
  else if e.2.val == vCol then
    ((dvec3Coord (embPointDIv eb e.1) c).sub (dvec3Coord (embPointDIv eb e.2) c)).neg
  else
    ⟨0, 0⟩

lemma rigMatDIv_mem {eb : EmbBox} {E : Fin 8 → R3}
    (hnorm : IsNormalizedEmbedding E) (heb : eb.Mem E) (r j : Fin 15) :
    (rigMatDIv eb r j).Mem (rigMat E r j) := by
  unfold rigMatDIv rigMat
  dsimp only
  set e := G160Edges ⟨r.val + 3, by omega⟩
  set vCol := j.val / 3 + 3
  set c := j.val % 3
  have hdiff : ((dvec3Coord (embPointDIv eb e.1) c).sub (dvec3Coord (embPointDIv eb e.2) c)).Mem
      (r3Coord (E e.1) c - r3Coord (E e.2) c) :=
    DIv.mem_sub (dvec3Coord_mem (embPointDIv_mem hnorm heb e.1) c)
                (dvec3Coord_mem (embPointDIv_mem hnorm heb e.2) c)
  by_cases h1 : e.1.val = vCol
  · simp only [h1, beq_self_eq_true, ↓reduceIte]
    exact hdiff
  · have h1b : (e.1.val == vCol) = false := beq_false_of_ne h1
    by_cases h2 : e.2.val = vCol
    · simp only [h1, h1b, h2, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      exact DIv.mem_neg hdiff
    · have h2b : (e.2.val == vCol) = false := beq_false_of_ne h2
      simp only [h1, h1b, h2, h2b, Bool.false_eq_true, ↓reduceIte]
      unfold DIv.Mem; simp

/-- Pack velocity field `v : Fin 8 → R3` on free vertices `3..7` into `Fin 15 → ℝ`. -/
def packFreeVel (v : Fin 8 → R3) (j : Fin 15) : ℝ :=
  r3Coord (v ⟨j.val / 3 + 3, by omega⟩) (j.val % 3)

/-- Unpack `x : Fin 15 → ℝ` into a velocity field vanishing on the base triangle `0..2`. -/
def unpackFreeVel (x : Fin 15 → ℝ) (u : Fin 8) : R3 :=
  match u.val with
  | 0 => (0, 0, 0)
  | 1 => (0, 0, 0)
  | 2 => (0, 0, 0)
  | 3 => (x 0, x 1, x 2)
  | 4 => (x 3, x 4, x 5)
  | 5 => (x 6, x 7, x 8)
  | 6 => (x 9, x 10, x 11)
  | _ => (x 12, x 13, x 14)

lemma pack_unpack (x : Fin 15 → ℝ) : packFreeVel (unpackFreeVel x) = x := by
  funext j
  fin_cases j <;> rfl

private lemma sum_fin15_eq_5x3 (f : Fin 15 → ℝ) :
    (∑ j : Fin 15, f j) =
      (f 0 + f 1 + f 2) + (f 3 + f 4 + f 5) + (f 6 + f 7 + f 8) +
      (f 9 + f 10 + f 11) + (f 12 + f 13 + f 14) := by
  have h15 : (Finset.univ : Finset (Fin 15)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} := by decide
  rw [h15]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ring

private lemma vtx_block_sum (E v : Fin 8 → R3) (r : Fin 15) (w : Fin 8) (hw : 3 ≤ w.val) :
    let e := G160Edges ⟨r.val + 3, by omega⟩
    let j0 : Fin 15 := ⟨3 * (w.val - 3), by omega⟩
    let j1 : Fin 15 := ⟨3 * (w.val - 3) + 1, by omega⟩
    let j2 : Fin 15 := ⟨3 * (w.val - 3) + 2, by omega⟩
    rigMat E r j0 * packFreeVel v j0 + rigMat E r j1 * packFreeVel v j1 + rigMat E r j2 * packFreeVel v j2 =
      if e.1 = w then vdot (vsub (E e.1) (E e.2)) (v w)
      else if e.2 = w then -vdot (vsub (E e.1) (E e.2)) (v w)
      else 0 := by
  dsimp only
  have hdiv0 : 3 * (w.val - 3) / 3 + 3 = w.val := by omega
  have hdiv1 : (3 * (w.val - 3) + 1) / 3 + 3 = w.val := by omega
  have hdiv2 : (3 * (w.val - 3) + 2) / 3 + 3 = w.val := by omega
  have hmod0 : 3 * (w.val - 3) % 3 = 0 := by omega
  have hmod1 : (3 * (w.val - 3) + 1) % 3 = 1 := by omega
  have hmod2 : (3 * (w.val - 3) + 2) % 3 = 2 := by omega
  have hfin : (⟨w.val, w.isLt⟩ : Fin 8) = w := rfl
  unfold rigMat packFreeVel
  simp only [hdiv0, hdiv1, hdiv2, hmod0, hmod1, hmod2, hfin, r3Coord]
  by_cases h1 : (G160Edges ⟨r.val + 3, by omega⟩).1 = w
  · have h1v : (G160Edges ⟨r.val + 3, by omega⟩).1.val = w.val := congrArg Fin.val h1
    simp only [h1, h1v, ↓reduceIte, vdot, vsub]; ring
  · have h1v : (G160Edges ⟨r.val + 3, by omega⟩).1.val ≠ w.val := fun h => h1 (Fin.ext h)
    by_cases h2 : (G160Edges ⟨r.val + 3, by omega⟩).2 = w
    · have h2v : (G160Edges ⟨r.val + 3, by omega⟩).2.val = w.val := congrArg Fin.val h2
      simp only [h1, h1v, h2, h2v, ↓reduceIte, vdot, vsub]; ring
    · have h2v : (G160Edges ⟨r.val + 3, by omega⟩).2.val ≠ w.val := fun h => h2 (Fin.ext h)
      simp only [h1, h1v, h2, h2v, ↓reduceIte]; ring

private lemma g160_edges_ne (r : Fin 15) :
    (G160Edges ⟨r.val + 3, by omega⟩).1 ≠ (G160Edges ⟨r.val + 3, by omega⟩).2 := by
  fin_cases r <;> decide

/-- For any velocity field vanishing on `{0, 1, 2}`, the matrix-vector product `rigMat E * packFreeVel v`
equals the 15 non-base edge velocities. -/
lemma rigMat_mul_packFreeVel (E v : Fin 8 → R3)
    (hv0 : v 0 = (0, 0, 0)) (hv1 : v 1 = (0, 0, 0)) (hv2 : v 2 = (0, 0, 0)) (r : Fin 15) :
    (∑ j : Fin 15, rigMat E r j * packFreeVel v j) =
      edgeVel E v (G160Edges ⟨r.val + 3, by omega⟩) := by
  rw [sum_fin15_eq_5x3]
  have b3 : rigMat E r 0 * packFreeVel v 0 + rigMat E r 1 * packFreeVel v 1 + rigMat E r 2 * packFreeVel v 2 =
      if (G160Edges ⟨r.val + 3, by omega⟩).1 = 3 then vdot (vsub (E (G160Edges ⟨r.val + 3, by omega⟩).1) (E (G160Edges ⟨r.val + 3, by omega⟩).2)) (v 3)
      else if (G160Edges ⟨r.val + 3, by omega⟩).2 = 3 then -vdot (vsub (E (G160Edges ⟨r.val + 3, by omega⟩).1) (E (G160Edges ⟨r.val + 3, by omega⟩).2)) (v 3)
      else 0 := vtx_block_sum E v r 3 (by decide)
  have b4 : rigMat E r 3 * packFreeVel v 3 + rigMat E r 4 * packFreeVel v 4 + rigMat E r 5 * packFreeVel v 5 =
      if (G160Edges ⟨r.val + 3, by omega⟩).1 = 4 then vdot (vsub (E (G160Edges ⟨r.val + 3, by omega⟩).1) (E (G160Edges ⟨r.val + 3, by omega⟩).2)) (v 4)
      else if (G160Edges ⟨r.val + 3, by omega⟩).2 = 4 then -vdot (vsub (E (G160Edges ⟨r.val + 3, by omega⟩).1) (E (G160Edges ⟨r.val + 3, by omega⟩).2)) (v 4)
      else 0 := vtx_block_sum E v r 4 (by decide)
  have b5 : rigMat E r 6 * packFreeVel v 6 + rigMat E r 7 * packFreeVel v 7 + rigMat E r 8 * packFreeVel v 8 =
      if (G160Edges ⟨r.val + 3, by omega⟩).1 = 5 then vdot (vsub (E (G160Edges ⟨r.val + 3, by omega⟩).1) (E (G160Edges ⟨r.val + 3, by omega⟩).2)) (v 5)
      else if (G160Edges ⟨r.val + 3, by omega⟩).2 = 5 then -vdot (vsub (E (G160Edges ⟨r.val + 3, by omega⟩).1) (E (G160Edges ⟨r.val + 3, by omega⟩).2)) (v 5)
      else 0 := vtx_block_sum E v r 5 (by decide)
  have b6 : rigMat E r 9 * packFreeVel v 9 + rigMat E r 10 * packFreeVel v 10 + rigMat E r 11 * packFreeVel v 11 =
      if (G160Edges ⟨r.val + 3, by omega⟩).1 = 6 then vdot (vsub (E (G160Edges ⟨r.val + 3, by omega⟩).1) (E (G160Edges ⟨r.val + 3, by omega⟩).2)) (v 6)
      else if (G160Edges ⟨r.val + 3, by omega⟩).2 = 6 then -vdot (vsub (E (G160Edges ⟨r.val + 3, by omega⟩).1) (E (G160Edges ⟨r.val + 3, by omega⟩).2)) (v 6)
      else 0 := vtx_block_sum E v r 6 (by decide)
  have b7 : rigMat E r 12 * packFreeVel v 12 + rigMat E r 13 * packFreeVel v 13 + rigMat E r 14 * packFreeVel v 14 =
      if (G160Edges ⟨r.val + 3, by omega⟩).1 = 7 then vdot (vsub (E (G160Edges ⟨r.val + 3, by omega⟩).1) (E (G160Edges ⟨r.val + 3, by omega⟩).2)) (v 7)
      else if (G160Edges ⟨r.val + 3, by omega⟩).2 = 7 then -vdot (vsub (E (G160Edges ⟨r.val + 3, by omega⟩).1) (E (G160Edges ⟨r.val + 3, by omega⟩).2)) (v 7)
      else 0 := vtx_block_sum E v r 7 (by decide)
  rw [b3, b4, b5, b6, b7]
  set e := G160Edges ⟨r.val + 3, by omega⟩
  have hne : e.1 ≠ e.2 := g160_edges_ne r
  have h1 : ∀ u : Fin 8,
      (if u = 3 then vdot (vsub (E e.1) (E e.2)) (v 3) else 0) +
      (if u = 4 then vdot (vsub (E e.1) (E e.2)) (v 4) else 0) +
      (if u = 5 then vdot (vsub (E e.1) (E e.2)) (v 5) else 0) +
      (if u = 6 then vdot (vsub (E e.1) (E e.2)) (v 6) else 0) +
      (if u = 7 then vdot (vsub (E e.1) (E e.2)) (v 7) else 0) =
      vdot (vsub (E e.1) (E e.2)) (v u) := by
    intro u; fin_cases u <;> simp [hv0, hv1, hv2, vdot]
  have h2 : ∀ w : Fin 8,
      (if w = 3 then -vdot (vsub (E e.1) (E e.2)) (v 3) else 0) +
      (if w = 4 then -vdot (vsub (E e.1) (E e.2)) (v 4) else 0) +
      (if w = 5 then -vdot (vsub (E e.1) (E e.2)) (v 5) else 0) +
      (if w = 6 then -vdot (vsub (E e.1) (E e.2)) (v 6) else 0) +
      (if w = 7 then -vdot (vsub (E e.1) (E e.2)) (v 7) else 0) =
      -vdot (vsub (E e.1) (E e.2)) (v w) := by
    intro w; fin_cases w <;> simp [hv0, hv1, hv2, vdot]
  have h1e := h1 e.1
  have h2e := h2 e.2
  have hsplit : ∀ w : Fin 8,
      (if e.1 = w then vdot (vsub (E e.1) (E e.2)) (v w)
       else if e.2 = w then -vdot (vsub (E e.1) (E e.2)) (v w) else 0) =
      (if e.1 = w then vdot (vsub (E e.1) (E e.2)) (v w) else 0) +
      (if e.2 = w then -vdot (vsub (E e.1) (E e.2)) (v w) else 0) := by
    intro w
    by_cases hw1 : e.1 = w
    · have hw2 : e.2 ≠ w := fun h => hne (hw1.trans h.symm)
      simp [hw1, hw2]
    · simp [hw1]
  rw [hsplit 3, hsplit 4, hsplit 5, hsplit 6, hsplit 7]
  have hedge : edgeVel E v e = vdot (vsub (E e.1) (E e.2)) (v e.1) - vdot (vsub (E e.1) (E e.2)) (v e.2) := by
    unfold edgeVel vdot vsub; ring
  linarith

-- =========================================================================
-- Fast kernel-decidable diagonal dominance certificate checker
-- =========================================================================

/-- Sparse-skipping exact integer-interval dot product over `List Int` and `List DIv`. -/
def dotIntDIv : List Int → List DIv → DIv
  | c :: cs, a :: as =>
    let rest := dotIntDIv cs as
    if a.lo == 0 && a.hi == 0 then rest
    else rest.add (a.scaleInt c)
  | _, _ => ⟨0, 0⟩

def dotIntReal : List Int → List ℝ → ℝ
  | c :: cs, x :: xs => (c : ℝ) * x + dotIntReal cs xs
  | _, _ => 0

lemma dotIntDIv_mem : ∀ (cs : List Int) (as : List DIv) (xs : List ℝ),
    cs.length = as.length → as.length = xs.length →
    (∀ (k : Nat) (h1 : k < as.length) (h2 : k < xs.length), (as[k]'h1).Mem (xs[k]'h2)) →
    (dotIntDIv cs as).Mem (dotIntReal cs xs)
  | [], [], [], _, _, _ => by unfold dotIntDIv dotIntReal DIv.Mem; simp
  | c :: cs, a :: as, x :: xs, hlen1, hlen2, hmem => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen1 hlen2
    have ha : a.Mem x := hmem 0 (by simp) (by simp)
    have htail : (dotIntDIv cs as).Mem (dotIntReal cs xs) :=
      dotIntDIv_mem cs as xs hlen1 hlen2 (fun k hk1 hk2 =>
        hmem (k + 1) (Nat.succ_lt_succ hk1) (Nat.succ_lt_succ hk2))
    simp only [dotIntDIv, dotIntReal]
    split_ifs with hzero
    · simp only [Bool.and_eq_true, beq_iff_eq] at hzero
      have hx0 : x = 0 := by
        unfold DIv.Mem at ha
        rw [hzero.1, hzero.2] at ha
        simp only [Int.cast_zero] at ha
        have hS := scale_r_pos
        nlinarith [ha.1, ha.2]
      simpa [hx0] using htail
    · have hadd := DIv.mem_add htail (DIv.mem_scaleInt ha c)
      rwa [add_comm] at hadd
  | _ :: _, [], _, h1, _, _ => by simp at h1
  | [], _ :: _, _, h1, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, h2, _ => by simp at h2

/-- Precompute the 15 columns of `rigMatDIv eb` as `List (List DIv)`. -/
def embCols (eb : EmbBox) : List (List DIv) :=
  (List.finRange 15).map fun j => (List.finRange 15).map fun r => rigMatDIv eb r j

/-- Check row `i` diagonal dominance in one pass over the 15 columns. -/
def checkRowDomAux (i j : Nat) (rRow : List Int) : List (List DIv) → Int → Int → Bool
  | [], diagLo, offSum => decide (offSum < diagLo)
  | col :: cols, diagLo, offSum =>
    let entry := dotIntDIv rRow col
    if j == i then
      checkRowDomAux i (j + 1) rRow cols entry.absLo offSum
    else
      checkRowDomAux i (j + 1) rRow cols diagLo (offSum + entry.absHi)

def checkRigidityRows (i : Nat) (cols : List (List DIv)) : List (List Int) → Bool
  | [] => decide (i == 15)
  | rRow :: rows =>
    decide (rRow.length == 15) &&
    checkRowDomAux i 0 rRow cols 0 0 &&
    checkRigidityRows (i + 1) cols rows

/-- Single boolean certificate verifying strict diagonal dominance of `R * rigMat(E)`. -/
def checkRigidityBox (eb : EmbBox) (R : List (List Int)) : Bool :=
  checkRigidityRows 0 (embCols eb) R

-- =========================================================================
-- Soundness of `checkRigidityBox`: `true` ⇒ bijective `rigMat E`
-- =========================================================================

private lemma list_sum_finRange_eq (f : Fin 15 → ℝ) :
    ((List.finRange 15).map f).sum = ∑ k : Fin 15, f k := by
  have hnd : (List.finRange 15).Nodup := List.nodup_finRange 15
  rw [← List.sum_toFinset _ hnd]
  have hfin : (List.finRange 15).toFinset = Finset.univ := by
    ext x; simp [List.mem_finRange]
  rw [hfin]

private lemma dotIntReal_eq_sum : ∀ (cs : List Int) (xs : List ℝ),
    cs.length = xs.length →
    dotIntReal cs xs = (List.zipWith (fun (c : Int) (x : ℝ) => (c : ℝ) * x) cs xs).sum
  | [], [], _ => rfl
  | c :: cs, x :: xs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [dotIntReal, List.zipWith_cons_cons, List.sum_cons, dotIntReal_eq_sum cs xs h]
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h

private lemma dotIntDIv_col_mem {eb : EmbBox} {E : Fin 8 → R3}
    (hnorm : IsNormalizedEmbedding E) (heb : eb.Mem E)
    (rRow : List Int) (hlen : rRow.length = 15) (j : Fin 15) :
    (dotIntDIv rRow ((List.finRange 15).map fun r => rigMatDIv eb r j)).Mem
      (∑ r : Fin 15, (rRow.getD r.val 0 : ℝ) * rigMat E r j) := by
  let as := (List.finRange 15).map fun r => rigMatDIv eb r j
  let xs := (List.finRange 15).map fun r => rigMat E r j
  have h1 : rRow.length = as.length := by simp [as, hlen]
  have h2 : as.length = xs.length := by simp [as, xs]
  have hmem : ∀ (k : Nat) (hk1 : k < as.length) (hk2 : k < xs.length), (as[k]'hk1).Mem (xs[k]'hk2) := by
    intro k hk1 hk2
    simp only [as, xs, List.getElem_map, List.getElem_finRange]
    exact rigMatDIv_mem hnorm heb ⟨k, by simpa [as] using hk1⟩ j
  have hdot := dotIntDIv_mem rRow as xs h1 h2 hmem
  rw [dotIntReal_eq_sum rRow xs (h1.trans h2)] at hdot
  have hzip : (List.zipWith (fun (c : Int) (x : ℝ) => (c : ℝ) * x) rRow xs).sum =
      ∑ r : Fin 15, (rRow.getD r.val 0 : ℝ) * rigMat E r j := by
    rw [← list_sum_finRange_eq]
    congr 1
    apply List.ext_getElem
    · simp [xs, hlen]
    · intro k hk1 hk2
      simp only [List.getElem_zipWith, List.getElem_map, List.getElem_finRange, xs, Fin.val_cast]
      have hk15 : k < rRow.length := by simpa [hlen] using hk2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk15]
      rfl
  rwa [hzip] at hdot

private lemma checkRowDomAux_sound (i : Fin 15) (rRow : List Int) (Mrow : Fin 15 → ℝ)
    (cols : List (List DIv)) (j0 : Nat) (diagLo offSum : Int)
    (hlen : cols.length + j0 = 15)
    (hcols : ∀ (t : Nat) (ht : t < cols.length),
      (dotIntDIv rRow (cols[t]'ht)).Mem (Mrow ⟨j0 + t, by omega⟩))
    (hdiag0 : j0 ≤ i.val ∨ (diagLo : ℝ) ≤ |Mrow i| * SCALE_R)
    (hchk : checkRowDomAux i.val j0 rRow cols diagLo offSum = true) :
    ((offSum : ℝ) + ∑ j ∈ (Finset.univ.filter (fun j : Fin 15 => j0 ≤ j.val ∧ j ≠ i)),
      |Mrow j| * SCALE_R) < |Mrow i| * SCALE_R := by
  induction cols generalizing j0 diagLo offSum with
  | nil =>
    simp only [List.length_nil, zero_add] at hlen
    simp only [checkRowDomAux, decide_eq_true_eq] at hchk
    have hempty : Finset.univ.filter (fun j : Fin 15 => j0 ≤ j.val ∧ j ≠ i) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.sum_empty, add_zero]
    have hdiag : (diagLo : ℝ) ≤ |Mrow i| * SCALE_R := by
      rcases hdiag0 with hle | hd
      · omega
      · exact hd
    have hlt : (offSum : ℝ) < (diagLo : ℝ) := Int.cast_lt.mpr hchk
    linarith
  | cons col rest ih =>
    simp only [List.length_cons] at hlen
    have hj0_lt : j0 < 15 := by omega
    let jFin : Fin 15 := ⟨j0, hj0_lt⟩
    have hcur : (dotIntDIv rRow col).Mem (Mrow jFin) := by
      have h0 := hcols 0 (by simp)
      have heq : (⟨j0 + 0, by omega⟩ : Fin 15) = jFin := by ext; simp [jFin]
      simpa [heq] using h0
    have hrest_cols : ∀ (t : Nat) (ht : t < rest.length),
        (dotIntDIv rRow (rest[t]'ht)).Mem (Mrow ⟨(j0 + 1) + t, by omega⟩) := by
      intro t ht
      have h' := hcols (t + 1) (Nat.succ_lt_succ ht)
      have heq : (⟨j0 + (t + 1), by omega⟩ : Fin 15) = ⟨j0 + 1 + t, by omega⟩ := by ext; dsimp; omega
      simpa [heq] using h'
    simp only [checkRowDomAux] at hchk
    split_ifs at hchk with hji
    · have hji_eq : jFin = i := Fin.ext (beq_iff_eq.mp hji)
      have hdiag' : (j0 + 1) ≤ i.val ∨ ((dotIntDIv rRow col).absLo : ℝ) ≤ |Mrow i| * SCALE_R := by
        right
        rw [← hji_eq]
        exact DIv.absLo_le hcur
      have hrec := ih (j0 + 1) (dotIntDIv rRow col).absLo offSum (by omega) hrest_cols hdiag' hchk
      have hfilt : Finset.univ.filter (fun j : Fin 15 => j0 ≤ j.val ∧ j ≠ i) =
                   Finset.univ.filter (fun j : Fin 15 => j0 + 1 ≤ j.val ∧ j ≠ i) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hjiV : j0 = i.val := beq_iff_eq.mp hji
        constructor <;> intro ⟨h1, h2⟩
        · refine ⟨?_, h2⟩
          have : j.val ≠ i.val := fun he => h2 (Fin.ext he)
          omega
        · exact ⟨by omega, h2⟩
      rwa [hfilt]
    · have hji_ne : jFin ≠ i := by
        intro heq
        have : j0 = i.val := congrArg Fin.val heq
        simp [this] at hji
      have hdiag' : j0 + 1 ≤ i.val ∨ (diagLo : ℝ) ≤ |Mrow i| * SCALE_R := by
        rcases hdiag0 with hle | hd
        · left
          have : j0 ≠ i.val := fun he => hji_ne (Fin.ext he)
          omega
        · exact Or.inr hd
      have hrec := ih (j0 + 1) diagLo (offSum + (dotIntDIv rRow col).absHi) (by omega) hrest_cols hdiag' hchk
      have hfilt : Finset.univ.filter (fun j : Fin 15 => j0 ≤ j.val ∧ j ≠ i) =
                   insert jFin (Finset.univ.filter (fun j : Fin 15 => j0 + 1 ≤ j.val ∧ j ≠ i)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hjeq : j = jFin
          · exact Or.inl hjeq
          · right
            have : j.val ≠ j0 := fun he => hjeq (Fin.ext he)
            exact ⟨by omega, h2⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨le_rfl, hji_ne⟩
          · exact ⟨by omega, h2⟩
      have hnotmem : jFin ∉ Finset.univ.filter (fun j : Fin 15 => j0 + 1 ≤ j.val ∧ j ≠ i) := by
        simp [jFin]
      rw [hfilt, Finset.sum_insert hnotmem]
      have habs := DIv.le_absHi hcur
      simp only [Int.cast_add] at hrec
      linarith

private lemma checkRigidityRows_sound {eb : EmbBox} {E : Fin 8 → R3}
    (hnorm : IsNormalizedEmbedding E) (heb : eb.Mem E)
    (rows : List (List Int)) (i0 : Nat)
    (hchk : checkRigidityRows i0 (embCols eb) rows = true) :
    ∃ hlen : i0 + rows.length = 15,
    ∀ (t : Nat) (ht : t < rows.length),
      let rRow := rows[t]'ht
      let i : Fin 15 := ⟨i0 + t, by omega⟩
      (∑ j ∈ Finset.univ.erase i, |∑ r : Fin 15, (rRow.getD r.val 0 : ℝ) * rigMat E r j|) <
      |∑ r : Fin 15, (rRow.getD r.val 0 : ℝ) * rigMat E r i| := by
  induction rows generalizing i0 with
  | nil =>
    simp only [checkRigidityRows, decide_eq_true_eq, beq_iff_eq] at hchk
    exact ⟨by simp [hchk], fun t ht => by simp at ht⟩
  | cons rRow rest ih =>
    simp only [checkRigidityRows, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hlen_r, hrow_ok⟩, hrest_ok⟩
    obtain ⟨hrest_len, hrest_dom⟩ := ih (i0 + 1) hrest_ok
    have htotal : i0 + (rRow :: rest).length = 15 := by simp; omega
    refine ⟨htotal, ?_⟩
    intro t ht
    cases t with
    | zero =>
      dsimp only
      let i : Fin 15 := ⟨i0 + 0, by omega⟩
      let Mrow : Fin 15 → ℝ := fun j => ∑ r : Fin 15, (rRow.getD r.val 0 : ℝ) * rigMat E r j
      have hcols_len : (embCols eb).length + 0 = 15 := by simp [embCols]
      have hcols_mem : ∀ (u : Nat) (hu : u < (embCols eb).length),
          (dotIntDIv rRow ((embCols eb)[u]'hu)).Mem (Mrow ⟨0 + u, by simp [embCols] at hu; omega⟩) := by
        intro u hu
        have hu15 : u < 15 := by simpa [embCols] using hu
        have hcol_eq : (embCols eb)[u]'hu = (List.finRange 15).map (fun r => rigMatDIv eb r ⟨0 + u, by omega⟩) := by
          simp only [embCols, List.getElem_map, List.getElem_finRange]
          congr 1; funext r; congr 1; ext; simp
        rw [hcol_eq]
        exact dotIntDIv_col_mem hnorm heb rRow hlen_r ⟨0 + u, by omega⟩
      have hdomS := checkRowDomAux_sound i rRow Mrow (embCols eb) 0 0 0 hcols_len hcols_mem
        (Or.inl (Nat.zero_le _)) (by simpa [i] using hrow_ok)
      have hfilt : Finset.univ.filter (fun j : Fin 15 => 0 ≤ j.val ∧ j ≠ i) = Finset.univ.erase i := by
        ext j; simp
      rw [hfilt, Int.cast_zero, zero_add, ← Finset.sum_mul] at hdomS
      exact lt_of_mul_lt_mul_right hdomS (le_of_lt scale_r_pos)
    | succ t' =>
      have ht' : t' < rest.length := Nat.lt_of_succ_lt_succ ht
      have hrec := hrest_dom t' ht'
      have hi_eq : (⟨i0 + (t' + 1), by omega⟩ : Fin 15) = ⟨i0 + 1 + t', by omega⟩ := by ext; dsimp; omega
      simpa [hi_eq] using hrec

/-- Main certificate soundness theorem: `checkRigidityBox eb R = true` proves that the reduced
`15 × 15` rigidity matrix `rigMat E` is **injective** (and hence **bijective**) for every
normalized embedding `E` enclosed in `eb`. -/
theorem rigMat_bijective_of_checkRigidityBox {eb : EmbBox} {E : Fin 8 → R3}
    (hnorm : IsNormalizedEmbedding E) (heb : eb.Mem E)
    (R : List (List Int)) (hchk : checkRigidityBox eb R = true) :
    Function.Bijective (fun x : Fin 15 → ℝ => fun r : Fin 15 => ∑ j : Fin 15, rigMat E r j * x j) := by
  obtain ⟨hlen, hdom⟩ := checkRigidityRows_sound hnorm heb R 0 hchk
  simp only [zero_add] at hlen
  let L : (Fin 15 → ℝ) →ₗ[ℝ] (Fin 15 → ℝ) :=
    { toFun := fun x r => ∑ j : Fin 15, rigMat E r j * x j
      map_add' := fun x y => by
        funext r; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        funext r
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    let M : Fin 15 → Fin 15 → ℝ := fun i j =>
      ∑ r : Fin 15, ((R[i.val]'(by omega)).getD r.val 0 : ℝ) * rigMat E r j
    have hMdom : ∀ i : Fin 15, (∑ j ∈ Finset.univ.erase i, |M i j|) < |M i i| := by
      intro i
      have h' := hdom i.val (by omega)
      have hi_eq : (⟨0 + i.val, by omega⟩ : Fin 15) = i := by ext; simp
      simpa [M, hi_eq] using h'
    have hMx : ∀ i : Fin 15, (∑ j : Fin 15, M i j * x j) = 0 := by
      intro i
      calc ∑ j : Fin 15, M i j * x j
          = ∑ j : Fin 15, ∑ r : Fin 15,
              ((R[i.val]'(by omega)).getD r.val 0 : ℝ) * (rigMat E r j * x j) := by
                apply Finset.sum_congr rfl; intro j _
                simp only [M, Finset.sum_mul]
                apply Finset.sum_congr rfl; intro r _; ring
        _ = ∑ r : Fin 15, ∑ j : Fin 15,
              ((R[i.val]'(by omega)).getD r.val 0 : ℝ) * (rigMat E r j * x j) := Finset.sum_comm
        _ = ∑ r : Fin 15, ((R[i.val]'(by omega)).getD r.val 0 : ℝ) *
              (∑ j : Fin 15, rigMat E r j * x j) := by
                apply Finset.sum_congr rfl; intro r _; rw [← Finset.mul_sum]
        _ = ∑ r : Fin 15, ((R[i.val]'(by omega)).getD r.val 0 : ℝ) * 0 := by
                apply Finset.sum_congr rfl; intro r _
                have hr := congrFun hx r
                simpa [L] using congrArg (fun t => ((R[i.val]'(by omega)).getD r.val 0 : ℝ) * t) hr
        _ = 0 := by simp
    exact injective_of_strictDiagDom M hMdom hMx
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

-- =========================================================================
-- From bijective `rigMat E` to full infinitesimal rigidity & edge independence
-- =========================================================================

theorem g160_rigid_and_surj_of_bijective {E : Fin 8 → R3}
    (hnorm : IsNormalizedEmbedding E)
    (hbij : Function.Bijective (fun x : Fin 15 → ℝ => fun r : Fin 15 => ∑ j : Fin 15, rigMat E r j * x j)) :
    IsInfinitesimallyRigid G160Edges E ∧ RigidityMapSurjective G160Edges E := by
  rcases hnorm with ⟨h0, h1, h2, _⟩
  constructor
  · intro v hv
    have hb0 : vdot (vsub baseP1 baseP2) (vsub (v 0) (v 1)) = 0 := by
      have h := hv 0; simpa [edgeVel, G160Edges, h0, h1] using h
    have hb1 : vdot (vsub baseP1 baseP3) (vsub (v 0) (v 2)) = 0 := by
      have h := hv 1; simpa [edgeVel, G160Edges, h0, h2] using h
    have hb2 : vdot (vsub baseP2 baseP3) (vsub (v 1) (v 2)) = 0 := by
      have h := hv 2; simpa [edgeVel, G160Edges, h1, h2] using h
    obtain ⟨ω, c, htr0, htr1, htr2⟩ := base_triangle_trivial_flex (v 0) (v 1) (v 2) hb0 hb1 hb2
    let v' : Fin 8 → R3 := fun u => vsub (v u) (vadd (vcross ω (E u)) c)
    have hv'0 : v' 0 = (0, 0, 0) := by
      simp only [v', h0, htr0]; unfold vsub vadd vcross; ext <;> ring
    have hv'1 : v' 1 = (0, 0, 0) := by
      simp only [v', h1, htr1]; unfold vsub vadd vcross; ext <;> ring
    have hv'2 : v' 2 = (0, 0, 0) := by
      simp only [v', h2, htr2]; unfold vsub vadd vcross; ext <;> ring
    have hv'_flex : ∀ e : Fin 18, edgeVel E v' (G160Edges e) = 0 := by
      intro e
      have h1e := hv e
      have htriv := edgeVel_trivial E ω c (G160Edges e).1 (G160Edges e).2
      have hlin : edgeVel E v' (G160Edges e) =
          edgeVel E v (G160Edges e) - edgeVel E (fun x => vadd (vcross ω (E x)) c) (G160Edges e) := by
        simp only [v']; unfold edgeVel vdot vsub vadd vcross; ring
      linarith
    have hzero_vec : packFreeVel v' = 0 := by
      apply hbij.1
      funext r
      dsimp only
      rw [rigMat_mul_packFreeVel E v' hv'0 hv'1 hv'2 r, hv'_flex ⟨r.val + 3, by omega⟩]
      simp
    refine ⟨ω, c, fun u => ?_⟩
    have hv'u : v' u = (0, 0, 0) := by
      fin_cases u
      · exact hv'0
      · exact hv'1
      · exact hv'2
      · have c0 := congrFun hzero_vec 0; have c1 := congrFun hzero_vec 1; have c2 := congrFun hzero_vec 2
        simp only [packFreeVel, r3Coord, Pi.zero_apply] at c0 c1 c2
        ext <;> [exact c0; exact c1; exact c2]
      · have c0 := congrFun hzero_vec 3; have c1 := congrFun hzero_vec 4; have c2 := congrFun hzero_vec 5
        simp only [packFreeVel, r3Coord, Pi.zero_apply] at c0 c1 c2
        ext <;> [exact c0; exact c1; exact c2]
      · have c0 := congrFun hzero_vec 6; have c1 := congrFun hzero_vec 7; have c2 := congrFun hzero_vec 8
        simp only [packFreeVel, r3Coord, Pi.zero_apply] at c0 c1 c2
        ext <;> [exact c0; exact c1; exact c2]
      · have c0 := congrFun hzero_vec 9; have c1 := congrFun hzero_vec 10; have c2 := congrFun hzero_vec 11
        simp only [packFreeVel, r3Coord, Pi.zero_apply] at c0 c1 c2
        ext <;> [exact c0; exact c1; exact c2]
      · have c0 := congrFun hzero_vec 12; have c1 := congrFun hzero_vec 13; have c2 := congrFun hzero_vec 14
        simp only [packFreeVel, r3Coord, Pi.zero_apply] at c0 c1 c2
        ext <;> [exact c0; exact c1; exact c2]
    simp only [v', vsub, Prod.mk.injEq] at hv'u
    ext <;> linarith [hv'u.1, hv'u.2.1, hv'u.2.2]
  · intro δ
    obtain ⟨v0, v1, v2, hb0, hb1, hb2⟩ := base_triangle_surjective (δ 0) (δ 1) (δ 2)
    let vBase : Fin 8 → R3 := fun u =>
      match u.val with
      | 0 => v0
      | 1 => v1
      | 2 => v2
      | _ => (0, 0, 0)
    let rhs : Fin 15 → ℝ := fun r =>
      δ ⟨r.val + 3, by omega⟩ - edgeVel E vBase (G160Edges ⟨r.val + 3, by omega⟩)
    obtain ⟨x, hx⟩ := hbij.2 rhs
    let vFree := unpackFreeVel x
    let v : Fin 8 → R3 := fun u => vadd (vBase u) (vFree u)
    refine ⟨v, fun e => ?_⟩
    have hvFree0 : vFree 0 = (0, 0, 0) := rfl
    have hvFree1 : vFree 1 = (0, 0, 0) := rfl
    have hvFree2 : vFree 2 = (0, 0, 0) := rfl
    have hadd : edgeVel E v (G160Edges e) =
        edgeVel E vBase (G160Edges e) + edgeVel E vFree (G160Edges e) := by
      simp only [v]; unfold edgeVel vdot vsub vadd; ring
    rw [hadd]
    by_cases he : e.val < 3
    · fin_cases e
      · change edgeVel E vBase (G160Edges 0) + edgeVel E vFree (G160Edges 0) = δ 0
        have hf : edgeVel E vFree (G160Edges 0) = 0 := by
          simp [edgeVel, G160Edges, hvFree0, hvFree1, vdot, vsub]
        have hb : edgeVel E vBase (G160Edges 0) = δ 0 := by
          simpa [edgeVel, G160Edges, vBase, h0, h1] using hb0
        linarith
      · change edgeVel E vBase (G160Edges 1) + edgeVel E vFree (G160Edges 1) = δ 1
        have hf : edgeVel E vFree (G160Edges 1) = 0 := by
          simp [edgeVel, G160Edges, hvFree0, hvFree2, vdot, vsub]
        have hb : edgeVel E vBase (G160Edges 1) = δ 1 := by
          simpa [edgeVel, G160Edges, vBase, h0, h2] using hb1
        linarith
      · change edgeVel E vBase (G160Edges 2) + edgeVel E vFree (G160Edges 2) = δ 2
        have hf : edgeVel E vFree (G160Edges 2) = 0 := by
          simp [edgeVel, G160Edges, hvFree1, hvFree2, vdot, vsub]
        have hb : edgeVel E vBase (G160Edges 2) = δ 2 := by
          simpa [edgeVel, G160Edges, vBase, h1, h2] using hb2
        linarith
      all_goals (dsimp at he; omega)
    · let r : Fin 15 := ⟨e.val - 3, by omega⟩
      have he_eq : (⟨r.val + 3, by omega⟩ : Fin 18) = e := by ext; dsimp [r]; omega
      have hfree : edgeVel E vFree (G160Edges e) = rhs r := by
        rw [← he_eq, ← rigMat_mul_packFreeVel E vFree hvFree0 hvFree1 hvFree2 r, pack_unpack]
        exact congrFun hx r
      rw [hfree]
      simp only [rhs, he_eq]
      ring

-- =========================================================================
-- Reflection invariance (`reflectZ`) for rigidity & surjectivity
-- =========================================================================

lemma edgeVel_reflectZ_eq (E v : Fin 8 → R3) (e : Fin 8 × Fin 8) :
    edgeVel (reflectZ E) (reflectZ v) e = edgeVel E v e := by
  unfold edgeVel reflectZ vdot vsub
  ring

lemma reflectZ_invol (v : Fin 8 → R3) : reflectZ (reflectZ v) = v := by
  funext u
  unfold reflectZ
  simp

theorem reflectZ_infinitesimallyRigid {E : Fin 8 → R3}
    (hr : IsInfinitesimallyRigid G160Edges E) :
    IsInfinitesimallyRigid G160Edges (reflectZ E) := by
  intro v hv
  have hv_ref : IsInfinitesimalFlex G160Edges E (reflectZ v) := by
    intro e
    have h1 : edgeVel (reflectZ E) (reflectZ (reflectZ v)) (G160Edges e) =
              edgeVel E (reflectZ v) (G160Edges e) := edgeVel_reflectZ_eq E (reflectZ v) (G160Edges e)
    rw [reflectZ_invol] at h1
    exact h1.symm.trans (hv e)
  obtain ⟨ω, c, htriv⟩ := hr (reflectZ v) hv_ref
  refine ⟨(-ω.1, -ω.2.1, ω.2.2), (c.1, c.2.1, -c.2.2), fun u => ?_⟩
  have hu := htriv u
  simp only [reflectZ, vadd, vcross, Prod.mk.injEq] at hu ⊢
  ext <;> linarith [hu.1, hu.2.1, hu.2.2]

theorem reflectZ_rigidityMapSurjective {E : Fin 8 → R3}
    (hs : RigidityMapSurjective G160Edges E) :
    RigidityMapSurjective G160Edges (reflectZ E) := by
  intro δ
  obtain ⟨v, hv⟩ := hs δ
  refine ⟨reflectZ v, fun e => ?_⟩
  rw [edgeVel_reflectZ_eq]
  exact hv e

end SpatialG160

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# 80-bit Dyadic Interval Arithmetic (`DIv`)

Exact integer-backed outward-rounded interval arithmetic at fixed binary scale `S = 2^80`,
with certified `add`, `sub`, `neg`, `mul`, `sq`, `divPos`, and `sqrtPos` operations and
3D vector helpers `DVec3`. All soundness lemmas are proved over `ℝ` with zero custom assumptions.
-/

namespace SpatialG160

/-- Binary precision (80 fractional bits, `S = 2^80`). -/
def PREC : Nat := 80

/-- Scale factor `2^80` as a natural number. -/
def SCALE_NAT : Nat := 2 ^ PREC

/-- Scale factor `2^80` as an integer. -/
def SCALE_INT : Int := (SCALE_NAT : Int)

/-- Scale factor `2^80` as a real number. -/
noncomputable def SCALE_R : ℝ := (SCALE_NAT : ℝ)

lemma scale_nat_pos : (0 : Nat) < SCALE_NAT := by
  unfold SCALE_NAT
  exact Nat.pow_pos (by decide)

lemma scale_int_pos : (0 : Int) < SCALE_INT :=
  Int.natCast_pos.mpr scale_nat_pos

lemma scale_r_pos : (0 : ℝ) < SCALE_R :=
  Nat.cast_pos.mpr scale_nat_pos

lemma scale_int_cast : (SCALE_INT : ℝ) = SCALE_R := by
  unfold SCALE_INT SCALE_R
  exact Int.cast_natCast SCALE_NAT

lemma scale_nat_cast : (SCALE_NAT : ℝ) = SCALE_R := rfl

/-- An 80-bit dyadic interval `[lo / 2^80, hi / 2^80]`. -/
structure DIv where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- Semantic membership: `x ∈ [I.lo / 2^80, I.hi / 2^80]`, cleared of denominators. -/
def DIv.Mem (I : DIv) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x * SCALE_R ∧ x * SCALE_R ≤ (I.hi : ℝ)

/-- Floor division `a / d` for `d > 0` via `Int.ediv`, and ceiling division `-((-a) / d)`. -/
def edivFloor (a d : Int) : Int := a / d
def edivCeil (a d : Int) : Int := -((-a) / d)

lemma edivFloor_le_real (a d : Int) (hd : (0 : Int) < d) :
    (edivFloor a d : ℝ) * (d : ℝ) ≤ (a : ℝ) := by
  unfold edivFloor
  have h1 : (a / d) * d ≤ a := by
    have hmod : 0 ≤ a % d := Int.emod_nonneg a (ne_of_gt hd)
    have hdiv : d * (a / d) + a % d = a := Int.mul_ediv_add_emod a d
    linarith
  have h2 : (((a / d) * d : Int) : ℝ) ≤ (a : ℝ) := Int.cast_le.mpr h1
  simpa [Int.cast_mul] using h2

lemma real_le_edivCeil (a d : Int) (hd : (0 : Int) < d) :
    (a : ℝ) ≤ (edivCeil a d : ℝ) * (d : ℝ) := by
  unfold edivCeil
  have h1 : a ≤ -((-a) / d) * d := by
    have hmod : 0 ≤ (-a) % d := Int.emod_nonneg (-a) (ne_of_gt hd)
    have hdiv : d * ((-a) / d) + (-a) % d = -a := Int.mul_ediv_add_emod (-a) d
    linarith
  have h2 : (a : ℝ) ≤ ((-((-a) / d) * d : Int) : ℝ) := Int.cast_le.mpr h1
  simpa [Int.cast_mul] using h2

/-- Outward rounding of a rational `num / den` (`den > 0`) to a dyadic interval. -/
def DIv.ofFrac (num : Int) (den : Int) : DIv :=
  let s := num * SCALE_INT
  ⟨edivFloor s den, edivCeil s den⟩

/-- Exact integer constant as a degenerate dyadic interval. -/
def DIv.ofInt (n : Int) : DIv :=
  ⟨n * SCALE_INT, n * SCALE_INT⟩

def DIv.add (a b : DIv) : DIv :=
  ⟨a.lo + b.lo, a.hi + b.hi⟩

def DIv.sub (a b : DIv) : DIv :=
  ⟨a.lo - b.hi, a.hi - b.lo⟩

def DIv.neg (a : DIv) : DIv :=
  ⟨-a.hi, -a.lo⟩

def DIv.mul (a b : DIv) : DIv :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  let mn := min (min p1 p2) (min p3 p4)
  let mx := max (max p1 p2) (max p3 p4)
  ⟨edivFloor mn SCALE_INT, edivCeil mx SCALE_INT⟩

def DIv.sq (a : DIv) : DIv :=
  if 0 ≤ a.lo then
    ⟨edivFloor (a.lo * a.lo) SCALE_INT, edivCeil (a.hi * a.hi) SCALE_INT⟩
  else if a.hi ≤ 0 then
    ⟨edivFloor (a.hi * a.hi) SCALE_INT, edivCeil (a.lo * a.lo) SCALE_INT⟩
  else
    let mx := max (a.lo * a.lo) (a.hi * a.hi)
    ⟨0, edivCeil mx SCALE_INT⟩

/-- Division `a / b` requiring `0 < b.lo` (returns `none` otherwise). -/
def DIv.divPos (a b : DIv) : Option DIv :=
  if 0 < b.lo then
    let q1l := edivFloor (a.lo * SCALE_INT) b.lo
    let q2l := edivFloor (a.lo * SCALE_INT) b.hi
    let q3l := edivFloor (a.hi * SCALE_INT) b.lo
    let q4l := edivFloor (a.hi * SCALE_INT) b.hi
    let q1h := edivCeil (a.lo * SCALE_INT) b.lo
    let q2h := edivCeil (a.lo * SCALE_INT) b.hi
    let q3h := edivCeil (a.hi * SCALE_INT) b.lo
    let q4h := edivCeil (a.hi * SCALE_INT) b.hi
    some ⟨min (min q1l q2l) (min q3l q4l), max (max q1h q2h) (max q3h q4h)⟩
  else
    none

/-- Square root `√a` requiring `0 < a.lo` (returns `none` otherwise). -/
def DIv.sqrtPos (a : DIv) : Option DIv :=
  if 0 < a.lo then
    let nlo : Nat := a.lo.toNat * SCALE_NAT
    let nhi : Nat := a.hi.toNat * SCALE_NAT
    let rlo : Nat := Nat.sqrt nlo
    let rhi0 : Nat := Nat.sqrt nhi
    let rhi : Nat := if rhi0 * rhi0 < nhi then rhi0 + 1 else rhi0
    some ⟨(rlo : Int), (rhi : Int)⟩
  else
    none

/-- Witness-checked square root `√a` requiring `0 < a.lo` and precomputed bounds `w = [rLo, rHi]`.
Uses only GMP-backed integer arithmetic (`Int.mul`, `Int.le`, `Int.lt`), avoiding `Nat.sqrt`
during kernel reduction. -/
def DIv.checkSqrtPos (a w : DIv) : Option DIv :=
  if 0 < a.lo ∧ 0 ≤ w.lo ∧ w.lo * w.lo ≤ a.lo * SCALE_INT ∧
     a.hi * SCALE_INT ≤ w.hi * w.hi ∧ 0 ≤ w.hi then
    some w
  else
    none

/-- Strict disjointness test on two dyadic intervals. -/
def DIv.disjoint (a b : DIv) : Bool :=
  decide (a.hi < b.lo ∨ b.hi < a.lo)

-- =========================================================================
-- Soundness lemmas
-- =========================================================================

lemma DIv.mem_ofInt (n : Int) : (DIv.ofInt n).Mem (n : ℝ) := by
  unfold DIv.Mem DIv.ofInt
  rw [Int.cast_mul, scale_int_cast]
  exact ⟨le_rfl, le_rfl⟩

lemma DIv.mem_ofFrac (num den : Int) (hd : (0 : Int) < den) :
    (DIv.ofFrac num den).Mem ((num : ℝ) / (den : ℝ)) := by
  unfold DIv.Mem DIv.ofFrac
  have hdR : (0 : ℝ) < (den : ℝ) := Int.cast_pos.mpr hd
  have hlo := edivFloor_le_real (num * SCALE_INT) den hd
  have hhi := real_le_edivCeil (num * SCALE_INT) den hd
  rw [Int.cast_mul, scale_int_cast] at hlo hhi
  have hmul : (num : ℝ) / (den : ℝ) * SCALE_R * (den : ℝ) = (num : ℝ) * SCALE_R := by
    field_simp
  generalize SCALE_R = S at hlo hhi hmul ⊢
  constructor <;> nlinarith

lemma DIv.mem_add {a b : DIv} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.add b).Mem (x + y) := by
  unfold DIv.Mem DIv.add at *
  simp only [Int.cast_add]
  constructor <;> linarith

lemma DIv.mem_sub {a b : DIv} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.sub b).Mem (x - y) := by
  unfold DIv.Mem DIv.sub at *
  simp only [Int.cast_sub]
  constructor <;> linarith

lemma DIv.mem_neg {a : DIv} {x : ℝ} (hx : a.Mem x) :
    a.neg.Mem (-x) := by
  unfold DIv.Mem DIv.neg at *
  simp only [Int.cast_neg]
  constructor <;> linarith

private lemma prod_bounds {a1 a2 b1 b2 u v : ℝ}
    (ha1 : a1 ≤ u) (ha2 : u ≤ a2) (hb1 : b1 ≤ v) (hb2 : v ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ u * v ∧
    u * v ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  have h1 : min (a1 * b1) (a1 * b2) ≤ a1 * v := by
    by_cases h : 0 ≤ a1
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hb1 h)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hb2 (le_of_not_ge h))
  have h2 : min (a2 * b1) (a2 * b2) ≤ a2 * v := by
    by_cases h : 0 ≤ a2
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hb1 h)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hb2 (le_of_not_ge h))
  have h3 : a1 * v ≤ max (a1 * b1) (a1 * b2) := by
    by_cases h : 0 ≤ a1
    · exact le_trans (mul_le_mul_of_nonneg_left hb2 h) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hb1 (le_of_not_ge h)) (le_max_left _ _)
  have h4 : a2 * v ≤ max (a2 * b1) (a2 * b2) := by
    by_cases h : 0 ≤ a2
    · exact le_trans (mul_le_mul_of_nonneg_left hb2 h) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hb1 (le_of_not_ge h)) (le_max_left _ _)
  constructor
  · by_cases hv : 0 ≤ v
    · exact le_trans (min_le_left _ _) (le_trans h1 (mul_le_mul_of_nonneg_right ha1 hv))
    · exact le_trans (min_le_right _ _) (le_trans h2 (mul_le_mul_of_nonpos_right ha2 (le_of_not_ge hv)))
  · by_cases hv : 0 ≤ v
    · exact le_trans (mul_le_mul_of_nonneg_right ha2 hv) (le_trans h4 (le_max_right _ _))
    · exact le_trans (mul_le_mul_of_nonpos_right ha1 (le_of_not_ge hv)) (le_trans h3 (le_max_left _ _))

lemma DIv.mem_mul {a b : DIv} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.mul b).Mem (x * y) := by
  unfold DIv.Mem DIv.mul at *
  have hS : (0 : ℝ) < SCALE_R := scale_r_pos
  set mn : Int := min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))
  set mx : Int := max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))
  have hpb := prod_bounds hx.1 hx.2 hy.1 hy.2
  have hmn : (mn : ℝ) ≤ (x * SCALE_R) * (y * SCALE_R) := by
    have : (mn : ℝ) = min (min ((a.lo : ℝ) * b.lo) ((a.lo : ℝ) * b.hi))
                          (min ((a.hi : ℝ) * b.lo) ((a.hi : ℝ) * b.hi)) := by
      simp only [mn, Int.cast_min, Int.cast_mul]
    rw [this]; exact hpb.1
  have hmx : (x * SCALE_R) * (y * SCALE_R) ≤ (mx : ℝ) := by
    have : (mx : ℝ) = max (max ((a.lo : ℝ) * b.lo) ((a.lo : ℝ) * b.hi))
                          (max ((a.hi : ℝ) * b.lo) ((a.hi : ℝ) * b.hi)) := by
      simp only [mx, Int.cast_max, Int.cast_mul]
    rw [this]; exact hpb.2
  have hfl : (edivFloor mn SCALE_INT : ℝ) * SCALE_R ≤ (mn : ℝ) := by
    simpa [scale_int_cast] using edivFloor_le_real mn SCALE_INT scale_int_pos
  have hcl : (mx : ℝ) ≤ (edivCeil mx SCALE_INT : ℝ) * SCALE_R := by
    simpa [scale_int_cast] using real_le_edivCeil mx SCALE_INT scale_int_pos
  generalize SCALE_R = S at hS hx hy hmn hmx hfl hcl ⊢
  constructor <;> nlinarith

lemma DIv.mem_sq {a : DIv} {x : ℝ} (hx : a.Mem x) :
    a.sq.Mem (x * x) := by
  unfold DIv.Mem DIv.sq at *
  have hS : (0 : ℝ) < SCALE_R := scale_r_pos
  split_ifs with h1 h2
  · have h1R : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast h1
    have hfl := edivFloor_le_real (a.lo * a.lo) SCALE_INT scale_int_pos
    have hcl := real_le_edivCeil (a.hi * a.hi) SCALE_INT scale_int_pos
    rw [scale_int_cast, Int.cast_mul] at hfl hcl
    dsimp only
    generalize SCALE_R = S at hS hx hfl hcl ⊢
    constructor <;> nlinarith
  · have h2R : (a.hi : ℝ) ≤ (0 : ℝ) := by exact_mod_cast h2
    have hfl := edivFloor_le_real (a.hi * a.hi) SCALE_INT scale_int_pos
    have hcl := real_le_edivCeil (a.lo * a.lo) SCALE_INT scale_int_pos
    rw [scale_int_cast, Int.cast_mul] at hfl hcl
    dsimp only
    generalize SCALE_R = S at hS hx hfl hcl ⊢
    constructor <;> nlinarith
  · set mx : Int := max (a.lo * a.lo) (a.hi * a.hi)
    have hcl := real_le_edivCeil mx SCALE_INT scale_int_pos
    rw [scale_int_cast] at hcl
    dsimp only
    generalize SCALE_R = S at hS hx hcl ⊢
    have hsq_le : (x * S) * (x * S) ≤ (mx : ℝ) := by
      have hm1 : (a.lo : ℝ) * (a.lo : ℝ) ≤ (mx : ℝ) := by
        have h' : ((a.lo * a.lo : Int) : ℝ) ≤ (mx : ℝ) := Int.cast_le.mpr (le_max_left _ _)
        rwa [Int.cast_mul] at h'
      have hm2 : (a.hi : ℝ) * (a.hi : ℝ) ≤ (mx : ℝ) := by
        have h' : ((a.hi * a.hi : Int) : ℝ) ≤ (mx : ℝ) := Int.cast_le.mpr (le_max_right _ _)
        rwa [Int.cast_mul] at h'
      by_cases hxn : 0 ≤ x * S
      · nlinarith
      · nlinarith
    constructor
    · simp only [Int.cast_zero]; nlinarith
    · nlinarith

lemma DIv.mem_divPos {a b out : DIv} {x y : ℝ}
    (hx : a.Mem x) (hy : b.Mem y) (hdiv : a.divPos b = some out) :
    0 < y ∧ out.Mem (x / y) := by
  unfold DIv.divPos at hdiv
  split_ifs at hdiv with hpos
  cases hdiv
  have hS : (0 : ℝ) < SCALE_R := scale_r_pos
  have hblo : (0 : ℝ) < (b.lo : ℝ) := Int.cast_pos.mpr hpos
  have hyS : (0 : ℝ) < y * SCALE_R := lt_of_lt_of_le hblo hy.1
  have hy_pos : 0 < y := by generalize SCALE_R = S at hS hyS; nlinarith
  have hbhi : (0 : Int) < b.hi := by
    have hle : b.lo ≤ b.hi := Int.cast_le (R := ℝ).mp (le_trans hy.1 hy.2)
    omega
  have hbhiR : (0 : ℝ) < (b.hi : ℝ) := Int.cast_pos.mpr hbhi
  unfold DIv.Mem at hx hy ⊢
  dsimp only
  refine ⟨hy_pos, ?_, ?_⟩
  · have hq1 := edivFloor_le_real (a.lo * SCALE_INT) b.lo hpos
    have hq2 := edivFloor_le_real (a.lo * SCALE_INT) b.hi hbhi
    rw [Int.cast_mul, scale_int_cast] at hq1 hq2
    have hxy : (x / y) * SCALE_R * (y * SCALE_R) = (x * SCALE_R) * SCALE_R := by
      field_simp
    generalize SCALE_R = S at hS hx hy hyS hq1 hq2 hxy ⊢
    set M := min (min (edivFloor (a.lo * SCALE_INT) b.lo) (edivFloor (a.lo * SCALE_INT) b.hi))
                 (min (edivFloor (a.hi * SCALE_INT) b.lo) (edivFloor (a.hi * SCALE_INT) b.hi))
    have hm1 : (M : ℝ) ≤ (edivFloor (a.lo * SCALE_INT) b.lo : ℝ) :=
      Int.cast_le.mpr (le_trans (min_le_left _ _) (min_le_left _ _))
    have hm2 : (M : ℝ) ≤ (edivFloor (a.lo * SCALE_INT) b.hi : ℝ) :=
      Int.cast_le.mpr (le_trans (min_le_left _ _) (min_le_right _ _))
    by_cases hM : 0 ≤ (M : ℝ)
    · have h1 : (M : ℝ) * (y * S) ≤ (edivFloor (a.lo * SCALE_INT) b.hi : ℝ) * (b.hi : ℝ) := by
        nlinarith [hy.2]
      nlinarith [hx.1]
    · have h1 : (M : ℝ) * (y * S) ≤ (edivFloor (a.lo * SCALE_INT) b.lo : ℝ) * (b.lo : ℝ) := by
        nlinarith [hy.1]
      nlinarith [hx.1]
  · have hq3 := real_le_edivCeil (a.hi * SCALE_INT) b.lo hpos
    have hq4 := real_le_edivCeil (a.hi * SCALE_INT) b.hi hbhi
    rw [Int.cast_mul, scale_int_cast] at hq3 hq4
    have hxy : (x / y) * SCALE_R * (y * SCALE_R) = (x * SCALE_R) * SCALE_R := by
      field_simp
    generalize SCALE_R = S at hS hx hy hyS hq3 hq4 hxy ⊢
    set M := max (max (edivCeil (a.lo * SCALE_INT) b.lo) (edivCeil (a.lo * SCALE_INT) b.hi))
                 (max (edivCeil (a.hi * SCALE_INT) b.lo) (edivCeil (a.hi * SCALE_INT) b.hi))
    have hm3 : (edivCeil (a.hi * SCALE_INT) b.lo : ℝ) ≤ (M : ℝ) :=
      Int.cast_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _))
    have hm4 : (edivCeil (a.hi * SCALE_INT) b.hi : ℝ) ≤ (M : ℝ) :=
      Int.cast_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _))
    by_cases hM : 0 ≤ (M : ℝ)
    · have h1 : (edivCeil (a.hi * SCALE_INT) b.lo : ℝ) * (b.lo : ℝ) ≤ (M : ℝ) * (y * S) := by
        nlinarith [hy.1]
      nlinarith [hx.2]
    · have h1 : (edivCeil (a.hi * SCALE_INT) b.hi : ℝ) * (b.hi : ℝ) ≤ (M : ℝ) * (y * S) := by
        nlinarith [hy.2]
      nlinarith [hx.2]

lemma DIv.mem_sqrtPos {a out : DIv} {x : ℝ}
    (hx : a.Mem x) (hsq : a.sqrtPos = some out) :
    0 < x ∧ out.Mem (Real.sqrt x) := by
  unfold DIv.sqrtPos at hsq
  split_ifs at hsq with hpos
  cases hsq
  have hS : (0 : ℝ) < SCALE_R := scale_r_pos
  have halo : (0 : ℝ) < (a.lo : ℝ) := Int.cast_pos.mpr hpos
  have hx_pos : 0 < x := by have h1 := hx.1; generalize SCALE_R = S at hS h1; nlinarith
  have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx_pos)
  have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hlo_nn : 0 ≤ a.lo := le_of_lt hpos
  have hhi_nn : 0 ≤ a.hi := by
    have hle : a.lo ≤ a.hi := Int.cast_le (R := ℝ).mp (le_trans hx.1 hx.2)
    omega
  have hlo_cast : ((a.lo.toNat : Nat) : ℝ) = (a.lo : ℝ) := by
    have h1 : (a.lo.toNat : Int) = a.lo := Int.toNat_of_nonneg hlo_nn
    rw [← Int.cast_natCast, h1]
  have hhi_cast : ((a.hi.toNat : Nat) : ℝ) = (a.hi : ℝ) := by
    have h1 : (a.hi.toNat : Int) = a.hi := Int.toNat_of_nonneg hhi_nn
    rw [← Int.cast_natCast, h1]
  refine ⟨hx_pos, ?_, ?_⟩
  · have hnsq : (Nat.sqrt (a.lo.toNat * SCALE_NAT)) * (Nat.sqrt (a.lo.toNat * SCALE_NAT)) ≤ a.lo.toNat * SCALE_NAT :=
      Nat.sqrt_le (a.lo.toNat * SCALE_NAT)
    have hnsqR : ((Nat.sqrt (a.lo.toNat * SCALE_NAT) : Nat) : ℝ) * ((Nat.sqrt (a.lo.toNat * SCALE_NAT) : Nat) : ℝ) ≤
        (a.lo : ℝ) * SCALE_R := by
      have h' : (((Nat.sqrt (a.lo.toNat * SCALE_NAT)) * (Nat.sqrt (a.lo.toNat * SCALE_NAT)) : Nat) : ℝ) ≤
          ((a.lo.toNat * SCALE_NAT : Nat) : ℝ) := Nat.cast_le.mpr hnsq
      simp only [Nat.cast_mul, hlo_cast, scale_nat_cast] at h'
      exact h'
    have hnn1 : 0 ≤ ((Nat.sqrt (a.lo.toNat * SCALE_NAT) : Nat) : ℝ) := Nat.cast_nonneg _
    have hnn2 : 0 ≤ Real.sqrt x * SCALE_R := mul_nonneg hsqrt_nn (le_of_lt hS)
    have hle : ((Nat.sqrt (a.lo.toNat * SCALE_NAT) : Nat) : ℝ) ≤ Real.sqrt x * SCALE_R := by
      have h1 := hx.1; generalize SCALE_R = S at hS h1 hnsqR hnn2 ⊢
      have hsqS : (Real.sqrt x * S) * (Real.sqrt x * S) = (x * S) * S := by nlinarith [hsqx]
      nlinarith
    simpa [Int.cast_natCast] using hle
  · set nhi := a.hi.toNat * SCALE_NAT
    set rhi0 := Nat.sqrt nhi
    set rhi : Nat := if rhi0 * rhi0 < nhi then rhi0 + 1 else rhi0
    have hhi_nat : nhi ≤ rhi * rhi := by
      dsimp only [rhi]
      split_ifs with hlt
      · exact le_of_lt (Nat.lt_succ_sqrt nhi)
      · exact le_of_not_gt hlt
    have hhi_R : (a.hi : ℝ) * SCALE_R ≤ (rhi : ℝ) * (rhi : ℝ) := by
      have h' : (nhi : ℝ) ≤ ((rhi * rhi : Nat) : ℝ) := Nat.cast_le.mpr hhi_nat
      simp only [nhi, Nat.cast_mul, hhi_cast, scale_nat_cast] at h'
      exact h'
    have hnn1 : 0 ≤ (rhi : ℝ) := Nat.cast_nonneg _
    have hnn2 : 0 ≤ Real.sqrt x * SCALE_R := mul_nonneg hsqrt_nn (le_of_lt hS)
    have hle : Real.sqrt x * SCALE_R ≤ (rhi : ℝ) := by
      have h2 := hx.2; generalize SCALE_R = S at hS h2 hhi_R hnn2 ⊢
      have hsqS : (Real.sqrt x * S) * (Real.sqrt x * S) = (x * S) * S := by nlinarith [hsqx]
      nlinarith
    simpa [Int.cast_natCast] using hle

lemma DIv.mem_checkSqrtPos {a w out : DIv} {x : ℝ}
    (hx : a.Mem x) (hsq : a.checkSqrtPos w = some out) :
    0 < x ∧ out.Mem (Real.sqrt x) := by
  unfold DIv.checkSqrtPos at hsq
  split_ifs at hsq with hcond
  cases hsq
  rcases hcond with ⟨hpos, hwlo_nn, hwlo_sq, hwhi_sq, hwhi_nn⟩
  have hS : (0 : ℝ) < SCALE_R := scale_r_pos
  have halo : (0 : ℝ) < (a.lo : ℝ) := Int.cast_pos.mpr hpos
  have hx_pos : 0 < x := by
    have h1 := hx.1; generalize SCALE_R = S at hS h1; nlinarith
  have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx_pos)
  have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hnnS : 0 ≤ Real.sqrt x * SCALE_R := mul_nonneg hsqrt_nn (le_of_lt hS)
  have hwlo_nnR : (0 : ℝ) ≤ (w.lo : ℝ) := by exact_mod_cast hwlo_nn
  have hwhi_nnR : (0 : ℝ) ≤ (w.hi : ℝ) := by exact_mod_cast hwhi_nn
  have hwlo_sqR : (w.lo : ℝ) * (w.lo : ℝ) ≤ (a.lo : ℝ) * SCALE_R := by
    have h' : ((w.lo * w.lo : Int) : ℝ) ≤ ((a.lo * SCALE_INT : Int) : ℝ) := Int.cast_le.mpr hwlo_sq
    simpa [Int.cast_mul, scale_int_cast] using h'
  have hwhi_sqR : (a.hi : ℝ) * SCALE_R ≤ (w.hi : ℝ) * (w.hi : ℝ) := by
    have h' : ((a.hi * SCALE_INT : Int) : ℝ) ≤ ((w.hi * w.hi : Int) : ℝ) := Int.cast_le.mpr hwhi_sq
    simpa [Int.cast_mul, scale_int_cast] using h'
  refine ⟨hx_pos, ?_, ?_⟩
  · have h1 := hx.1
    generalize SCALE_R = S at hS h1 hnnS hwlo_sqR ⊢
    have hsqS : (Real.sqrt x * S) * (Real.sqrt x * S) = (x * S) * S := by nlinarith [hsqx]
    nlinarith
  · have h2 := hx.2
    generalize SCALE_R = S at hS h2 hnnS hwhi_sqR ⊢
    have hsqS : (Real.sqrt x * S) * (Real.sqrt x * S) = (x * S) * S := by nlinarith [hsqx]
    nlinarith

lemma DIv.pos_of_lo_pos {a : DIv} {x : ℝ} (hx : a.Mem x) (h : 0 < a.lo) : 0 < x := by
  have hS := scale_r_pos
  have hlo : (0 : ℝ) < (a.lo : ℝ) := Int.cast_pos.mpr h
  have h1 := hx.1
  generalize SCALE_R = S at hS h1
  nlinarith

lemma DIv.neg_of_hi_neg {a : DIv} {x : ℝ} (hx : a.Mem x) (h : a.hi < 0) : x < 0 := by
  have hS := scale_r_pos
  have hhi : (a.hi : ℝ) < (0 : ℝ) := Int.cast_lt_zero.mpr h
  have h2 := hx.2
  generalize SCALE_R = S at hS h2
  nlinarith

lemma DIv.ne_of_disjoint {a b : DIv} {x y : ℝ}
    (hx : a.Mem x) (hy : b.Mem y) (hd : DIv.disjoint a b = true) : x ≠ y := by
  unfold DIv.disjoint at hd
  rw [decide_eq_true_eq] at hd
  intro hxy
  subst hxy
  rcases hd with h1 | h2
  · have h1R : (a.hi : ℝ) < (b.lo : ℝ) := Int.cast_lt.mpr h1
    linarith [hx.2, hy.1]
  · have h2R : (b.hi : ℝ) < (a.lo : ℝ) := Int.cast_lt.mpr h2
    linarith [hy.2, hx.1]

-- =========================================================================
-- 3D Dyadic Vector Arithmetic (`DVec3`)
-- =========================================================================

abbrev R3 := ℝ × ℝ × ℝ

structure DVec3 where
  x : DIv
  y : DIv
  z : DIv
  deriving DecidableEq, Repr

def DVec3.Mem (v : DVec3) (p : R3) : Prop :=
  v.x.Mem p.1 ∧ v.y.Mem p.2.1 ∧ v.z.Mem p.2.2

def DVec3.add (a b : DVec3) : DVec3 := ⟨a.x.add b.x, a.y.add b.y, a.z.add b.z⟩
def DVec3.sub (a b : DVec3) : DVec3 := ⟨a.x.sub b.x, a.y.sub b.y, a.z.sub b.z⟩
def DVec3.scale (a : DVec3) (s : DIv) : DVec3 := ⟨a.x.mul s, a.y.mul s, a.z.mul s⟩
def DVec3.dot (a b : DVec3) : DIv := (a.x.mul b.x).add ((a.y.mul b.y).add (a.z.mul b.z))
def DVec3.cross (a b : DVec3) : DVec3 :=
  ⟨(a.y.mul b.z).sub (a.z.mul b.y),
   (a.z.mul b.x).sub (a.x.mul b.z),
   (a.x.mul b.y).sub (a.y.mul b.x)⟩

def DVec3.disjoint (a b : DVec3) : Bool :=
  a.x.disjoint b.x || a.y.disjoint b.y || a.z.disjoint b.z

lemma DVec3.ne_of_disjoint {a b : DVec3} {p q : R3}
    (hp : a.Mem p) (hq : b.Mem q) (hd : DVec3.disjoint a b = true) : p ≠ q := by
  unfold DVec3.disjoint at hd
  simp only [Bool.or_eq_true] at hd
  intro hpq
  subst hpq
  rcases hd with (h1 | h2) | h3
  · exact DIv.ne_of_disjoint hp.1 hq.1 h1 rfl
  · exact DIv.ne_of_disjoint hp.2.1 hq.2.1 h2 rfl
  · exact DIv.ne_of_disjoint hp.2.2 hq.2.2 h3 rfl

end SpatialG160

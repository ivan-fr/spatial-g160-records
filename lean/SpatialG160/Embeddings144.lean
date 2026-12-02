import SpatialG160.WitnessBoxes

/-!
# Certified Existence and Distinctness of 144 Real Spatial Embeddings of $G_{160}$

Bridges the pure-kernel dyadic box certificate `WitnessBoxes` to exact real analysis over `ℝ`:
1. Proves soundness of `evalBranchDIvW` against the exact real 3-sphere branch map `embReal`.
2. Applies `intermediate_value_Icc` / `intermediate_value_Icc'` on all 72 certified brackets to
   obtain 72 exact normalized embeddings with `z₇ > 0`, pairwise distinct via `embOf_disjoint_lt`.
3. Reflects across `z = 0` (`reflectZ`) to obtain 72 additional normalized embeddings with `z₇ < 0`,
   disjoint from the first 72, proving `g160_has_144_real_embeddings`.
-/

namespace SpatialG160

-- =========================================================================
-- Exact real-valued branch evaluator matching `evalBranchDIvW`
-- =========================================================================

noncomputable def y7R : ℝ := (4155 : ℝ) / 58
noncomputable def r7SqR : ℝ := (1250950519 : ℝ) / 3364
noncomputable def r7R : ℝ := Real.sqrt r7SqR

noncomputable def p7Real (t : ℝ) : R3 :=
  (r7R * ((1 - t * t) / (1 + t * t)), y7R, r7R * ((t + t) / (1 + t * t)))

def sVal (b : Bool) : ℝ := if b then 1 else -1

lemma sVal_sq (b : Bool) : sVal b * sVal b = 1 := by
  cases b <;> norm_num [sVal]

-- Irreducible wrappers prevent exponential unfolding of 4-deep `intersect3Spheres` in `whnf`.
@[irreducible] noncomputable def p4Real (t : ℝ) (b : Nat) : R3 :=
  intersect3Spheres baseP1 ((386 : ℝ) * 386) baseP3 ((375 : ℝ) * 375) (p7Real t) ((717 : ℝ) * 717) (sVal (branchS4 b))

@[irreducible] noncomputable def p5Real (t : ℝ) (b : Nat) : R3 :=
  intersect3Spheres baseP1 ((260 : ℝ) * 260) (p4Real t b) ((427 : ℝ) * 427) (p7Real t) ((651 : ℝ) * 651) (sVal (branchS5 b))

@[irreducible] noncomputable def p6Real (t : ℝ) (b : Nat) : R3 :=
  intersect3Spheres baseP1 ((118 : ℝ) * 118) baseP2 ((57 : ℝ) * 57) (p5Real t b) ((265 : ℝ) * 265) (sVal (branchS6 b))

@[irreducible] noncomputable def p8Real (t : ℝ) (b : Nat) : R3 :=
  intersect3Spheres baseP2 ((55 : ℝ) * 55) (p6Real t b) ((27 : ℝ) * 27) (p7Real t) ((610 : ℝ) * 610) (sVal (branchS8 b))

lemma p4Real_eq (t : ℝ) (b : Nat) :
    p4Real t b = intersect3Spheres baseP1 ((386 : ℝ) * 386) baseP3 ((375 : ℝ) * 375) (p7Real t) ((717 : ℝ) * 717) (sVal (branchS4 b)) := by
  unfold p4Real; rfl

lemma p5Real_eq (t : ℝ) (b : Nat) :
    p5Real t b = intersect3Spheres baseP1 ((260 : ℝ) * 260) (p4Real t b) ((427 : ℝ) * 427) (p7Real t) ((651 : ℝ) * 651) (sVal (branchS5 b)) := by
  unfold p5Real; rfl

lemma p6Real_eq (t : ℝ) (b : Nat) :
    p6Real t b = intersect3Spheres baseP1 ((118 : ℝ) * 118) baseP2 ((57 : ℝ) * 57) (p5Real t b) ((265 : ℝ) * 265) (sVal (branchS6 b)) := by
  unfold p6Real; rfl

lemma p8Real_eq (t : ℝ) (b : Nat) :
    p8Real t b = intersect3Spheres baseP2 ((55 : ℝ) * 55) (p6Real t b) ((27 : ℝ) * 27) (p7Real t) ((610 : ℝ) * 610) (sVal (branchS8 b)) := by
  unfold p8Real; rfl

noncomputable def embReal (t : ℝ) (b : Nat) (i : Fin 8) : R3 :=
  match i.val with
  | 0 => baseP1
  | 1 => baseP2
  | 2 => baseP3
  | 3 => p4Real t b
  | 4 => p5Real t b
  | 5 => p6Real t b
  | 6 => p7Real t
  | _ => p8Real t b

noncomputable def branchRes (t : ℝ) (b : Nat) : ℝ :=
  distSq (p5Real t b) (p8Real t b) - ((260 : ℝ) * 260)

def EmbBox.Mem (eb : EmbBox) (E : Fin 8 → R3) : Prop :=
  eb.p4.Mem (E 3) ∧ eb.p5.Mem (E 4) ∧ eb.p6.Mem (E 5) ∧ eb.p7.Mem (E 6) ∧ eb.p8.Mem (E 7)

lemma EmbBox.ne_of_disjoint {a b : EmbBox} {E1 E2 : Fin 8 → R3}
    (h1 : a.Mem E1) (h2 : b.Mem E2) (hd : EmbBox.disjoint a b = true) : E1 ≠ E2 := by
  unfold EmbBox.disjoint at hd
  simp only [Bool.or_eq_true] at hd
  intro hEq
  subst hEq
  rcases hd with (((h4 | h5) | h6) | h7) | h8
  · exact DVec3.ne_of_disjoint h1.1 h2.1 h4 rfl
  · exact DVec3.ne_of_disjoint h1.2.1 h2.2.1 h5 rfl
  · exact DVec3.ne_of_disjoint h1.2.2.1 h2.2.2.1 h6 rfl
  · exact DVec3.ne_of_disjoint h1.2.2.2.1 h2.2.2.2.1 h7 rfl
  · exact DVec3.ne_of_disjoint h1.2.2.2.2 h2.2.2.2.2 h8 rfl

-- =========================================================================
-- Base triangle & circle identities
-- =========================================================================

lemma r7SqR_pos : (0 : ℝ) < r7SqR := by
  unfold r7SqR; norm_num

lemma r7R_pos : (0 : ℝ) < r7R :=
  Real.sqrt_pos.mpr r7SqR_pos

lemma r7R_sq : r7R * r7R = r7SqR :=
  Real.mul_self_sqrt (le_of_lt r7SqR_pos)

lemma p7Real_z_pos {t : ℝ} (ht : 0 < t) : 0 < (p7Real t).2.2 := by
  unfold p7Real
  dsimp only
  have hden : (0 : ℝ) < 1 + t * t := by nlinarith
  exact mul_pos r7R_pos (div_pos (by linarith) hden)

lemma distSq_p2_p7 (t : ℝ) : distSq baseP2 (p7Real t) = (614 : ℝ) ^ 2 := by
  unfold distSq vdot vsub baseP2 p7Real
  dsimp only
  have hden : (1 : ℝ) + t * t ≠ 0 := by nlinarith
  have hunit : ((1 - t * t) / (1 + t * t)) ^ 2 + ((t + t) / (1 + t * t)) ^ 2 = 1 := by
    field_simp
    ring
  have h1 : (0 - r7R * ((1 - t * t) / (1 + t * t))) * (0 - r7R * ((1 - t * t) / (1 + t * t))) +
      ((0 - y7R) * (0 - y7R) + (0 - r7R * ((t + t) / (1 + t * t))) * (0 - r7R * ((t + t) / (1 + t * t)))) =
      (r7R * r7R) * (((1 - t * t) / (1 + t * t)) ^ 2 + ((t + t) / (1 + t * t)) ^ 2) + y7R * y7R := by
    ring
  rw [h1, hunit, mul_one, r7R_sq]
  unfold r7SqR y7R
  norm_num

lemma distSq_p3_p7 (t : ℝ) : distSq baseP3 (p7Real t) = (610 : ℝ) ^ 2 := by
  unfold distSq vdot vsub baseP3 p7Real
  dsimp only
  have hden : (1 : ℝ) + t * t ≠ 0 := by nlinarith
  have hunit : ((1 - t * t) / (1 + t * t)) ^ 2 + ((t + t) / (1 + t * t)) ^ 2 = 1 := by
    field_simp
    ring
  have h1 : (0 - r7R * ((1 - t * t) / (1 + t * t))) * (0 - r7R * ((1 - t * t) / (1 + t * t))) +
      ((87 - y7R) * (87 - y7R) + (0 - r7R * ((t + t) / (1 + t * t))) * (0 - r7R * ((t + t) / (1 + t * t)))) =
      (r7R * r7R) * (((1 - t * t) / (1 + t * t)) ^ 2 + ((t + t) / (1 + t * t)) ^ 2) + (87 - y7R) * (87 - y7R) := by
    ring
  rw [h1, hunit, mul_one, r7R_sq]
  unfold r7SqR y7R
  norm_num

lemma distSq_symm (a b : R3) : distSq a b = distSq b a := by
  unfold distSq vdot vsub; ring

-- =========================================================================
-- Soundness of `evalBranchDIvW`
-- =========================================================================

lemma r7W_mem : r7W.Mem r7R := by
  have hr := checkR7_true
  unfold checkR7 at hr
  cases h : r7SqDIv.checkSqrtPos r7W with
  | none => simp [h] at hr
  | some w =>
    have hw : w = r7W := by
      unfold DIv.checkSqrtPos at h
      split_ifs at h
      exact (Option.some.inj h).symm
    subst hw
    have hsq : r7SqDIv.Mem r7SqR := by
      simpa [r7SqDIv, r7SqR] using DIv.mem_ofFrac 1250950519 3364 (by decide)
    exact (DIv.mem_checkSqrtPos hsq h).2

private lemma p1DIv_mem : p1DIv.Mem baseP1 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [p1DIv, baseP1] using DIv.mem_ofFrac 2520 29 (by decide)
  · simpa [p1DIv, baseP1] using DIv.mem_ofFrac 2400 29 (by decide)
  · simpa [p1DIv, baseP1] using DIv.mem_ofInt 0

private lemma p2DIv_mem : p2DIv.Mem baseP2 :=
  ⟨by simpa [p2DIv, baseP2] using DIv.mem_ofInt 0,
   by simpa [p2DIv, baseP2] using DIv.mem_ofInt 0,
   by simpa [p2DIv, baseP2] using DIv.mem_ofInt 0⟩

private lemma p3DIv_mem : p3DIv.Mem baseP3 :=
  ⟨by simpa [p3DIv, baseP3] using DIv.mem_ofInt 0,
   by simpa [p3DIv, baseP3] using DIv.mem_ofInt 87,
   by simpa [p3DIv, baseP3] using DIv.mem_ofInt 0⟩

private lemma y7DIv_mem : y7DIv.Mem y7R := by
  simpa [y7DIv, y7R] using DIv.mem_ofFrac 4155 58 (by decide)

private lemma l2_5_mem  : l2_5.Mem  ((386 : ℝ) * 386) := by unfold l2_5;  convert DIv.mem_ofInt (386 * 386) using 1; norm_num
private lemma l2_6_mem  : l2_6.Mem  ((375 : ℝ) * 375) := by unfold l2_6;  convert DIv.mem_ofInt (375 * 375) using 1; norm_num
private lemma l2_7_mem  : l2_7.Mem  ((717 : ℝ) * 717) := by unfold l2_7;  convert DIv.mem_ofInt (717 * 717) using 1; norm_num
private lemma l2_8_mem  : l2_8.Mem  ((260 : ℝ) * 260) := by unfold l2_8;  convert DIv.mem_ofInt (260 * 260) using 1; norm_num
private lemma l2_9_mem  : l2_9.Mem  ((427 : ℝ) * 427) := by unfold l2_9;  convert DIv.mem_ofInt (427 * 427) using 1; norm_num
private lemma l2_10_mem : l2_10.Mem ((651 : ℝ) * 651) := by unfold l2_10; convert DIv.mem_ofInt (651 * 651) using 1; norm_num
private lemma l2_11_mem : l2_11.Mem ((118 : ℝ) * 118) := by unfold l2_11; convert DIv.mem_ofInt (118 * 118) using 1; norm_num
private lemma l2_12_mem : l2_12.Mem ((57 : ℝ) * 57)   := by unfold l2_12; convert DIv.mem_ofInt (57 * 57)   using 1; norm_num
private lemma l2_13_mem : l2_13.Mem ((265 : ℝ) * 265) := by unfold l2_13; convert DIv.mem_ofInt (265 * 265) using 1; norm_num
private lemma l2_14_mem : l2_14.Mem ((55 : ℝ) * 55)   := by unfold l2_14; convert DIv.mem_ofInt (55 * 55)   using 1; norm_num
private lemma l2_15_mem : l2_15.Mem ((27 : ℝ) * 27)   := by unfold l2_15; convert DIv.mem_ofInt (27 * 27)   using 1; norm_num
private lemma l2_16_mem : l2_16.Mem ((610 : ℝ) * 610) := by unfold l2_16; convert DIv.mem_ofInt (610 * 610) using 1; norm_num
private lemma l2_17_mem : l2_17.Mem ((260 : ℝ) * 260) := by unfold l2_17; convert DIv.mem_ofInt (260 * 260) using 1; norm_num

/-- All non-degeneracy inequalities along the 4-step 3-sphere branch at parameter `t`. -/
structure BranchValid (t : ℝ) (b : Nat) : Prop where
  ht : 0 < t
  d2_4 : 0 < i3sD2 baseP1 baseP3
  j2_4 : 0 < i3sJ2 baseP1 baseP3 (p7Real t)
  z2_4 : 0 < i3sZ2 baseP1 ((386 : ℝ) * 386) baseP3 ((375 : ℝ) * 375) (p7Real t) ((717 : ℝ) * 717)
  d2_5 : 0 < i3sD2 baseP1 (p4Real t b)
  j2_5 : 0 < i3sJ2 baseP1 (p4Real t b) (p7Real t)
  z2_5 : 0 < i3sZ2 baseP1 ((260 : ℝ) * 260) (p4Real t b) ((427 : ℝ) * 427) (p7Real t) ((651 : ℝ) * 651)
  d2_6 : 0 < i3sD2 baseP1 baseP2
  j2_6 : 0 < i3sJ2 baseP1 baseP2 (p5Real t b)
  z2_6 : 0 < i3sZ2 baseP1 ((118 : ℝ) * 118) baseP2 ((57 : ℝ) * 57) (p5Real t b) ((265 : ℝ) * 265)
  d2_8 : 0 < i3sD2 baseP2 (p6Real t b)
  j2_8 : 0 < i3sJ2 baseP2 (p6Real t b) (p7Real t)
  z2_8 : 0 < i3sZ2 baseP2 ((55 : ℝ) * 55) (p6Real t b) ((27 : ℝ) * 27) (p7Real t) ((610 : ℝ) * 610)

lemma evalBranchDIvW_sound {tI valI : DIv} {b : Nat} {bw : BranchSqrtW} {eb : EmbBox} {t : ℝ}
    (htI : tI.Mem t)
    (heq : evalBranchDIvW tI b bw = some (valI, eb)) :
    BranchValid t b ∧ valI.Mem (branchRes t b) ∧ eb.Mem (embReal t b) := by
  unfold evalBranchDIvW at heq
  split_ifs at heq with hle
  have ht_pos : 0 < t := DIv.pos_of_lo_pos htI (by omega)
  have h1M : oneDIv.Mem (1 : ℝ) := by simpa [oneDIv] using DIv.mem_ofInt 1
  have ht2M : tI.sq.Mem (t * t) := DIv.mem_sq htI
  have hdenM : (oneDIv.add tI.sq).Mem (1 + t * t) := DIv.mem_add h1M ht2M
  cases hct : (oneDIv.sub tI.sq).divPos (oneDIv.add tI.sq) with
  | none => simp [hct] at heq
  | some ctI =>
    cases hst : (tI.add tI).divPos (oneDIv.add tI.sq) with
    | none => simp [hct, hst] at heq
    | some stI =>
      simp only [hct, hst] at heq
      have hctM : ctI.Mem ((1 - t * t) / (1 + t * t)) :=
        (DIv.mem_divPos (DIv.mem_sub h1M ht2M) hdenM hct).2
      have hstM : stI.Mem ((t + t) / (1 + t * t)) :=
        (DIv.mem_divPos (DIv.mem_add htI htI) hdenM hst).2
      have hp7M : (DVec3.mk (r7W.mul ctI) y7DIv (r7W.mul stI)).Mem (p7Real t) :=
        ⟨DIv.mem_mul r7W_mem hctM, y7DIv_mem, DIv.mem_mul r7W_mem hstM⟩
      cases hp4 : i3sDIvW p1DIv l2_5 p3DIv l2_6 ⟨r7W.mul ctI, y7DIv, r7W.mul stI⟩ l2_7 (branchS4 b) bw.w4 with
      | none => simp [hp4] at heq
      | some p4I =>
        simp only [hp4] at heq
        have ⟨hd4, hj4, hz4, hp4M0⟩ := i3sDIvW_sound p1DIv_mem p3DIv_mem hp7M
          l2_5_mem l2_6_mem l2_7_mem hp4
        have hp4M : p4I.Mem (p4Real t b) := by rw [p4Real_eq]; exact hp4M0
        cases hp5 : i3sDIvW p1DIv l2_8 p4I l2_9 ⟨r7W.mul ctI, y7DIv, r7W.mul stI⟩ l2_10 (branchS5 b) bw.w5 with
        | none => simp [hp5] at heq
        | some p5I =>
          simp only [hp5] at heq
          have ⟨hd5, hj5, hz5, hp5M0⟩ := i3sDIvW_sound p1DIv_mem hp4M hp7M
            l2_8_mem l2_9_mem l2_10_mem hp5
          have hp5M : p5I.Mem (p5Real t b) := by rw [p5Real_eq]; exact hp5M0
          cases hp6 : i3sDIvW p1DIv l2_11 p2DIv l2_12 p5I l2_13 (branchS6 b) bw.w6 with
          | none => simp [hp6] at heq
          | some p6I =>
            simp only [hp6] at heq
            have ⟨hd6, hj6, hz6, hp6M0⟩ := i3sDIvW_sound p1DIv_mem p2DIv_mem hp5M
              l2_11_mem l2_12_mem l2_13_mem hp6
            have hp6M : p6I.Mem (p6Real t b) := by rw [p6Real_eq]; exact hp6M0
            cases hp8 : i3sDIvW p2DIv l2_14 p6I l2_15 ⟨r7W.mul ctI, y7DIv, r7W.mul stI⟩ l2_16 (branchS8 b) bw.w8 with
            | none => simp [hp8] at heq
            | some p8I =>
              simp only [hp8, Option.some.injEq, Prod.mk.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩
              have ⟨hd8, hj8, hz8, hp8M0⟩ := i3sDIvW_sound p2DIv_mem hp6M hp7M
                l2_14_mem l2_15_mem l2_16_mem hp8
              have hp8M : p8I.Mem (p8Real t b) := by rw [p8Real_eq]; exact hp8M0
              have hdiffM := DVec3.mem_sub hp5M hp8M
              have hvalM : (((p5I.sub p8I).dot (p5I.sub p8I)).sub l2_17).Mem (branchRes t b) := by
                unfold branchRes distSq
                exact DIv.mem_sub (DVec3.mem_dot hdiffM hdiffM) l2_17_mem
              refine ⟨⟨ht_pos, hd4, hj4, hz4, hd5, hj5, hz5, hd6, hj6, hz6, hd8, hj8, hz8⟩, hvalM, ?_⟩
              exact ⟨hp4M, hp5M, hp6M, hp7M, hp8M⟩

-- =========================================================================
-- Continuity & exact embedding property at a root of `branchRes`
-- =========================================================================

lemma p7Real_continuousOn (S : Set ℝ) : ContinuousOn p7Real S := by
  have hden : ContinuousOn (fun t : ℝ => 1 + t * t) S :=
    continuousOn_const.add (continuousOn_id.mul continuousOn_id)
  have hne : ∀ t ∈ S, (1 : ℝ) + t * t ≠ 0 := fun t _ => by nlinarith
  have hct : ContinuousOn (fun t : ℝ => r7R * ((1 - t * t) / (1 + t * t))) S :=
    continuousOn_const.mul ((continuousOn_const.sub (continuousOn_id.mul continuousOn_id)).div hden hne)
  have hst : ContinuousOn (fun t : ℝ => r7R * ((t + t) / (1 + t * t))) S :=
    continuousOn_const.mul ((continuousOn_id.add continuousOn_id).div hden hne)
  exact hct.prodMk (continuousOn_const.prodMk hst)

lemma branchRes_continuousOn {S : Set ℝ} {b : Nat} (hv : ∀ t ∈ S, BranchValid t b) :
    ContinuousOn (fun t => branchRes t b) S := by
  have hp7 := p7Real_continuousOn S
  have hp4 : ContinuousOn (fun t => p4Real t b) S := by
    have h := intersect3Spheres_continuousOn ((386 : ℝ) * 386) ((375 : ℝ) * 375) ((717 : ℝ) * 717)
      (sVal (branchS4 b)) continuousOn_const continuousOn_const hp7
      (fun t ht => (hv t ht).d2_4) (fun t ht => (hv t ht).j2_4)
    simpa only [← p4Real_eq] using h
  have hp5 : ContinuousOn (fun t => p5Real t b) S := by
    have h := intersect3Spheres_continuousOn ((260 : ℝ) * 260) ((427 : ℝ) * 427) ((651 : ℝ) * 651)
      (sVal (branchS5 b)) continuousOn_const hp4 hp7
      (fun t ht => (hv t ht).d2_5) (fun t ht => (hv t ht).j2_5)
    simpa only [← p5Real_eq] using h
  have hp6 : ContinuousOn (fun t => p6Real t b) S := by
    have h := intersect3Spheres_continuousOn ((118 : ℝ) * 118) ((57 : ℝ) * 57) ((265 : ℝ) * 265)
      (sVal (branchS6 b)) continuousOn_const continuousOn_const hp5
      (fun t ht => (hv t ht).d2_6) (fun t ht => (hv t ht).j2_6)
    simpa only [← p6Real_eq] using h
  have hp8 : ContinuousOn (fun t => p8Real t b) S := by
    have h := intersect3Spheres_continuousOn ((55 : ℝ) * 55) ((27 : ℝ) * 27) ((610 : ℝ) * 610)
      (sVal (branchS8 b)) continuousOn_const hp6 hp7
      (fun t ht => (hv t ht).d2_8) (fun t ht => (hv t ht).j2_8)
    simpa only [← p8Real_eq] using h
  have hdiff := continuousOn_vsub hp5 hp8
  exact (continuousOn_vdot hdiff hdiff).sub continuousOn_const

lemma embReal_isNormalized {t : ℝ} {b : Nat} (hv : BranchValid t b) (hres : branchRes t b = 0) :
    IsNormalizedEmbedding (embReal t b) := by
  have h4 := intersect3Spheres_spec baseP1 ((386 : ℝ) * 386) baseP3 ((375 : ℝ) * 375) (p7Real t) ((717 : ℝ) * 717)
    (sVal (branchS4 b)) hv.d2_4 hv.j2_4 (le_of_lt hv.z2_4) (sVal_sq _)
  have h5 := intersect3Spheres_spec baseP1 ((260 : ℝ) * 260) (p4Real t b) ((427 : ℝ) * 427) (p7Real t) ((651 : ℝ) * 651)
    (sVal (branchS5 b)) hv.d2_5 hv.j2_5 (le_of_lt hv.z2_5) (sVal_sq _)
  have h6 := intersect3Spheres_spec baseP1 ((118 : ℝ) * 118) baseP2 ((57 : ℝ) * 57) (p5Real t b) ((265 : ℝ) * 265)
    (sVal (branchS6 b)) hv.d2_6 hv.j2_6 (le_of_lt hv.z2_6) (sVal_sq _)
  have h8 := intersect3Spheres_spec baseP2 ((55 : ℝ) * 55) (p6Real t b) ((27 : ℝ) * 27) (p7Real t) ((610 : ℝ) * 610)
    (sVal (branchS8 b)) hv.d2_8 hv.j2_8 (le_of_lt hv.z2_8) (sVal_sq _)
  rw [← p4Real_eq] at h4
  rw [← p5Real_eq] at h5
  rw [← p6Real_eq] at h6
  rw [← p8Real_eq] at h8
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro e
  fin_cases e
  · simp only [G160Edges, witnessLen, embReal, baseP1, baseP2, distSq, vdot, vsub]; norm_num
  · simp only [G160Edges, witnessLen, embReal, baseP1, baseP3, distSq, vdot, vsub]; norm_num
  · simp only [G160Edges, witnessLen, embReal, baseP2, baseP3, distSq, vdot, vsub]; norm_num
  · simpa [G160Edges, witnessLen, embReal] using distSq_p2_p7 t
  · simpa [G160Edges, witnessLen, embReal] using distSq_p3_p7 t
  · change distSq baseP1 (p4Real t b) = (386 : ℝ) ^ 2; rw [distSq_symm, h4.1]; norm_num
  · change distSq baseP3 (p4Real t b) = (375 : ℝ) ^ 2; rw [distSq_symm, h4.2.1]; norm_num
  · change distSq (p4Real t b) (p7Real t) = (717 : ℝ) ^ 2; rw [h4.2.2]; norm_num
  · change distSq baseP1 (p5Real t b) = (260 : ℝ) ^ 2; rw [distSq_symm, h5.1]; norm_num
  · change distSq (p4Real t b) (p5Real t b) = (427 : ℝ) ^ 2; rw [distSq_symm, h5.2.1]; norm_num
  · change distSq (p5Real t b) (p7Real t) = (651 : ℝ) ^ 2; rw [h5.2.2]; norm_num
  · change distSq baseP1 (p6Real t b) = (118 : ℝ) ^ 2; rw [distSq_symm, h6.1]; norm_num
  · change distSq baseP2 (p6Real t b) = (57 : ℝ) ^ 2; rw [distSq_symm, h6.2.1]; norm_num
  · change distSq (p5Real t b) (p6Real t b) = (265 : ℝ) ^ 2; rw [distSq_symm, h6.2.2]; norm_num
  · change distSq baseP2 (p8Real t b) = (55 : ℝ) ^ 2; rw [distSq_symm, h8.1]; norm_num
  · change distSq (p6Real t b) (p8Real t b) = (27 : ℝ) ^ 2; rw [distSq_symm, h8.2.1]; norm_num
  · change distSq (p7Real t) (p8Real t b) = (610 : ℝ) ^ 2; rw [distSq_symm, h8.2.2]; norm_num
  · change distSq (p5Real t b) (p8Real t b) = (260 : ℝ) ^ 2
    unfold branchRes at hres
    linarith

-- =========================================================================
-- IVT root extraction for each certified box
-- =========================================================================

lemma mem_endpoint_div (n : Int) : (DIv.mk n n).Mem ((n : ℝ) / SCALE_R) := by
  unfold DIv.Mem
  have hS : SCALE_R ≠ 0 := ne_of_gt scale_r_pos
  rw [div_mul_cancel₀ _ hS]
  exact ⟨le_rfl, le_rfl⟩

lemma mem_Icc_div {lo hi : Int} {t : ℝ}
    (ht : t ∈ Set.Icc ((lo : ℝ) / SCALE_R) ((hi : ℝ) / SCALE_R)) :
    (DIv.mk lo hi).Mem t := by
  unfold DIv.Mem
  have hS : (0 : ℝ) < SCALE_R := scale_r_pos
  rcases ht with ⟨h1, h2⟩
  constructor
  · exact (div_le_iff₀ hS).mp h1
  · exact (le_div_iff₀ hS).mp h2

lemma exists_embedding_of_checkOneBox {rb : RootBox} {eb : EmbBox}
    (hchk : checkOneBox rb = some eb) :
    ∃ E : Fin 8 → R3, IsNormalizedEmbedding E ∧ 0 < (E 6).2.2 ∧ eb.Mem E := by
  unfold checkOneBox at hchk
  split_ifs at hchk with hdom
  have hdom' : 0 < rb.tLo ∧ rb.tLo < rb.tHi := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hdom
    exact hdom
  cases hlo : evalBranchDIvW ⟨rb.tLo, rb.tLo⟩ rb.branch rb.wLo with
  | none => simp [hlo] at hchk
  | some pLo =>
    rcases pLo with ⟨vLo, _⟩
    cases hhi : evalBranchDIvW ⟨rb.tHi, rb.tHi⟩ rb.branch rb.wHi with
    | none => simp [hlo, hhi] at hchk
    | some pHi =>
      rcases pHi with ⟨vHi, _⟩
      cases hall : evalBranchDIvW ⟨rb.tLo, rb.tHi⟩ rb.branch rb.wAll with
      | none => simp [hlo, hhi, hall] at hchk
      | some pAll =>
        rcases pAll with ⟨_, eb'⟩
        simp only [hlo, hhi, hall] at hchk
        split_ifs at hchk with hsgn
        have heb : eb' = eb := Option.some.inj hchk
        subst heb
        set a : ℝ := (rb.tLo : ℝ) / SCALE_R
        set c : ℝ := (rb.tHi : ℝ) / SCALE_R
        have hac : a ≤ c := by
          apply div_le_div_of_nonneg_right _ (le_of_lt scale_r_pos)
          exact Int.cast_le.mpr (le_of_lt hdom'.2)
        have hvAll : ∀ t ∈ Set.Icc a c, BranchValid t rb.branch ∧ eb'.Mem (embReal t rb.branch) := by
          intro t ht
          have h := evalBranchDIvW_sound (mem_Icc_div ht) hall
          exact ⟨h.1, h.2.2⟩
        have hcont : ContinuousOn (fun t => branchRes t rb.branch) (Set.Icc a c) :=
          branchRes_continuousOn (fun t ht => (hvAll t ht).1)
        have hfaM := (evalBranchDIvW_sound (mem_endpoint_div rb.tLo) hlo).2.1
        have hfcM := (evalBranchDIvW_sound (mem_endpoint_div rb.tHi) hhi).2.1
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsgn
        have hex : ∃ t ∈ Set.Icc a c, branchRes t rb.branch = 0 := by
          rcases hsgn with ⟨hlo_neg, hhi_pos⟩ | ⟨hlo_pos, hhi_neg⟩
          · have hfa : branchRes a rb.branch < 0 := DIv.neg_of_hi_neg hfaM hlo_neg
            have hfc : 0 < branchRes c rb.branch := DIv.pos_of_lo_pos hfcM hhi_pos
            exact intermediate_value_Icc hac hcont ⟨le_of_lt hfa, le_of_lt hfc⟩
          · have hfa : 0 < branchRes a rb.branch := DIv.pos_of_lo_pos hfaM hlo_pos
            have hfc : branchRes c rb.branch < 0 := DIv.neg_of_hi_neg hfcM hhi_neg
            exact intermediate_value_Icc' hac hcont ⟨le_of_lt hfc, le_of_lt hfa⟩
        rcases hex with ⟨t, htIcc, hres⟩
        have ⟨hv, hmem⟩ := hvAll t htIcc
        exact ⟨embReal t rb.branch, embReal_isNormalized hv hres, p7Real_z_pos hv.ht, hmem⟩

-- =========================================================================
-- 72 positive-z7 embeddings + 72 reflected embeddings = 144 distinct embeddings!
-- =========================================================================

theorem g160_has_72_pos_embeddings :
    ∃ embPos : Fin 72 → (Fin 8 → R3),
      Function.Injective embPos ∧
      (∀ k, IsNormalizedEmbedding (embPos k)) ∧
      (∀ k, 0 < (embPos k 6).2.2) := by
  have hex : ∀ k : Fin 72, ∃ E : Fin 8 → R3,
      IsNormalizedEmbedding E ∧ 0 < (E 6).2.2 ∧ (embOf k).Mem E :=
    fun k => exists_embedding_of_checkOneBox (boxOf_ok k)
  choose embPos hnorm hz hmem using hex
  refine ⟨embPos, ?_, hnorm, hz⟩
  intro i j hEq
  by_contra hne
  have hlt_or : i.val < j.val ∨ j.val < i.val := by
    have : i.val ≠ j.val := fun h => hne (Fin.ext h)
    omega
  rcases hlt_or with hlt | hgt
  · exact EmbBox.ne_of_disjoint (hmem i) (hmem j) (embOf_disjoint_lt i j hlt) hEq
  · exact EmbBox.ne_of_disjoint (hmem j) (hmem i) (embOf_disjoint_lt j i hgt) hEq.symm

lemma reflectZ_injective : Function.Injective reflectZ := by
  intro E1 E2 h
  funext i
  have hi := congrFun h i
  simp only [reflectZ, Prod.mk.injEq] at hi
  ext
  · exact hi.1
  · exact hi.2.1
  · linarith [hi.2.2]

/-- **Main Theorem:** The 8-vertex minimally rigid spatial graph $G_{160}$ with exact integer
edge lengths `witnessLen` admits at least **144** pairwise distinct $SE(3)$-normalized real
embeddings in $\mathbb{R}^3$. -/
theorem g160_has_144_real_embeddings :
    ∃ emb : Fin 144 → (Fin 8 → R3),
      Function.Injective emb ∧ ∀ k, IsNormalizedEmbedding (emb k) := by
  rcases g160_has_72_pos_embeddings with ⟨embPos, hinjPos, hnormPos, hzPos⟩
  let emb : Fin 144 → (Fin 8 → R3) := fun k =>
    if h : k.val < 72 then embPos ⟨k.val, h⟩
    else reflectZ (embPos ⟨k.val - 72, by omega⟩)
  refine ⟨emb, ?_, ?_⟩
  · intro i j hEq
    dsimp only [emb] at hEq
    split_ifs at hEq with hi hj hj
    · have := hinjPos hEq
      ext; simpa using congrArg Fin.val this
    · have hz1 : 0 < (embPos ⟨i.val, hi⟩ 6).2.2 := hzPos _
      have hz2 : 0 < (embPos ⟨j.val - 72, by omega⟩ 6).2.2 := hzPos _
      have h6 := congrArg (fun E => (E 6).2.2) hEq
      simp only [reflectZ] at h6
      linarith
    · have hz1 : 0 < (embPos ⟨i.val - 72, by omega⟩ 6).2.2 := hzPos _
      have hz2 : 0 < (embPos ⟨j.val, hj⟩ 6).2.2 := hzPos _
      have h6 := congrArg (fun E => (E 6).2.2) hEq
      simp only [reflectZ] at h6
      linarith
    · have := hinjPos (reflectZ_injective hEq)
      have hv : i.val - 72 = j.val - 72 := congrArg Fin.val this
      ext; omega
  · intro k
    dsimp only [emb]
    split_ifs with hk
    · exact hnormPos _
    · exact reflectZ_isNormalizedEmbedding (hnormPos _)

end SpatialG160

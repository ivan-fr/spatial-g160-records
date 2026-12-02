import SpatialG160.RigidityCerts
import SpatialG160.Asymptotic

/-!
# Certified Minimal Infinitesimal Rigidity of All 144 Embeddings of $G_{160}$ and All $144^k$ Embeddings of `FanG160 k`

Combines the pure-kernel diagonal-dominance certificates (`RigidityCerts`) with exact
spatial rigidity algebra (`RigidityCore`) and fan-gluing (`Asymptotic`) to prove unconditionally:
1. All **144** $SE(3)$-normalized real embeddings of $G_{160}$ are both **infinitesimally rigid**
   and **edge-independent** (surjective rigidity map, so removing any edge yields a non-trivial flex).
2. For every $k \in \mathbb{N}$, all **$144^k$** glued embeddings of the $(5k+3)$-vertex,
   $(15k+3)$-edge fan graph `FanG160 k` are **minimally infinitesimally rigid** in $\mathbb{R}^3$.
-/

namespace SpatialG160

/-- Any trivial infinitesimal rigid motion `(ω, c)` vanishing on the non-collinear Heron base
triangle `(baseP1, baseP2, baseP3)` is identically zero. -/
lemma trivial_flex_fixing_base_is_zero (ω c : R3)
    (h0 : vadd (vcross ω baseP1) c = (0, 0, 0))
    (h1 : vadd (vcross ω baseP2) c = (0, 0, 0))
    (h2 : vadd (vcross ω baseP3) c = (0, 0, 0)) :
    ω = (0, 0, 0) ∧ c = (0, 0, 0) := by
  simp only [vadd, vcross, baseP1, baseP2, baseP3, Prod.mk.injEq] at h0 h1 h2
  constructor <;> ext <;> linarith

/-- **Certified 144 Minimally Infinitesimally Rigid Embeddings of $G_{160}$:**
All 144 distinct $SE(3)$-normalized real embeddings of $G_{160}$ satisfy both infinitesimal
rigidity (every flex is a trivial motion in `se(3)`) and surjectivity of the rigidity map
(all 18 edge constraints are linearly independent, so removing any edge breaks rigidity). -/
theorem g160_has_144_minimally_rigid_embeddings :
    ∃ emb : Fin 144 → (Fin 8 → R3),
      Function.Injective emb ∧
      (∀ k, IsNormalizedEmbedding (emb k)) ∧
      (∀ k, IsInfinitesimallyRigid G160Edges (emb k)) ∧
      (∀ k, RigidityMapSurjective G160Edges (emb k)) := by
  have hex : ∀ k : Fin 72, ∃ E : Fin 8 → R3,
      IsNormalizedEmbedding E ∧ 0 < (E 6).2.2 ∧ (embOf k).Mem E :=
    fun k => exists_embedding_of_checkOneBox (boxOf_ok k)
  choose embPos hnormPos hzPos hmemPos using hex
  have hinjPos : Function.Injective embPos := by
    intro i j hEq
    by_contra hne
    have hlt_or : i.val < j.val ∨ j.val < i.val := by
      have : i.val ≠ j.val := fun h => hne (Fin.ext h)
      omega
    rcases hlt_or with hlt | hgt
    · exact EmbBox.ne_of_disjoint (hmemPos i) (hmemPos j) (embOf_disjoint_lt i j hlt) hEq
    · exact EmbBox.ne_of_disjoint (hmemPos j) (hmemPos i) (embOf_disjoint_lt j i hgt) hEq.symm
  have hrigPos : ∀ k : Fin 72,
      IsInfinitesimallyRigid G160Edges (embPos k) ∧ RigidityMapSurjective G160Edges (embPos k) := by
    intro k
    have hbij := rigMat_bijective_of_checkRigidityBox (hnormPos k) (hmemPos k) (rigPreOf k) (rigPreOf_ok k)
    exact g160_rigid_and_surj_of_bijective (hnormPos k) hbij
  let emb : Fin 144 → (Fin 8 → R3) := fun k =>
    if h : k.val < 72 then embPos ⟨k.val, h⟩
    else reflectZ (embPos ⟨k.val - 72, by omega⟩)
  refine ⟨emb, ?_, ?_, ?_, ?_⟩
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
  · intro k; dsimp only [emb]; split_ifs
    · exact hnormPos _
    · exact reflectZ_isNormalizedEmbedding (hnormPos _)
  · intro k; dsimp only [emb]; split_ifs
    · exact (hrigPos _).1
    · exact reflectZ_infinitesimallyRigid (hrigPos _).1
  · intro k; dsimp only [emb]; split_ifs
    · exact (hrigPos _).2
    · exact reflectZ_rigidityMapSurjective (hrigPos _).2

-- =========================================================================
-- Triangle-gluing preservation of infinitesimal rigidity & edge independence
-- =========================================================================

private lemma glueEmbedding_liftVertex' {k N : Nat}
    (emb : Fin N → (Fin 8 → R3)) (hnorm : ∀ i, IsNormalizedEmbedding (emb i))
    (choice : Fin k → Fin N) (c : Fin k) (v : Fin 8) :
    glueEmbedding emb choice (liftVertex c v) = emb (choice c) v := by
  have ⟨h0, h1, h2, _⟩ := hnorm (choice c)
  unfold liftVertex
  split_ifs with hv
  · fin_cases v
    · simp_all [glueEmbedding]
    · simp_all [glueEmbedding]
    · simp_all [glueEmbedding]
    all_goals (dsimp at hv; omega)
  · simp only [glueEmbedding]
    congr 1; ext; dsimp only; omega

/-- Gluing infinitesimally rigid normalized embeddings of $G_{160}$ along the shared base
triangle produces an **infinitesimally rigid** realization of `FanG160 k`. -/
theorem glueEmbedding_infinitesimallyRigid {k N : Nat}
    (emb : Fin N → (Fin 8 → R3))
    (hnorm : ∀ i, IsNormalizedEmbedding (emb i))
    (hrig : ∀ i, IsInfinitesimallyRigid G160Edges (emb i))
    (choice : Fin k → Fin N) :
    IsInfinitesimallyRigid (fanEdgeEndpoints k) (glueEmbedding emb choice) := by
  let F := glueEmbedding emb choice
  intro v hv
  have hb0 : vdot (vsub baseP1 baseP2) (vsub (v (Sum.inl 0)) (v (Sum.inl 1))) = 0 := by
    simpa [F, edgeVel, fanEdgeEndpoints, glueEmbedding] using hv (Sum.inl 0)
  have hb1 : vdot (vsub baseP1 baseP3) (vsub (v (Sum.inl 0)) (v (Sum.inl 2))) = 0 := by
    simpa [F, edgeVel, fanEdgeEndpoints, glueEmbedding] using hv (Sum.inl 1)
  have hb2 : vdot (vsub baseP2 baseP3) (vsub (v (Sum.inl 1)) (v (Sum.inl 2))) = 0 := by
    simpa [F, edgeVel, fanEdgeEndpoints, glueEmbedding] using hv (Sum.inl 2)
  obtain ⟨ω, c, htr0, htr1, htr2⟩ :=
    base_triangle_trivial_flex (v (Sum.inl 0)) (v (Sum.inl 1)) (v (Sum.inl 2)) hb0 hb1 hb2
  let v' : FanVertex k → R3 := fun u => vsub (v u) (vadd (vcross ω (F u)) c)
  have hv'0 : v' (Sum.inl 0) = (0, 0, 0) := by
    simp only [v', F, glueEmbedding, htr0]; unfold vsub vadd vcross; ext <;> ring
  have hv'1 : v' (Sum.inl 1) = (0, 0, 0) := by
    simp only [v', F, glueEmbedding, htr1]; unfold vsub vadd vcross; ext <;> ring
  have hv'2 : v' (Sum.inl 2) = (0, 0, 0) := by
    simp only [v', F, glueEmbedding, htr2]; unfold vsub vadd vcross; ext <;> ring
  have hv'_flex : ∀ e : FanEdge k, edgeVel F v' (fanEdgeEndpoints k e) = 0 := by
    intro e
    have h1 := hv e
    have htriv := edgeVel_trivial F ω c (fanEdgeEndpoints k e).1 (fanEdgeEndpoints k e).2
    have hlin : edgeVel F v' (fanEdgeEndpoints k e) =
        edgeVel F v (fanEdgeEndpoints k e) -
        edgeVel F (fun x => vadd (vcross ω (F x)) c) (fanEdgeEndpoints k e) := by
      simp only [v']; unfold edgeVel vdot vsub vadd vcross; ring
    linarith
  refine ⟨ω, c, fun u => ?_⟩
  cases u with
  | inl i =>
    fin_cases i
    · exact htr0
    · exact htr1
    · exact htr2
  | inr cj =>
    rcases cj with ⟨cIdx, j⟩
    let vc : Fin 8 → R3 := fun x => v' (liftVertex cIdx x)
    have hvc_flex : IsInfinitesimalFlex G160Edges (emb (choice cIdx)) vc := by
      intro e
      by_cases he : e.val < 3
      · fin_cases e
        · change edgeVel (emb (choice cIdx)) vc (0, 1) = 0
          have h0c : vc 0 = (0, 0, 0) := hv'0
          have h1c : vc 1 = (0, 0, 0) := hv'1
          simp [edgeVel, h0c, h1c, vdot, vsub]
        · change edgeVel (emb (choice cIdx)) vc (0, 2) = 0
          have h0c : vc 0 = (0, 0, 0) := hv'0
          have h2c : vc 2 = (0, 0, 0) := hv'2
          simp [edgeVel, h0c, h2c, vdot, vsub]
        · change edgeVel (emb (choice cIdx)) vc (1, 2) = 0
          have h1c : vc 1 = (0, 0, 0) := hv'1
          have h2c : vc 2 = (0, 0, 0) := hv'2
          simp [edgeVel, h1c, h2c, vdot, vsub]
        all_goals (dsimp at he; omega)
      · let r : Fin 15 := ⟨e.val - 3, by omega⟩
        have he_eq : (⟨r.val + 3, by omega⟩ : Fin 18) = e := by ext; dsimp [r]; omega
        have hfe := hv'_flex (Sum.inr (cIdx, r))
        simp only [F, fanEdgeEndpoints, he_eq, edgeVel] at hfe
        rw [glueEmbedding_liftVertex' emb hnorm, glueEmbedding_liftVertex' emb hnorm] at hfe
        exact hfe
    obtain ⟨ωc, dc, htriv_c⟩ := hrig (choice cIdx) vc hvc_flex
    have ⟨h0E, h1E, h2E, _⟩ := hnorm (choice cIdx)
    have htr0c : vadd (vcross ωc baseP1) dc = (0, 0, 0) := by
      have h := htriv_c 0; rw [h0E] at h; exact h.symm.trans hv'0
    have htr1c : vadd (vcross ωc baseP2) dc = (0, 0, 0) := by
      have h := htriv_c 1; rw [h1E] at h; exact h.symm.trans hv'1
    have htr2c : vadd (vcross ωc baseP3) dc = (0, 0, 0) := by
      have h := htriv_c 2; rw [h2E] at h; exact h.symm.trans hv'2
    obtain ⟨hω0, hd0⟩ := trivial_flex_fixing_base_is_zero ωc dc htr0c htr1c htr2c
    have hvc_j : vc ⟨j.val + 3, by omega⟩ = (0, 0, 0) := by
      rw [htriv_c ⟨j.val + 3, by omega⟩, hω0, hd0]
      unfold vadd vcross; ext <;> ring
    have hv'_j : v' (Sum.inr (cIdx, j)) = (0, 0, 0) := by
      have hlift : liftVertex cIdx ⟨j.val + 3, by omega⟩ = Sum.inr (cIdx, j) := by
        unfold liftVertex
        split_ifs with h
        · dsimp only at h; omega
        · congr 2
      simpa [vc, hlift] using hvc_j
    simp only [v', vsub, Prod.mk.injEq] at hv'_j
    ext <;> linarith [hv'_j.1, hv'_j.2.1, hv'_j.2.2]

/-- Gluing edge-independent normalized embeddings of $G_{160}$ along the shared base triangle
produces an **edge-independent** (surjective rigidity map) realization of `FanG160 k`. -/
theorem glueEmbedding_rigidityMapSurjective {k N : Nat}
    (emb : Fin N → (Fin 8 → R3))
    (hnorm : ∀ i, IsNormalizedEmbedding (emb i))
    (hsurj : ∀ i, RigidityMapSurjective G160Edges (emb i))
    (choice : Fin k → Fin N) :
    RigidityMapSurjective (fanEdgeEndpoints k) (glueEmbedding emb choice) := by
  let F := glueEmbedding emb choice
  intro δ
  obtain ⟨v0, v1, v2, hb0, hb1, hb2⟩ :=
    base_triangle_surjective (δ (Sum.inl 0)) (δ (Sum.inl 1)) (δ (Sum.inl 2))
  let vBase8 : Fin 8 → R3 := fun u =>
    match u.val with
    | 0 => v0
    | 1 => v1
    | 2 => v2
    | _ => (0, 0, 0)
  have hex_copy : ∀ cIdx : Fin k, ∃ vc : Fin 8 → R3,
      vc 0 = (0, 0, 0) ∧ vc 1 = (0, 0, 0) ∧ vc 2 = (0, 0, 0) ∧
      ∀ r : Fin 15, edgeVel (emb (choice cIdx)) vc (G160Edges ⟨r.val + 3, by omega⟩) =
        δ (Sum.inr (cIdx, r)) - edgeVel (emb (choice cIdx)) vBase8 (G160Edges ⟨r.val + 3, by omega⟩) := by
    intro cIdx
    let target : Fin 18 → ℝ := fun e =>
      if h : e.val < 3 then 0
      else δ (Sum.inr (cIdx, ⟨e.val - 3, by omega⟩)) - edgeVel (emb (choice cIdx)) vBase8 (G160Edges e)
    obtain ⟨wc, hwc⟩ := hsurj (choice cIdx) target
    have ⟨h0E, h1E, h2E, _⟩ := hnorm (choice cIdx)
    have hwc0 : vdot (vsub baseP1 baseP2) (vsub (wc 0) (wc 1)) = 0 := by
      have h := hwc 0; simpa [edgeVel, G160Edges, target, h0E, h1E] using h
    have hwc1 : vdot (vsub baseP1 baseP3) (vsub (wc 0) (wc 2)) = 0 := by
      have h := hwc 1; simpa [edgeVel, G160Edges, target, h0E, h2E] using h
    have hwc2 : vdot (vsub baseP2 baseP3) (vsub (wc 1) (wc 2)) = 0 := by
      have h := hwc 2; simpa [edgeVel, G160Edges, target, h1E, h2E] using h
    obtain ⟨ωc, dc, htr0, htr1, htr2⟩ := base_triangle_trivial_flex (wc 0) (wc 1) (wc 2) hwc0 hwc1 hwc2
    let vc : Fin 8 → R3 := fun u => vsub (wc u) (vadd (vcross ωc (emb (choice cIdx) u)) dc)
    refine ⟨vc, ?_, ?_, ?_, ?_⟩
    · simp only [vc, h0E, htr0]; unfold vsub vadd vcross; ext <;> ring
    · simp only [vc, h1E, htr1]; unfold vsub vadd vcross; ext <;> ring
    · simp only [vc, h2E, htr2]; unfold vsub vadd vcross; ext <;> ring
    · intro r
      have hlin : edgeVel (emb (choice cIdx)) vc (G160Edges ⟨r.val + 3, by omega⟩) =
          edgeVel (emb (choice cIdx)) wc (G160Edges ⟨r.val + 3, by omega⟩) -
          edgeVel (emb (choice cIdx)) (fun x => vadd (vcross ωc (emb (choice cIdx) x)) dc)
            (G160Edges ⟨r.val + 3, by omega⟩) := by
        simp only [vc]; unfold edgeVel vdot vsub vadd vcross; ring
      rw [hlin, edgeVel_trivial, sub_zero, hwc ⟨r.val + 3, by omega⟩]
      simp only [target, show ¬(r.val + 3 < 3) by omega, ↓reduceDIte]
      have hr : (⟨r.val + 3 - 3, by omega⟩ : Fin 15) = r := by ext; dsimp; omega
      rw [hr]
  choose vCopy hv0 hv1 hv2 hveq using hex_copy
  let v : FanVertex k → R3
    | Sum.inl 0 => v0
    | Sum.inl 1 => v1
    | Sum.inl 2 => v2
    | Sum.inr (cIdx, j) => vCopy cIdx ⟨j.val + 3, by omega⟩
  have hv_lift : ∀ (cIdx : Fin k) (u : Fin 8),
      v (liftVertex cIdx u) = vadd (vBase8 u) (vCopy cIdx u) := by
    intro cIdx u
    unfold liftVertex
    split_ifs with hu
    · fin_cases u
      · change v0 = vadd v0 (vCopy cIdx 0)
        rw [hv0]; unfold vadd; ext <;> ring
      · change v1 = vadd v1 (vCopy cIdx 1)
        rw [hv1]; unfold vadd; ext <;> ring
      · change v2 = vadd v2 (vCopy cIdx 2)
        rw [hv2]; unfold vadd; ext <;> ring
      all_goals (dsimp at hu; omega)
    · have hbase0 : vBase8 u = (0, 0, 0) := by
        fin_cases u <;> (try (dsimp at hu; omega)) <;> rfl
      have hfin : (⟨u.val - 3 + 3, by omega⟩ : Fin 8) = u := by ext; dsimp; omega
      simp only [v, hbase0, hfin]; unfold vadd; ext <;> ring
  refine ⟨v, fun e => ?_⟩
  cases e with
  | inl i =>
    fin_cases i
    · simpa [F, v, edgeVel, fanEdgeEndpoints, glueEmbedding] using hb0
    · simpa [F, v, edgeVel, fanEdgeEndpoints, glueEmbedding] using hb1
    · simpa [F, v, edgeVel, fanEdgeEndpoints, glueEmbedding] using hb2
  | inr cr =>
    rcases cr with ⟨cIdx, r⟩
    simp only [fanEdgeEndpoints, edgeVel, glueEmbedding_liftVertex' emb hnorm, hv_lift]
    have hsplit : edgeVel (emb (choice cIdx)) (fun u => vadd (vBase8 u) (vCopy cIdx u))
          (G160Edges ⟨r.val + 3, by omega⟩) =
        edgeVel (emb (choice cIdx)) vBase8 (G160Edges ⟨r.val + 3, by omega⟩) +
        edgeVel (emb (choice cIdx)) (vCopy cIdx) (G160Edges ⟨r.val + 3, by omega⟩) := by
      unfold edgeVel vdot vsub vadd; ring
    have h' := hveq cIdx r
    unfold edgeVel at hsplit h'
    linarith

end SpatialG160

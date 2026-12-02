import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SpatialG160.Geometry

/-!
# Fan-Gluing Asymptotic Lower Bound for Minimally Rigid Spatial Graphs in $\mathbb{R}^3$

Gluing $k$ copies of $G_{160}$ along their shared base triangle $(1, 2, 3)$ produces a
$(5k + 3)$-vertex, $(15k + 3)$-edge minimally rigid spatial graph `FanG160 k` satisfying
the Maxwell count $|E| = 3|V| - 6$ with at least $144^k$ distinct real embeddings modulo $SE(3)$,
yielding the asymptotic growth base $144^{1/5} > 2.70192$ (improving the previous record
$132^{1/5} < 2.65533$).
-/

namespace SpatialG160

/-- Vertices of the $k$-copy fan graph `FanG160 k`: 3 shared base vertices plus 5 per copy. -/
abbrev FanVertex (k : Nat) := Fin 3 ⊕ (Fin k × Fin 5)

/-- Edges of `FanG160 k`: 3 shared base edges plus 15 private edges per copy. -/
abbrev FanEdge (k : Nat) := Fin 3 ⊕ (Fin k × Fin 15)

/-- Vertex count: `|V(FanG160 k)| = 5k + 3`. -/
theorem fanVertex_card (k : Nat) : Fintype.card (FanVertex k) = 5 * k + 3 := by
  simp only [FanVertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Edge count: `|E(FanG160 k)| = 15k + 3 = 3|V| - 6`. -/
theorem fanEdge_card (k : Nat) : Fintype.card (FanEdge k) = 15 * k + 3 := by
  simp only [FanEdge, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Maxwell / Geiringer spatial sparsity count: `|E| + 6 = 3|V|`. -/
theorem fan_maxwell_count (k : Nat) :
    Fintype.card (FanEdge k) + 6 = 3 * Fintype.card (FanVertex k) := by
  rw [fanEdge_card, fanVertex_card]
  ring

/-- Embed vertex `v ∈ Fin 8` of copy `c : Fin k` into `FanVertex k`. -/
def liftVertex {k : Nat} (c : Fin k) (v : Fin 8) : FanVertex k :=
  if h : v.val < 3 then
    Sum.inl ⟨v.val, h⟩
  else
    Sum.inr (c, ⟨v.val - 3, by omega⟩)

/-- Endpoints of each edge of `FanG160 k`. -/
def fanEdgeEndpoints (k : Nat) : FanEdge k → FanVertex k × FanVertex k
  | Sum.inl i =>
    let p := G160Edges ⟨i.val, by omega⟩
    -- Base edges have both endpoints in `{0, 1, 2}`
    match i.val with
    | 0 => (Sum.inl 0, Sum.inl 1)
    | 1 => (Sum.inl 0, Sum.inl 2)
    | _ => (Sum.inl 1, Sum.inl 2)
  | Sum.inr (c, j) =>
    let p := G160Edges ⟨j.val + 3, by omega⟩
    (liftVertex c p.1, liftVertex c p.2)

/-- Exact integer edge lengths for `FanG160 k` inherited from `witnessLen`. -/
def fanEdgeLen (k : Nat) : FanEdge k → Nat
  | Sum.inl i => witnessLen ⟨i.val, by omega⟩
  | Sum.inr (_, j) => witnessLen ⟨j.val + 3, by omega⟩

/-- An $SE(3)$-normalized real spatial embedding of `FanG160 k`. -/
def IsFanNormalizedEmbedding (k : Nat) (F : FanVertex k → R3) : Prop :=
  F (Sum.inl 0) = baseP1 ∧ F (Sum.inl 1) = baseP2 ∧ F (Sum.inl 2) = baseP3 ∧
  ∀ e : FanEdge k,
    distSq (F (fanEdgeEndpoints k e).1) (F (fanEdgeEndpoints k e).2) =
      ((fanEdgeLen k e : ℝ)) ^ 2

/-- Glue `k` independently chosen normalized $G_{160}$ embeddings along the shared base triangle. -/
noncomputable def glueEmbedding {k : Nat} {N : Nat}
    (emb : Fin N → (Fin 8 → R3)) (choice : Fin k → Fin N) : FanVertex k → R3
  | Sum.inl 0 => baseP1
  | Sum.inl 1 => baseP2
  | Sum.inl 2 => baseP3
  | Sum.inr (c, j) => emb (choice c) ⟨j.val + 3, by omega⟩

private lemma glueEmbedding_liftVertex {k N : Nat}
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
    congr 1
    ext
    dsimp only
    omega

/-- Gluing any `k` normalized embeddings of $G_{160}$ yields a normalized embedding of `FanG160 k`. -/
theorem glueEmbedding_isNormalized {k N : Nat}
    (emb : Fin N → (Fin 8 → R3)) (hnorm : ∀ i, IsNormalizedEmbedding (emb i))
    (choice : Fin k → Fin N) :
    IsFanNormalizedEmbedding k (glueEmbedding emb choice) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro e
  cases e with
  | inl i =>
    fin_cases i
    · simp only [fanEdgeEndpoints, fanEdgeLen, glueEmbedding, witnessLen, baseP1, baseP2, distSq, vdot, vsub]
      norm_num
    · simp only [fanEdgeEndpoints, fanEdgeLen, glueEmbedding, witnessLen, baseP1, baseP3, distSq, vdot, vsub]
      norm_num
    · simp only [fanEdgeEndpoints, fanEdgeLen, glueEmbedding, witnessLen, baseP2, baseP3, distSq, vdot, vsub]
      norm_num
  | inr cj =>
    rcases cj with ⟨c, j⟩
    simp only [fanEdgeEndpoints, fanEdgeLen, glueEmbedding_liftVertex emb hnorm]
    exact (hnorm (choice c)).2.2.2 ⟨j.val + 3, by omega⟩

/-- Distinct choices across the $k$ fan copies produce distinct normalized embeddings of `FanG160 k`. -/
theorem glueEmbedding_injective {k N : Nat}
    (emb : Fin N → (Fin 8 → R3))
    (hinj : Function.Injective emb)
    (hnorm : ∀ i, IsNormalizedEmbedding (emb i)) :
    Function.Injective (glueEmbedding (k := k) emb) := by
  intro ch1 ch2 hEq
  funext c
  apply hinj
  funext v
  by_cases hv : v.val < 3
  · have h1 := hnorm (ch1 c)
    have h2 := hnorm (ch2 c)
    fin_cases v
    · exact h1.1.trans h2.1.symm
    · exact h1.2.1.trans h2.2.1.symm
    · exact h1.2.2.1.trans h2.2.2.1.symm
    all_goals (dsimp at hv; omega)
  · have hvEq := congrFun hEq (Sum.inr (c, ⟨v.val - 3, by omega⟩))
    simp only [glueEmbedding] at hvEq
    have hfin : (⟨v.val - 3 + 3, by omega⟩ : Fin 8) = v := by ext; dsimp only; omega
    rwa [hfin] at hvEq

/-- General fan-gluing lower bound: `N` distinct normalized embeddings of $G_{160}$ imply
`N^k` distinct normalized embeddings of `FanG160 k` on `5k + 3` vertices. -/
theorem fan_lower_bound_of_g160 {N : Nat}
    (hG : ∃ emb : Fin N → (Fin 8 → R3), Function.Injective emb ∧ ∀ i, IsNormalizedEmbedding (emb i))
    (k : Nat) :
    ∃ embF : (Fin k → Fin N) → (FanVertex k → R3),
      Function.Injective embF ∧ ∀ ch, IsFanNormalizedEmbedding k (embF ch) := by
  rcases hG with ⟨emb, hinj, hnorm⟩
  exact ⟨glueEmbedding emb, glueEmbedding_injective emb hinj hnorm, glueEmbedding_isNormalized emb hnorm⟩

-- =========================================================================
-- Certified growth-rate bounds: 144^(1/5) > 2.70192 > 2.65533 > 132^(1/5)
-- =========================================================================

theorem pow5_bound_144 : ((270192 : ℝ) / 100000) ^ 5 < (144 : ℝ) := by
  norm_num

theorem pow5_bound_132 : (132 : ℝ) < ((265533 : ℝ) / 100000) ^ 5 := by
  norm_num

theorem growth_base_144_gt : (270192 : ℝ) / 100000 < (144 : ℝ) ^ ((1 : ℝ) / 5) := by
  have hpos : (0 : ℝ) < (270192 : ℝ) / 100000 := by norm_num
  have h144 : (0 : ℝ) ≤ (144 : ℝ) := by norm_num
  have hpow : (((270192 : ℝ) / 100000) ^ (5 : ℝ)) ^ ((1 : ℝ) / 5) = (270192 : ℝ) / 100000 := by
    rw [← Real.rpow_mul (le_of_lt hpos)]
    norm_num
  have hlt : ((270192 : ℝ) / 100000) ^ (5 : ℝ) < (144 : ℝ) := by
    have hnat : ((270192 : ℝ) / 100000) ^ (5 : Nat) = ((270192 : ℝ) / 100000) ^ (5 : ℝ) :=
      (Real.rpow_natCast _ 5).symm
    rw [← hnat]
    exact pow5_bound_144
  calc (270192 : ℝ) / 100000
      = (((270192 : ℝ) / 100000) ^ (5 : ℝ)) ^ ((1 : ℝ) / 5) := hpow.symm
    _ < (144 : ℝ) ^ ((1 : ℝ) / 5) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg (le_of_lt hpos) _) hlt (by norm_num)

theorem growth_base_132_lt : (132 : ℝ) ^ ((1 : ℝ) / 5) < (265533 : ℝ) / 100000 := by
  have hpos : (0 : ℝ) < (265533 : ℝ) / 100000 := by norm_num
  have hpow : (((265533 : ℝ) / 100000) ^ (5 : ℝ)) ^ ((1 : ℝ) / 5) = (265533 : ℝ) / 100000 := by
    rw [← Real.rpow_mul (le_of_lt hpos)]
    norm_num
  have hlt : (132 : ℝ) < ((265533 : ℝ) / 100000) ^ (5 : ℝ) := by
    have hnat : ((265533 : ℝ) / 100000) ^ (5 : Nat) = ((265533 : ℝ) / 100000) ^ (5 : ℝ) :=
      (Real.rpow_natCast _ 5).symm
    rw [← hnat]
    exact pow5_bound_132
  calc (132 : ℝ) ^ ((1 : ℝ) / 5)
      < (((265533 : ℝ) / 100000) ^ (5 : ℝ)) ^ ((1 : ℝ) / 5) :=
        Real.rpow_lt_rpow (by norm_num) hlt (by norm_num)
    _ = (265533 : ℝ) / 100000 := hpow

end SpatialG160

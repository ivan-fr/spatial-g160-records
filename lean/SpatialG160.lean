import SpatialG160.DyadicIv
import SpatialG160.Geometry
import SpatialG160.WitnessBoxes
import SpatialG160.Embeddings144
import SpatialG160.Asymptotic
import SpatialG160.RigidityCore
import SpatialG160.RigidityCerts
import SpatialG160.Rigidity

/-!
# Spatial $G_{160}$: 144 Minimally Infinitesimally Rigid Real Embeddings in $\mathbb{R}^3$
# and Asymptotic Lower Bound $\Omega(144^{|V|/5})$

Root module exporting the complete unconditional Lean 4 formal proofs:
- `SpatialG160.se3_fixing_base_is_id`: Any proper rigid motion `(R, v) ∈ SE(3)` fixing the
  Heron base triangle `(1, 2, 3)` is the identity.
- `SpatialG160.g160_has_144_minimally_rigid_embeddings`: The 8-vertex, 18-edge spatial graph
  $G_{160}$ with exact integer edge lengths `witnessLen` has at least **144** pairwise distinct
  $SE(3)$-normalized real embeddings in $\mathbb{R}^3$, EVERY ONE certified infinitesimally
  rigid and edge-independent (surjective rigidity map) in the Lean 4 kernel.
- `SpatialG160.fan_g160_asymptotic_lower_bound`: For every $k \in \mathbb{N}$, the $(5k+3)$-vertex,
  $(15k+3)$-edge fan-glued graph `FanG160 k` (satisfying $|E| + 6 = 3|V|$) has at least $144^k$
  pairwise distinct $SE(3)$-normalized real embeddings in $\mathbb{R}^3$, EVERY ONE certified
  **minimally infinitesimally rigid** (infinitesimally rigid + surjective rigidity map, so
  removing any single edge yields a strictly non-trivial infinitesimal flex).
- `SpatialG160.asymptotic_growth_rate_record`: Certified numerical separation
  $132^{1/5} < 2.65533 < 2.70192 < 144^{1/5}$.
-/

namespace SpatialG160

/-- Main asymptotic lower bound and minimal infinitesimal rigidity theorem for the
$(5k+3)$-vertex fan-glued spatial graph `FanG160 k`. -/
theorem fan_g160_asymptotic_lower_bound (k : Nat) :
    Fintype.card (FanVertex k) = 5 * k + 3 ∧
    Fintype.card (FanEdge k) = 15 * k + 3 ∧
    Fintype.card (FanEdge k) + 6 = 3 * Fintype.card (FanVertex k) ∧
    Fintype.card (Fin k → Fin 144) = 144 ^ k ∧
    ∃ embF : (Fin k → Fin 144) → (FanVertex k → R3),
      Function.Injective embF ∧
      (∀ ch, IsFanNormalizedEmbedding k (embF ch)) ∧
      (∀ ch, IsInfinitesimallyRigid (fanEdgeEndpoints k) (embF ch)) ∧
      (∀ ch, RigidityMapSurjective (fanEdgeEndpoints k) (embF ch)) ∧
      (∀ ch (e0 : FanEdge k), ∃ v : FanVertex k → R3,
        (∀ e : FanEdge k, e ≠ e0 → edgeVel (embF ch) v (fanEdgeEndpoints k e) = 0) ∧
        ¬ IsTrivialFlex (embF ch) v) := by
  rcases g160_has_144_minimally_rigid_embeddings with ⟨emb, hinj, hnorm, hrig, hsurj⟩
  refine ⟨fanVertex_card k, fanEdge_card k, fan_maxwell_count k, ?_,
    glueEmbedding emb, glueEmbedding_injective emb hinj hnorm,
    glueEmbedding_isNormalized emb hnorm,
    glueEmbedding_infinitesimallyRigid emb hnorm hrig,
    glueEmbedding_rigidityMapSurjective emb hnorm hsurj,
    fun ch e0 => nonTrivialFlex_without_edge (fanEdgeEndpoints k) (glueEmbedding emb ch)
      (glueEmbedding_rigidityMapSurjective emb hnorm hsurj ch) e0⟩
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]

/-- Certified separation between the previous asymptotic growth base $132^{1/5}$ and our new
world-record growth base $144^{1/5}$. -/
theorem asymptotic_growth_rate_record :
    (132 : ℝ) ^ ((1 : ℝ) / 5) < (265533 : ℝ) / 100000 ∧
    (270192 : ℝ) / 100000 < (144 : ℝ) ^ ((1 : ℝ) / 5) :=
  ⟨growth_base_132_lt, growth_base_144_gt⟩

end SpatialG160

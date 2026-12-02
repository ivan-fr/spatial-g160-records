import SpatialG160.DyadicIv
import SpatialG160.Geometry
import SpatialG160.WitnessBoxes
import SpatialG160.Embeddings144
import SpatialG160.Asymptotic

/-!
# Spatial $G_{160}$: 144 Real Embeddings in $\mathbb{R}^3$ and Asymptotic Lower Bound $\Omega(144^{|V|/5})$

Root module exporting the unconditional Lean 4 formal proofs:
- `SpatialG160.se3_fixing_base_is_id`: Any proper rigid motion `(R, v) ∈ SE(3)` fixing the
  Heron base triangle `(1, 2, 3)` is the identity.
- `SpatialG160.g160_has_144_real_embeddings`: The 8-vertex, 18-edge minimally rigid spatial
  graph $G_{160}$ with exact integer edge lengths `witnessLen` admits at least **144** pairwise
  distinct $SE(3)$-normalized real embeddings in $\mathbb{R}^3$ (beating the previous record of 132).
- `SpatialG160.fan_g160_asymptotic_lower_bound`: For every $k \in \mathbb{N}$, the $(5k+3)$-vertex,
  $(15k+3)$-edge fan-glued graph `FanG160 k` admits at least $144^k$ distinct $SE(3)$-normalized
  real embeddings in $\mathbb{R}^3$.
- `SpatialG160.asymptotic_growth_rate_record`: Certified numerical separation
  $132^{1/5} < 2.65533 < 2.70192 < 144^{1/5}$.
-/

namespace SpatialG160

/-- Main asymptotic lower bound theorem for the $(5k+3)$-vertex fan-glued spatial graph `FanG160 k`. -/
theorem fan_g160_asymptotic_lower_bound (k : Nat) :
    Fintype.card (FanVertex k) = 5 * k + 3 ∧
    Fintype.card (FanEdge k) = 15 * k + 3 ∧
    Fintype.card (FanEdge k) + 6 = 3 * Fintype.card (FanVertex k) ∧
    Fintype.card (Fin k → Fin 144) = 144 ^ k ∧
    ∃ embF : (Fin k → Fin 144) → (FanVertex k → R3),
      Function.Injective embF ∧ ∀ ch, IsFanNormalizedEmbedding k (embF ch) := by
  refine ⟨fanVertex_card k, fanEdge_card k, fan_maxwell_count k, ?_,
    fan_lower_bound_of_g160 g160_has_144_real_embeddings k⟩
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]

/-- Certified separation between the previous asymptotic growth base $132^{1/5}$ and our new
world-record growth base $144^{1/5}$. -/
theorem asymptotic_growth_rate_record :
    (132 : ℝ) ^ ((1 : ℝ) / 5) < (265533 : ℝ) / 100000 ∧
    (270192 : ℝ) / 100000 < (144 : ℝ) ^ ((1 : ℝ) / 5) :=
  ⟨growth_base_132_lt, growth_base_144_gt⟩

end SpatialG160

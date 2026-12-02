# Spatial $G_{160}$: 144 Real Embeddings in $\mathbb{R}^3$ and Asymptotic Lower Bound $\Omega(2.70192^{|V|})$

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean/SpatialG160.lean)
[![Paper PDF](https://img.shields.io/badge/Paper-PDF-red)](paper/spatial_g160_144.pdf)

An exact small-integer edge-length witness ($\max L = 717$, exact Heron base triangle) for the maximal 8-vertex minimally rigid spatial graph $G_{160}$ in $\mathbb{R}^3$ achieving **144** pairwise distinct, infinitesimally rigid real embeddings modulo $SE(3)$ (**72** modulo $O(3)$, **90.0%** of the complex bound $c_3(G_{160}) = 160$), beating the 2018–2021 record of **132** by Bartzos, Emiris, Legerský, and Tsigaridas (*ISSAC 2018*; *J. Symbolic Comput.* 2021).

Gluing $k$ copies of $G_{160}$ along their shared base triangle yields minimally rigid spatial graphs on $|V| = 5k + 3$ vertices with at least $144^k$ real embeddings modulo $SE(3)$, raising the best known asymptotic lower bound in $\mathbb{R}^3$ from $\Omega(132^{|V|/5}) \approx \Omega(2.65532^{|V|})$ to **$\Omega(144^{|V|/5}) \approx \Omega(2.70192^{|V|})$**.

## Exact Integer Heron Witness

Vertices $\{1, \dots, 8\}$ (0-indexed `0..7` in Lean), exact rational Heron base triangle $p_2 = (0,0,0)$, $p_3 = (0,87,0)$, $p_1 = (2520/29, 2400/29, 0)$:

| Edge | Length | Edge | Length | Edge | Length |
|---|---:|---|---:|---|---:|
| $(1,2)$ | `120` | $(3,4)$ | `375` | $(2,6)$ | `57` |
| $(1,3)$ | `87` | $(4,7)$ | `717` | $(5,6)$ | `265` |
| $(2,3)$ | `87` | $(1,5)$ | `260` | $(2,8)$ | `55` |
| $(2,7)$ | `614` | $(4,5)$ | `427` | $(6,8)$ | `27` |
| $(3,7)$ | `610` | $(5,7)$ | `651` | $(7,8)$ | `610` |
| $(1,4)$ | `386` | $(1,6)$ | `118` | $(5,8)$ | `260` |

## Five-Layer Independent Certification

| Layer | Target | Certified Result | Runtime |
|---|---|---|---|
| **Lean 4.36.0** (`lean/`) | `SpatialG160` | Unconditional proof: $\ge 144$ distinct $SE(3)$ embeddings + $144^k$ fan bound + $144^{1/5} > 2.70192$ | ~30 s full build |
| **280-digit `mpmath`** (`scripts/verify_250digits.py`) | $144 \times 18$ edges | Max rel. residual $1.61 \times 10^{-272}$, min $\mathbb{R}^{15}$ sep. $8.3608$, full rank 18 ($\sigma_{\min}(J_{15}) = 0.0961$) | 1.48 s |
| **`pandsysroots 0.34.0`** (`src/main.rs`) | 4-var Cayley–Menger | 80/80 complex balls, 72/80 real & Euclidean ($\min\mathrm{CM}_4 = 4.21\times 10^{-8}$) | 86.5 ms |
| **`pandroots 0.31.0`** (`src/main.rs`) | Exact $R_{80}(y_1) \in \mathbb{Z}[y_1]$ | 80/80 certified roots: 72 real, 8 non-real | 15.7 ms |
| **`pandrealpcs 0.31.0`** (`src/main.rs`) | Exact $R_{80}(y_1)$, char 0 | Exact count: 72 distinct real (mult. 72), 480 B / 1,286 B certs | 21.2 ms prove / 1.54 ms verify |

## Lean 4 Formalization Scope & Axioms

All four main theorems in `SpatialG160`:
- `SpatialG160.se3_fixing_base_is_id`
- `SpatialG160.g160_has_144_real_embeddings`
- `SpatialG160.fan_g160_asymptotic_lower_bound`
- `SpatialG160.asymptotic_growth_rate_record`

depend exclusively on the three standard Lean/Mathlib foundations `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`, zero custom axioms). Generic minimal rigidity of the fan-glued graph `FanG160 k` in $\mathbb{R}^3$ follows from classical triangle-gluing of generically minimally rigid spatial frameworks (Bartzos–Emiris–Legerský–Tsigaridas 2021) combined with our rank-18 infinitesimal rigidity verification of $G_{160}$.

## Reproducing All Checks

```bash
# 1. Lean 4.36.0 unconditional proof
cd lean && lake build

# 2. 280-digit arbitrary-precision verification (all 2,592 edge equations + 10,296 pairs)
python3 scripts/verify_250digits.py

# 3. Triple-crate Rust certification (requires local pandsysroots / pandroots / pandrealpcs crates)
cargo run --release
```

## Author

Ivan Besevic — ESIEE-IT, Pontoise, France (`ivan.besevic@edu.esiee-it.fr`, ORCID: `0009-0004-4124-1465`).

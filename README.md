# Spatial $G_{160}$: 144 Minimally Rigid Real Embeddings in $\mathbb{R}^3$ and Asymptotic Lower Bound $\Omega(2.70192^{|V|})$

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24747112.svg)](https://doi.org/10.5281/zenodo.24747112)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean/SpatialG160.lean)
[![Unified Paper PDF](https://img.shields.io/badge/Unified_Paper-PDF-red)](https://github.com/ivan-fr/spatial-g1664-records/blob/main/paper/spatial_3d_lower_bounds.pdf)
[![Standalone G160 PDF](https://img.shields.io/badge/G160_Note-PDF-lightgrey)](paper/spatial_g160_144.pdf)

> **Unified Paper & Sequel:** This repository contains **Stage 1** ($G_{160}$, 8 vertices, $144/160 \implies \Omega(2.70192^{|V|})$). Its direct sequel **Stage 2** ($G_{1664}$, 10 vertices, $780/1664 \implies \Omega(2.70299^{|V|})$) is in [`spatial-g1664-records`](https://github.com/ivan-fr/spatial-g1664-records), which also hosts the **unified paper** covering both results and both Lean 4.36.0 proofs: [`spatial_3d_lower_bounds.pdf`](https://github.com/ivan-fr/spatial-g1664-records/blob/main/paper/spatial_3d_lower_bounds.pdf).

An exact small-integer edge-length witness ($\max L = 717$, exact Heron base triangle) for the maximal 8-vertex minimally rigid spatial graph $G_{160}$ in $\mathbb{R}^3$ achieving **144** pairwise distinct, **Lean-certified minimally infinitesimally rigid** real embeddings modulo $SE(3)$ (**72** modulo $O(3)$, **90.0%** of the complex bound $c_3(G_{160}) = 160$), beating the 2018–2022 record of **132** by Bartzos, Emiris, Legerský, and Tsigaridas (*ISSAC 2018*; *J. Symbolic Comput.* 2021; Bartzos PhD thesis 2022, HAL `tel-04307206`).

Gluing $k$ copies of $G_{160}$ along their shared base triangle yields minimally rigid spatial graphs `FanG160 k` on $|V| = 5k + 3$ vertices and $|E| = 15k + 3 = 3|V| - 6$ edges with at least $144^k$ real embeddings modulo $SE(3)$ — every single one **formally certified minimally infinitesimally rigid inside the Lean 4 kernel** — raising the best known asymptotic lower bound in $\mathbb{R}^3$ from $\Omega(132^{|V|/5}) \approx \Omega(2.65532^{|V|})$ to **$\Omega(144^{|V|/5}) \approx \Omega(2.70192^{|V|})$**.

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
| **Lean 4.36.0** (`lean/`, 9 modules) | `SpatialG160` | Unconditional proof: **144** minimally infinitesimally rigid $SE(3)$ embeddings of $G_{160}$ + **$144^k$** minimally infinitesimally rigid embeddings of `FanG160 k` (removing any edge breaks rigidity) + $144^{1/5} > 2.70192$ | ~70 s full build |
| **280-digit `mpmath`** (`scripts/verify_250digits.py`) | $144 \times 18$ edges | Max rel. residual $1.61 \times 10^{-272}$, min $\mathbb{R}^{15}$ sep. $8.3608$ | 0.85 s |
| **`pandsysroots 0.34.0`** (`src/main.rs`) | 4-var Cayley–Menger | 80/80 complex balls, 72/80 real & Euclidean ($\min\mathrm{CM}_4 = 4.21\times 10^{-8}$) | 75.2 ms |
| **`pandroots 0.31.0`** (`src/main.rs`) | Exact $R_{80}(y_1) \in \mathbb{Z}[y_1]$ | 80/80 certified roots: 72 real, 8 non-real | 17.5 ms |
| **`pandrealpcs 0.31.0`** (`src/main.rs`) | Exact $R_{80}(y_1)$, char 0 | Exact count: 72 distinct real (mult. 72), 480 B / 1,286 B certs | 25.7 ms prove / 1.79 ms verify |

## Lean 4 Formalization Scope & Axioms

All five exported theorems in `SpatialG160`:
- `SpatialG160.se3_fixing_base_is_id` — triviality of the $SE(3)$-stabilizer of the Heron base triangle;
- `SpatialG160.g160_has_144_real_embeddings` — 144 pairwise distinct $SE(3)$-normalized real embeddings of $G_{160}$;
- `SpatialG160.g160_has_144_minimally_rigid_embeddings` — every one of the 144 embeddings is certified **infinitesimally rigid** (`IsInfinitesimallyRigid`) and **edge-independent** (`RigidityMapSurjective`, full rank 18) via 72 pure-kernel `decide` preconditioned diagonal-dominance certificates (`RigidityCerts.lean`, $> 355\times$ margin) + `reflectZ` symmetry;
- `SpatialG160.fan_g160_asymptotic_lower_bound` — for every $k \in \mathbb{N}$, the $(5k+3)$-vertex, $(15k+3)$-edge fan-glued graph `FanG160 k` admits $144^k$ pairwise distinct $SE(3)$-normalized realizations, **every one certified infinitesimally rigid, edge-independent, and minimally rigid** (removing any single edge yields a strictly non-trivial infinitesimal flex);
- `SpatialG160.asymptotic_growth_rate_record` — exact separation $132^{1/5} < 2.65533 < 2.70192 < 144^{1/5}$.

All five theorems depend exclusively on the three standard Lean/Mathlib foundations `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`, zero custom axioms). Generic minimal rigidity of `FanG160 k` in $\mathbb{R}^3$ follows directly from its Lean-certified minimal infinitesimal rigidity via the Asimow–Roth theorem (1978).

## Reproducing All Checks

```bash
# 1. Lean 4.36.0 unconditional proof (existence, distinctness, and minimal infinitesimal rigidity)
cd lean && lake build

# 2. 280-digit arbitrary-precision verification (all 2,592 edge equations + 10,296 pairs)
python3 scripts/verify_250digits.py

# 3. Triple-crate Rust certification (requires local pandsysroots / pandroots / pandrealpcs crates)
cargo run --release
```

## Author

Ivan Besevic — ESIEE-IT, Pontoise, France (`ivan.besevic@edu.esiee-it.fr`, ORCID: `0009-0004-4124-1465`).

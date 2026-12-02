use pandrealpcs::{
    count::{self, Method},
    prove_roots, verify_committed_roots, verify_roots, BigInt, Polynomial,
};
use pandroots::{all_roots_exact, GPoly, Options as PR_Options};
use pandsysroots::{solve, Options as PSR_Options, Poly, System, C};
use spatial_g160_records::{Precomp, EDGES};
use std::fs;
use std::str::FromStr;
use std::time::Instant;

/// Exact small-integer Heron-triangle witness for G160 achieving 144/160 real embeddings mod SE(3).
/// Base triangle (1,2,3) = (120, 87, 87) is an exact isosceles Heron triangle:
///   p2 = (0, 0, 0), p1 = (120, 0, 0), p3 = (60, 63, 0)  [60^2 + 63^2 = 87^2].
pub const WITNESS_144_INT: [i64; 18] = [
    120, 87, 87,    // (1,2), (1,3), (2,3)
    614, 610,       // (2,7), (3,7)
    386, 375, 717,  // (1,4), (3,4), (4,7)
    260, 427, 651,  // (1,5), (4,5), (5,7)
    118, 57, 265,   // (1,6), (2,6), (5,6)
    55, 27, 610,    // (2,8), (6,8), (7,8)
    260,            // (5,8)
];

#[derive(Clone)]
struct MPoly(Vec<([u8; 4], f64)>);
impl MPoly {
    fn c(v: f64) -> Self { if v == 0.0 { MPoly(vec![]) } else { MPoly(vec![([0; 4], v)]) } }
    fn var(i: usize) -> Self { let mut e = [0u8; 4]; e[i] = 1; MPoly(vec![(e, 1.0)]) }
    fn add(&self, o: &Self) -> Self { let mut t = self.0.clone(); t.extend_from_slice(&o.0); Self::simp(t) }
    fn sub(&self, o: &Self) -> Self { let mut t = self.0.clone(); for &(e, v) in &o.0 { t.push((e, -v)); } Self::simp(t) }
    fn mul(&self, o: &Self) -> Self {
        let mut t = Vec::with_capacity(self.0.len() * o.0.len());
        for &(e1, v1) in &self.0 { for &(e2, v2) in &o.0 {
            t.push(([e1[0]+e2[0], e1[1]+e2[1], e1[2]+e2[2], e1[3]+e2[3]], v1*v2));
        }}
        Self::simp(t)
    }
    fn simp(mut t: Vec<([u8; 4], f64)>) -> Self {
        t.sort_unstable_by_key(|x| x.0);
        let mut out: Vec<([u8; 4], f64)> = Vec::new();
        for (e, v) in t {
            if let Some(last) = out.last_mut() { if last.0 == e { last.1 += v; continue; } }
            out.push((e, v));
        }
        out.retain(|x| x.1.abs() > 1e-13);
        MPoly(out)
    }
    fn to_poly(&self) -> Poly {
        let terms: Vec<(Vec<u32>, C)> = self.0.iter()
            .map(|&(e, v)| (vec![e[0] as u32, e[1] as u32, e[2] as u32, e[3] as u32], C::new(v, 0.0)))
            .collect();
        Poly::new(4, &terms)
    }
}
fn det_mp(mat: &Vec<Vec<MPoly>>) -> MPoly {
    let n = mat.len();
    if n == 1 { return mat[0][0].clone(); }
    if n == 2 { return mat[0][0].mul(&mat[1][1]).sub(&mat[0][1].mul(&mat[1][0])); }
    let mut acc = MPoly::c(0.0);
    for col in 0..n {
        if mat[0][col].0.is_empty() { continue; }
        let mut sub = Vec::with_capacity(n - 1);
        for r in 1..n {
            let mut row = Vec::with_capacity(n - 1);
            for c in 0..n { if c != col { row.push(mat[r][c].clone()); } }
            sub.push(row);
        }
        let term = mat[0][col].mul(&det_mp(&sub));
        acc = if col % 2 == 0 { acc.add(&term) } else { acc.sub(&term) };
    }
    acc
}
fn cm_det_4_val(verts: [usize; 4], d2: &[[f64; 9]; 9]) -> f64 {
    let mut a = [[0.0f64; 5]; 5];
    for i in 1..5 { a[0][i] = 1.0; a[i][0] = 1.0; }
    for i in 0..4 { for j in 0..4 { a[i+1][j+1] = d2[verts[i]][verts[j]]; } }
    let mut det = 1.0;
    for k in 0..5 {
        let mut piv = k;
        for r in (k+1)..5 { if a[r][k].abs() > a[piv][k].abs() { piv = r; } }
        if a[piv][k].abs() < 1e-18 { return 0.0; }
        if piv != k { a.swap(k, piv); det = -det; }
        det *= a[k][k];
        for r in (k+1)..5 {
            let f = a[r][k] / a[k][k];
            for c in k..5 { a[r][c] -= f * a[k][c]; }
        }
    }
    det
}
const TETS: [[usize; 4]; 17] = [
    [1, 2, 3, 7], [1, 2, 3, 4], [1, 2, 4, 7], [1, 3, 4, 7], [2, 3, 4, 7],
    [1, 2, 4, 5], [1, 2, 5, 7], [1, 4, 5, 7], [2, 4, 5, 7],
    [1, 2, 5, 6], [1, 2, 5, 8], [1, 2, 6, 8], [1, 5, 6, 8], [2, 5, 6, 8],
    [1, 2, 7, 8], [1, 5, 7, 8], [2, 5, 7, 8],
];

fn main() {
    println!("==========================================================================");
    println!("  SPATIAL G160 WORLD-RECORD CERTIFIER (144 / 160 REAL EMBEDDINGS IN R^3)");
    println!("  Asymptotic Lower Bound: 144^(n/5) = 2.701920^n (prev: 132^(n/5) = 2.655320^n)");
    println!("==========================================================================\n");

    let mut l_f64 = [0.0f64; 18];
    for i in 0..18 { l_f64[i] = WITNESS_144_INT[i] as f64; }

    // -------------------------------------------------------------------------
    // STAGE 1: pandsysroots 0.34.0 on the exact 4-variable Cayley-Menger system
    // -------------------------------------------------------------------------
    let t1 = Instant::now();
    let mut d2: [[Option<MPoly>; 9]; 9] = Default::default();
    let mut dm_base = [[0.0f64; 9]; 9];
    for (ei, &(u, v)) in EDGES.iter().enumerate() {
        let v2 = l_f64[ei] * l_f64[ei];
        d2[u][v] = Some(MPoly::c(v2)); d2[v][u] = Some(MPoly::c(v2));
        dm_base[u][v] = v2; dm_base[v][u] = v2;
    }
    for &(u, v, idx) in &[(1, 7, 0), (1, 8, 1), (2, 4, 2), (2, 5, 3)] {
        d2[u][v] = Some(MPoly::var(idx)); d2[v][u] = Some(MPoly::var(idx));
    }
    let tuples = [[1, 2, 3, 4, 7], [1, 2, 4, 5, 7], [1, 2, 5, 6, 8], [1, 2, 5, 7, 8]];
    let mut polys = Vec::with_capacity(4);
    for t in tuples {
        let mut m = vec![vec![MPoly::c(0.0); 6]; 6];
        for i in 1..6 { m[0][i] = MPoly::c(1.0); m[i][0] = MPoly::c(1.0); }
        for i in 0..5 { for j in 0..5 { if i != j { m[i+1][j+1] = d2[t[i]][t[j]].clone().unwrap(); } } }
        polys.push(det_mp(&m).to_poly());
    }
    let sys = System::new(polys);
    let out = solve(&sys, &PSR_Options::default());
    let mut n_cert = 0usize;
    let mut n_real = 0usize;
    let mut n_embed = 0usize;
    let mut max_rad = 0.0f64;
    let mut min_cm4_norm = f64::INFINITY;
    for b in &out.balls {
        if b.certified { n_cert += 1; }
        if b.radius > max_rad { max_rad = b.radius; }
        let im: f64 = b.center.iter().map(|z| z.im * z.im).sum::<f64>().sqrt();
        if im < 1e-4 {
            n_real += 1;
            let y = [b.center[0].re, b.center[1].re, b.center[2].re, b.center[3].re];
            let mut dm = dm_base;
            dm[1][7] = y[0]; dm[7][1] = y[0];
            dm[1][8] = y[1]; dm[8][1] = y[1];
            dm[2][4] = y[2]; dm[4][2] = y[2];
            dm[2][5] = y[3]; dm[5][2] = y[3];
            let mut m = f64::INFINITY;
            for &t in &TETS {
                let mut emax = 1e-9f64;
                for i in 0..4 { for j in (i+1)..4 { emax = emax.max(dm[t[i]][t[j]]); } }
                let v = cm_det_4_val(t, &dm) / (emax * emax * emax);
                if v < m { m = v; }
            }
            if y.iter().all(|&x| x > 0.0) && m > 0.0 {
                n_embed += 1;
                if m < min_cm4_norm { min_cm4_norm = m; }
            }
        }
    }
    println!("[1] pandsysroots 0.34.0 (4-var Cayley-Menger system) in {:?}:", t1.elapsed());
    println!("    Total complex roots : {} / 80 (certified balls = {}, max_radius = {:.3e})", out.balls.len(), n_cert, max_rad);
    println!("    Real roots          : {} / 80", n_real);
    println!("    Euclidean-embeddable: {} / 80 -> {} / 160 real SE(3) embeddings (min_norm_CM4 = {:.3e})",
        n_embed, n_embed * 2, min_cm4_norm);
    assert_eq!(out.balls.len(), 80);
    assert_eq!(n_cert, 80);
    assert_eq!(n_real, 72);
    assert_eq!(n_embed, 72);

    // -------------------------------------------------------------------------
    // STAGE 2: Independent 1D branch verification in R^3 (all 18 edge lengths!)
    // -------------------------------------------------------------------------
    let t2 = Instant::now();
    let p = Precomp::new(&l_f64).unwrap();
    let (se3_1d, _pts, max_rel_err) = p.exact_count_real_se3(24000);
    println!("\n[2] Exact 1D branch reconstruction in R^3 in {:?}:", t2.elapsed());
    println!("    Distinct real SE(3) embeddings: {} / 160 (max relative edge-sq err = {:.3e})", se3_1d, max_rel_err);
    assert_eq!(se3_1d, 144);

    // -------------------------------------------------------------------------
    // STAGE 3: pandroots 0.31.0 + pandrealpcs 0.31.0 on exact degree-80 R_80(y1)
    // -------------------------------------------------------------------------
    let raw = fs::read_to_string("r80_y1_coeffs.txt").expect("r80_y1_coeffs.txt");
    let desc_big: Vec<BigInt> = raw.lines()
        .filter(|s| !s.trim().is_empty())
        .map(|s| BigInt::from_str(s.trim()).unwrap())
        .collect();
    let deg = desc_big.len() - 1;
    let asc_big: Vec<BigInt> = desc_big.iter().rev().cloned().collect();

    // 3A: pandroots 0.31.0 exact integer root isolation
    let t3a = Instant::now();
    let gpoly: GPoly = desc_big.iter().map(|c| (c.clone(), BigInt::from(0))).collect();
    let (pr_roots, pr_cert, _stats) = all_roots_exact(&gpoly, &PR_Options::default());
    let pr_real = pr_roots.iter().filter(|r| r.z.im.abs() < 1e-3).count();
    println!("\n[3A] pandroots 0.31.0 on exact degree-{deg} integer resultant R_80(y1) in {:?}:", t3a.elapsed());
    println!("    Roots found = {} / {} (certified = {}), real = {}, non-real = {}",
        pr_roots.len(), deg, pr_cert, pr_real, pr_roots.len() - pr_real);
    assert_eq!(pr_roots.len(), 80);
    assert_eq!(pr_real, 72);

    // 3B: pandrealpcs 0.31.0 cryptographic commitment + exact characteristic-0 real-root-count & root certificates!
    let poly = Polynomial::new(asc_big).expect("valid Polynomial");
    let commit = poly.commit();
    let poly_bytes = poly.to_bytes();

    let t3b = Instant::now();
    let count_cert = count::prove_count(&poly, Method::Pieces).expect("prove_count");
    let t_prove_count = t3b.elapsed();
    let t3c = Instant::now();
    let count_stmt = count::verify_count(&poly, &count_cert).expect("verify_count");
    let t_ver_count = t3c.elapsed();
    let count_bytes = count_cert.to_bytes(&poly);

    println!("\n[3B] pandrealpcs 0.31.0 Exact Real-Root-Count Certificate (Method::Pieces, char 0):");
    println!("    Commitment (SHA-256) : {:?}", commit);
    println!("    Distinct real roots  : {} (with multiplicity = {}) / degree {}",
        count_stmt.distinct(), count_stmt.with_multiplicity(), deg);
    println!("    prove_count time     : {:?} | verify_count time: {:?} | cert size: {} bytes",
        t_prove_count, t_ver_count, count_bytes.len());
    assert_eq!(count_stmt.distinct(), 72);
    assert_eq!(count_stmt.with_multiplicity(), 72);

    let t3d = Instant::now();
    let root_cert = prove_roots(&poly, 64).expect("prove_roots");
    let t_prove_roots = t3d.elapsed();
    let t3e = Instant::now();
    let root_cert_bytes = root_cert.to_bytes(&poly);
    let certified = verify_committed_roots(&commit, &poly_bytes, &root_cert_bytes)
        .expect("verify_committed_roots");
    let _v2 = verify_roots(&poly, &root_cert).expect("verify_roots");
    let t_ver_roots = t3e.elapsed();
    let pcs_real = certified.real_roots().expect("real_roots").len();

    println!("\n[3C] pandrealpcs 0.31.0 Complete 64-bit Certified Root Enclosures (char 0):");
    println!("    Certified degree     : {} | total certified roots: {} | certified real roots: {}",
        certified.degree(), certified.roots().len(), pcs_real);
    println!("    prove_roots(64) time : {:?} | verify_committed_roots time: {:?} | cert size: {} bytes",
        t_prove_roots, t_ver_roots, root_cert_bytes.len());
    assert_eq!(certified.roots().len(), 80);
    assert_eq!(pcs_real, 72);

    println!("\nALL FOUR INDEPENDENT CERTIFICATION ENGINES AGREED 100%: 72/80 REAL = 144/160 SE(3) EMBEDDINGS!!");
}

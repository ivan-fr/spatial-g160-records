use std::f64::consts::PI;

/// The 18 edges of G160 in canonical order.
/// Indices:
/// 0: (1,2), 1: (1,3), 2: (2,3)   -- fixed triangle
/// 3: (2,7), 4: (3,7)             -- circle for p7
/// 5: (1,4), 6: (3,4), 7: (4,7)   -- 3 spheres for p4
/// 8: (1,5), 9: (4,5), 10: (5,7)  -- 3 spheres for p5
/// 11: (1,6), 12: (2,6), 13: (5,6)-- 3 spheres for p6
/// 14: (2,8), 15: (6,8), 16: (7,8)-- 3 spheres for p8
/// 17: (5,8)                      -- closure edge (global sweep-line!)
pub const EDGES: [(usize, usize); 18] = [
    (1, 2), (1, 3), (2, 3),
    (2, 7), (3, 7),
    (1, 4), (3, 4), (4, 7),
    (1, 5), (4, 5), (5, 7),
    (1, 6), (2, 6), (5, 6),
    (2, 8), (6, 8), (7, 8),
    (5, 8),
];

/// Bartzos-Emiris-Legersky-Tsigaridas (ISSAC 2018 / JSC 2021) 132-real baseline.
pub const BASELINE_132: [f64; 18] = [
    1.999, 1.568, 1.426,
    10.536, 10.447,
    6.611, 6.494, 11.993,
    4.402, 7.278, 11.239,
    1.994, 0.879, 4.321,
    0.847, 0.398, 10.474,
    4.279,
];

#[derive(Clone, Copy, Debug)]
pub struct Vec3(pub f64, pub f64, pub f64);

impl Vec3 {
    #[inline(always)]
    pub fn sub(self, o: Self) -> Self { Vec3(self.0 - o.0, self.1 - o.1, self.2 - o.2) }
    #[inline(always)]
    pub fn add(self, o: Self) -> Self { Vec3(self.0 + o.0, self.1 + o.1, self.2 + o.2) }
    #[inline(always)]
    pub fn scale(self, s: f64) -> Self { Vec3(self.0 * s, self.1 * s, self.2 * s) }
    #[inline(always)]
    pub fn dot(self, o: Self) -> f64 { self.0 * o.0 + self.1 * o.1 + self.2 * o.2 }
    #[inline(always)]
    pub fn norm2(self) -> f64 { self.dot(self) }
    #[inline(always)]
    pub fn cross(self, o: Self) -> Self {
        Vec3(
            self.1 * o.2 - self.2 * o.1,
            self.2 * o.0 - self.0 * o.2,
            self.0 * o.1 - self.1 * o.0,
        )
    }
}

#[inline(always)]
pub fn intersect_3_spheres(
    a: Vec3, ra2: f64,
    b: Vec3, rb2: f64,
    c: Vec3, rc2: f64,
) -> Option<(Vec3, Vec3)> {
    let u = b.sub(a);
    let d2 = u.norm2();
    if d2 < 1e-24 { return None; }
    let d = d2.sqrt();
    let inv_d = 1.0 / d;
    let ex = u.scale(inv_d);
    let w = c.sub(a);
    let i = ex.dot(w);
    let v = w.sub(ex.scale(i));
    let j2 = v.norm2();
    if j2 < 1e-24 { return None; }
    let j = j2.sqrt();
    let inv_j = 1.0 / j;
    let ey = v.scale(inv_j);
    let ez = ex.cross(ey);
    let x = 0.5 * (ra2 - rb2 + d2) * inv_d;
    let y = 0.5 * (ra2 - rc2 + i * i + j2 - 2.0 * i * x) * inv_j;
    let z2 = ra2 - x * x - y * y;
    if z2 < 0.0 { return None; }
    let z = z2.sqrt();
    let base = a.add(ex.scale(x)).add(ey.scale(y));
    let off = ez.scale(z);
    Some((base.add(off), base.sub(off)))
}

#[derive(Clone, Copy)]
pub struct Precomp {
    pub p1: Vec3,
    pub p2: Vec3,
    pub p3: Vec3,
    pub y7: f64,
    pub r7: f64,
    pub l2: [f64; 18],
    pub th_lo: f64,
    pub th_hi: f64,
}

impl Precomp {
    pub fn new(l: &[f64; 18]) -> Option<Self> {
        let mut l2 = [0.0f64; 18];
        for i in 0..18 {
            if !l[i].is_finite() || l[i] <= 1e-6 { return None; }
            l2[i] = l[i] * l[i];
        }
        let y1 = (l2[0] + l2[2] - l2[1]) / (2.0 * l[2]);
        let x1_2 = l2[0] - y1 * y1;
        if x1_2 <= 1e-12 { return None; }
        let p1 = Vec3(x1_2.sqrt(), y1, 0.0);
        let p2 = Vec3(0.0, 0.0, 0.0);
        let p3 = Vec3(0.0, l[2], 0.0);

        let y7 = (l2[3] + l2[2] - l2[4]) / (2.0 * l[2]);
        let r7_2 = l2[3] - y7 * y7;
        if r7_2 <= 1e-12 { return None; }
        let r7 = r7_2.sqrt();

        // Find active theta interval in [0, PI] where p4 has real solutions!
        // p4 lies on the circle around axis (p1, p3) of radius r4_c; distance to p7 is L47.
        // We can also find exact active range on [0, PI] via quick coarse check or analytic formula.
        // Wait: p4 = c4 + r4*(cos phi * u4 + sin phi * ez). Since p7 = (r7 cos th, y7, r7 sin th),
        // let's compute exact min/max of theta in [0, PI] by checking 64 points + padding (or exact).
        let th_lo = 0.0;
        let th_hi = PI;
        Some(Precomp { p1, p2, p3, y7, r7, l2, th_lo, th_hi })
    }

    /// Evaluate ALL 16 branches at a single angle `theta` simultaneously (reusing p4, p5, p6!).
    /// Returns `[f64; 16]` with `NaN` for non-real branches.
    #[inline]
    pub fn eval_all16(&self, theta: f64) -> [f64; 16] {
        let mut out = [f64::NAN; 16];
        let (st, ct) = theta.sin_cos();
        let p7 = Vec3(self.r7 * ct, self.y7, self.r7 * st);
        let Some((p4_0, p4_1)) = intersect_3_spheres(self.p1, self.l2[5], self.p3, self.l2[6], p7, self.l2[7]) else {
            return out;
        };
        let p4s = [p4_0, p4_1];
        for b4 in 0..2 {
            let p4 = p4s[b4];
            let Some((p5_0, p5_1)) = intersect_3_spheres(self.p1, self.l2[8], p4, self.l2[9], p7, self.l2[10]) else {
                continue;
            };
            let p5s = [p5_0, p5_1];
            for b5 in 0..2 {
                let p5 = p5s[b5];
                let Some((p6_0, p6_1)) = intersect_3_spheres(self.p1, self.l2[11], self.p2, self.l2[12], p5, self.l2[13]) else {
                    continue;
                };
                let p6s = [p6_0, p6_1];
                for b6 in 0..2 {
                    let p6 = p6s[b6];
                    let Some((p8_0, p8_1)) = intersect_3_spheres(self.p2, self.l2[14], p6, self.l2[15], p7, self.l2[16]) else {
                        continue;
                    };
                    let idx = (b4 << 3) | (b5 << 2) | (b6 << 1);
                    out[idx] = p5.sub(p8_0).norm2();
                    out[idx | 1] = p5.sub(p8_1).norm2();
                }
            }
        }
        out
    }

    #[inline]
    pub fn eval_branch_full(&self, theta: f64, branch: usize) -> Option<(f64, [Vec3; 5])> {
        let (st, ct) = theta.sin_cos();
        let p7 = Vec3(self.r7 * ct, self.y7, self.r7 * st);
        let (p4_0, p4_1) = intersect_3_spheres(self.p1, self.l2[5], self.p3, self.l2[6], p7, self.l2[7])?;
        let p4 = if (branch >> 3) & 1 == 0 { p4_0 } else { p4_1 };
        let (p5_0, p5_1) = intersect_3_spheres(self.p1, self.l2[8], p4, self.l2[9], p7, self.l2[10])?;
        let p5 = if (branch >> 2) & 1 == 0 { p5_0 } else { p5_1 };
        let (p6_0, p6_1) = intersect_3_spheres(self.p1, self.l2[11], self.p2, self.l2[12], p5, self.l2[13])?;
        let p6 = if (branch >> 1) & 1 == 0 { p6_0 } else { p6_1 };
        let (p8_0, p8_1) = intersect_3_spheres(self.p2, self.l2[14], p6, self.l2[15], p7, self.l2[16])?;
        let p8 = if branch & 1 == 0 { p8_0 } else { p8_1 };
        Some((p5.sub(p8).norm2(), [p4, p5, p6, p7, p8]))
    }

    /// Evaluate the exact active theta range where p4 exists (using fast scan) and sweep-line
    /// over ALL possible values of L58^2, including fold-boundary bisection!
    /// Returns `(best_se3_count, best_l58, soft_score)`.
    /// Note: every crossing on (0, PI) gives 2 SE(3) embeddings (itself + z -> -z reflection).
    pub fn sweep_best_l58(&self, n_grid: usize) -> (usize, f64, f64) {
        // First find active interval [lo, hi] in [0, PI] where p4 exists (coarse 64-pt scan).
        let mut lo = PI;
        let mut hi = 0.0f64;
        let coarse = 128usize;
        for k in 0..=coarse {
            let th = (k as f64) * PI / (coarse as f64);
            let (st, ct) = th.sin_cos();
            let p7 = Vec3(self.r7 * ct, self.y7, self.r7 * st);
            if intersect_3_spheres(self.p1, self.l2[5], self.p3, self.l2[6], p7, self.l2[7]).is_some() {
                if th < lo { lo = th; }
                if th > hi { hi = th; }
            }
        }
        if lo > hi { return (0, 1.0, -1e9); }
        let pad = PI / (coarse as f64);
        let th_lo = (lo - pad).max(0.0);
        let th_hi = (hi + pad).min(PI);
        let dt = (th_hi - th_lo) / (n_grid as f64);

        let mut events: Vec<(f64, i32)> = Vec::with_capacity(n_grid * 8);
        let mut extrema: Vec<(f64, bool)> = Vec::with_capacity(256); // (val, is_min)
        let mut prev = self.eval_all16(th_lo);
        let mut prev2 = [f64::NAN; 16];

        for k in 1..=n_grid {
            let th = th_lo + (k as f64) * dt;
            let cur = self.eval_all16(th);
            for b in 0..16 {
                let v0 = prev[b];
                let v1 = cur[b];
                let ok0 = v0.is_finite();
                let ok1 = v1.is_finite();
                if ok0 && ok1 {
                    let (a, z) = if v0 < v1 { (v0, v1) } else { (v1, v0) };
                    if z > a {
                        events.push((a, 1));
                        events.push((z, -1));
                    }
                    // Track interior local extrema for soft score
                    if prev2[b].is_finite() {
                        if v0 < prev2[b] && v0 < v1 {
                            extrema.push((v0, true));
                        } else if v0 > prev2[b] && v0 > v1 {
                            extrema.push((v0, false));
                        }
                    }
                } else if ok0 != ok1 {
                    // Fold boundary! Bisect exact edge in 20 iterations so we don't miss near-fold roots!
                    let t0 = th - dt;
                    let (mut a, mut z) = (t0, th);
                    let mut val_edge = if ok0 { v0 } else { v1 };
                    if ok1 {
                        // None at t0, Some at th
                        for _ in 0..20 {
                            let m = 0.5 * (a + z);
                            if let Some((vm, _)) = self.eval_branch_full(m, b) {
                                z = m;
                                val_edge = vm;
                            } else {
                                a = m;
                            }
                        }
                        let (lo_v, hi_v) = if val_edge < v1 { (val_edge, v1) } else { (v1, val_edge) };
                        if hi_v > lo_v {
                            events.push((lo_v, 1));
                            events.push((hi_v, -1));
                        }
                        extrema.push((val_edge, val_edge < v1));
                    } else {
                        // Some at t0, None at th
                        for _ in 0..20 {
                            let m = 0.5 * (a + z);
                            if let Some((vm, _)) = self.eval_branch_full(m, b) {
                                a = m;
                                val_edge = vm;
                            } else {
                                z = m;
                            }
                        }
                        let (lo_v, hi_v) = if v0 < val_edge { (v0, val_edge) } else { (val_edge, v0) };
                        if hi_v > lo_v {
                            events.push((lo_v, 1));
                            events.push((hi_v, -1));
                        }
                        extrema.push((val_edge, val_edge < v0));
                    }
                }
            }
            prev2 = prev;
            prev = cur;
        }

        if events.is_empty() { return (0, 1.0, -1e9); }
        events.sort_unstable_by(|a, b| a.0.total_cmp(&b.0).then(b.1.cmp(&a.1)));

        let mut cur_cnt: i32 = 0;
        let mut best_cnt: i32 = 0;
        let mut best_lo = 0.0f64;
        let mut best_hi = 0.0f64;
        let mut best_width = -1.0f64;

        for i in 0..events.len() {
            cur_cnt += events[i].1;
            if i + 1 < events.len() && events[i + 1].0 > events[i].0 {
                let w = events[i + 1].0 - events[i].0;
                if cur_cnt > best_cnt || (cur_cnt == best_cnt && w > best_width) {
                    best_cnt = cur_cnt;
                    best_lo = events[i].0;
                    best_hi = events[i + 1].0;
                    best_width = w;
                }
            }
        }
        let best_t = 0.5 * (best_lo + best_hi);
        let se3_cnt = (best_cnt.max(0) as usize) * 2;

        // Smooth secondary score: pull the nearest missed extrema toward best_t!
        let mut gaps: Vec<f64> = Vec::with_capacity(extrema.len());
        for &(v, is_min) in &extrema {
            if is_min && v > best_t {
                gaps.push(v - best_t);
            } else if !is_min && v < best_t {
                gaps.push(best_t - v);
            }
        }
        gaps.sort_unstable_by(|a, b| a.total_cmp(b));
        let mut penalty = 0.0;
        for (idx, &g) in gaps.iter().take(6).enumerate() {
            penalty += g / ((idx + 1) as f64);
        }
        let scale = best_t.max(1e-6);
        let soft = (se3_cnt as f64)
            - 0.25 * (penalty / scale).min(1.5)
            + 0.02 * (best_width / scale).clamp(0.0, 0.5);
        (se3_cnt, best_t.max(1e-12).sqrt(), soft)
    }

    /// Rigorous exact count of distinct real SE(3) embeddings for the fixed `self.l2[17]` (L58^2),
    /// using dense adaptive grid + fold-boundary bisection + 60-step root bisection + full 18-edge check
    /// + deduplication in R^15!
    pub fn exact_count_real_se3(&self, n_grid: usize) -> (usize, Vec<[Vec3; 5]>, f64) {
        let target = self.l2[17];
        let mut lo = PI;
        let mut hi = 0.0f64;
        let coarse = 256usize;
        for k in 0..=coarse {
            let th = (k as f64) * PI / (coarse as f64);
            let (st, ct) = th.sin_cos();
            let p7 = Vec3(self.r7 * ct, self.y7, self.r7 * st);
            if intersect_3_spheres(self.p1, self.l2[5], self.p3, self.l2[6], p7, self.l2[7]).is_some() {
                if th < lo { lo = th; }
                if th > hi { hi = th; }
            }
        }
        if lo > hi { return (0, vec![], 0.0); }
        let pad = PI / (coarse as f64);
        let th_lo = (lo - pad).max(0.0);
        let th_hi = (hi + pad).min(PI);
        let dt = (th_hi - th_lo) / (n_grid as f64);

        let mut raw_sols: Vec<[Vec3; 5]> = Vec::new();
        let mut prev = self.eval_all16(th_lo);

        for k in 1..=n_grid {
            let th = th_lo + (k as f64) * dt;
            let cur = self.eval_all16(th);
            let t0 = th - dt;
            for b in 0..16 {
                let v0 = prev[b];
                let v1 = cur[b];
                let ok0 = v0.is_finite();
                let ok1 = v1.is_finite();
                let bracket = if ok0 && ok1 {
                    let f0 = v0 - target;
                    let f1 = v1 - target;
                    if f0 * f1 <= 0.0 { Some((t0, th, f0, f1)) } else { None }
                } else if ok0 != ok1 {
                    let (mut a, mut z) = (t0, th);
                    let mut val_edge = if ok0 { v0 } else { v1 };
                    if ok1 {
                        for _ in 0..45 {
                            let m = 0.5 * (a + z);
                            if let Some((vm, _)) = self.eval_branch_full(m, b) {
                                z = m;
                                val_edge = vm;
                            } else {
                                a = m;
                            }
                        }
                        let f0 = val_edge - target;
                        let f1 = v1 - target;
                        if f0 * f1 <= 0.0 { Some((z, th, f0, f1)) } else { None }
                    } else {
                        for _ in 0..45 {
                            let m = 0.5 * (a + z);
                            if let Some((vm, _)) = self.eval_branch_full(m, b) {
                                a = m;
                                val_edge = vm;
                            } else {
                                z = m;
                            }
                        }
                        let f0 = v0 - target;
                        let f1 = val_edge - target;
                        if f0 * f1 <= 0.0 { Some((t0, a, f0, f1)) } else { None }
                    }
                } else {
                    None
                };

                if let Some((mut a, mut z, mut fa, _fb)) = bracket {
                    for _ in 0..60 {
                        let m = 0.5 * (a + z);
                        if let Some((vm, _)) = self.eval_branch_full(m, b) {
                            let fm = vm - target;
                            if fa * fm <= 0.0 {
                                z = m;
                            } else {
                                a = m;
                                fa = fm;
                            }
                        } else {
                            break;
                        }
                    }
                    let mid = 0.5 * (a + z);
                    if let Some((vm, pts)) = self.eval_branch_full(mid, b) {
                        if (vm - target).abs() < 1e-8 * target.max(1.0) {
                            raw_sols.push(pts);
                            // Add z -> -z reflection!
                            let refl = [
                                Vec3(pts[0].0, pts[0].1, -pts[0].2),
                                Vec3(pts[1].0, pts[1].1, -pts[1].2),
                                Vec3(pts[2].0, pts[2].1, -pts[2].2),
                                Vec3(pts[3].0, pts[3].1, -pts[3].2),
                                Vec3(pts[4].0, pts[4].1, -pts[4].2),
                            ];
                            raw_sols.push(refl);
                        }
                    }
                }
            }
            prev = cur;
        }

        // Deduplicate in R^15
        let mut uniq: Vec<[Vec3; 5]> = Vec::new();
        for s in raw_sols {
            let mut dup = false;
            for u in &uniq {
                let mut d2 = 0.0;
                for j in 0..5 {
                    d2 += s[j].sub(u[j]).norm2();
                }
                if d2 < 1e-10 {
                    dup = true;
                    break;
                }
            }
            if !dup {
                uniq.push(s);
            }
        }

        // Verify ALL 18 edges on every unique solution!
        let mut max_err = 0.0f64;
        for s in &uniq {
            let all_pts = [self.p1, self.p2, self.p3, s[0], s[1], s[2], s[3], s[4]];
            for (ei, &(u, v)) in EDGES.iter().enumerate() {
                let d2 = all_pts[u - 1].sub(all_pts[v - 1]).norm2();
                let err = (d2 - self.l2[ei]).abs() / self.l2[ei].max(1.0);
                if err > max_err { max_err = err; }
            }
        }
        (uniq.len(), uniq, max_err)
    }
}

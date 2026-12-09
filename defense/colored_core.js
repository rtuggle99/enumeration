// ============================================================
// core: fully triply-separated k-color point sets (thesis Ch. 5) and all of
// their non-crossing k-sequential-chromatic Hamiltonian paths.
// The generator is a port of generate_point_set in ksequential.jl; every set
// it returns is checked against the definition (each of the three colors of
// every consecutive triple can be cut off from the other two by a line). The
// paths are found by exhaustive search, not by the theorems' shortcuts.
// Pure functions; also loaded by the tests.
// ============================================================
function mulberry32(a) { return function () { a |= 0; a = a + 0x6D2B79F5 | 0; let t = Math.imul(a ^ a >>> 15, 1 | a); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }
const cross2 = (o, a, b) => (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0]);
const dot = (a, b) => a[0] * b[0] + a[1] * b[1];
const mod1 = (i, k) => ((i - 1) % k + k) % k + 1;            // 1-based cyclic index

function generatePointSet(k, n, jitter, rand) {
  const randn = () => { let u = 0, v = 0; while (u === 0) u = rand(); while (v === 0) v = rand(); return Math.sqrt(-2 * Math.log(u)) * Math.cos(2 * Math.PI * v); };
  const R = 3.5;
  const raw = [...Array(k)].map(() => [R * randn(), R * randn()]);
  const cen = [raw.reduce((s, p) => s + p[0], 0) / k, raw.reduce((s, p) => s + p[1], 0) / k];
  const centers = raw.slice().sort((p, q) => Math.atan2(p[1] - cen[1], p[0] - cen[0]) - Math.atan2(q[1] - cen[1], q[0] - cen[0]));
  const C = (i) => centers[mod1(i, k) - 1];
  const sepN = [], sepO = [];
  for (let i = 1; i <= k; i++) {
    const c = C(i);
    let u = [C(i - 1)[0] - c[0], C(i - 1)[1] - c[1]]; let L = Math.hypot(...u); u = [u[0] / L, u[1] / L];
    let v = [C(i + 1)[0] - c[0], C(i + 1)[1] - c[1]]; L = Math.hypot(...v); v = [v[0] / L, v[1] / L];
    const uv = [u[0] + v[0], u[1] + v[1]], Luv = Math.hypot(...uv);
    const toward = Luv < 1e-8 ? [-u[1], u[0]] : [uv[0] / Luv, uv[1] / Luv];
    const nrm = [-toward[0], -toward[1]];
    sepN.push(nrm); sepO.push(dot(c, nrm));
  }
  const N = (i) => sepN[mod1(i, k) - 1], O = (i) => sepO[mod1(i, k) - 1];
  let minEdge = Infinity; for (let i = 1; i <= k; i++) minEdge = Math.min(minEdge, Math.hypot(C(i + 1)[0] - C(i)[0], C(i + 1)[1] - C(i)[1]));
  const pts = [];
  for (let i = 1; i <= k; i++) {
    const nrm = N(i), tang = [-nrm[1], nrm[0]], ci = C(i);
    let dm = minEdge;
    for (const j of [i - 1, i + 1]) { const M = O(j) - dot(ci, N(j)), a = dot(nrm, N(j)); if (a > 1e-10) dm = Math.min(dm, M / a); }
    dm *= 0.9;
    let lm = minEdge;
    for (const j of [i - 1, i + 1]) { const M = O(j) - dot(ci, N(j)), a = dot(nrm, N(j)), b = Math.abs(dot(tang, N(j))); if (b > 1e-10) lm = Math.min(lm, (M - dm * a) / b); }
    lm = Math.max(0, lm * 0.9);
    const slot = n === 1 ? dm * 0.5 : dm * 0.8 / (n - 1);
    for (let j = 1; j <= n; j++) {
      const base = n === 1 ? dm * 0.5 : dm * (0.1 + 0.8 * (j - 1) / (n - 1));
      const depth = Math.min(dm * 0.95, Math.max(dm * 0.05, base + slot * 0.3 * (2 * rand() - 1)));
      const lat = jitter * lm * (2 * rand() - 1);
      pts.push({ x: ci[0] + depth * nrm[0] + lat * tang[0], y: ci[1] + depth * nrm[1] + lat * tang[1], c: i });
    }
  }
  return { k, n, pts, sepN, sepO };
}

// --- checks on a point set ---
function hull(ps) {
  const p = ps.slice().sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  if (p.length < 3) return p;
  const half = (seq) => { const h = []; for (const q of seq) { while (h.length >= 2 && cross2(h[h.length - 2], h[h.length - 1], q) <= 0) h.pop(); h.push(q); } return h; };
  const lo = half(p), up = half(p.slice().reverse());
  return lo.slice(0, -1).concat(up.slice(0, -1));
}
// two finite point sets can be cut apart by a line iff some line through an edge
// direction of one of their hulls (or a slight turn of it) separates them;
// equivalently, their convex hulls are disjoint. Test: no hull edge of one
// crosses or touches the other's hull, and neither contains a point of the other.
function separable(A, B) {
  const HA = hull(A), HB = hull(B);
  const inside = (H, q) => { if (H.length < 3) return false; for (let i = 0; i < H.length; i++) if (cross2(H[i], H[(i + 1) % H.length], q) <= 0) return false; return true; };
  const segs = (H) => H.length === 1 ? [[H[0], H[0]]] : H.map((p, i) => [p, H[(i + 1) % H.length]]).slice(0, H.length === 2 ? 1 : H.length);
  for (const [a, b] of segs(HA)) for (const [c, d] of segs(HB)) if (segsTouch(a, b, c, d)) return false;
  if (A.some(q => inside(HB, q)) || B.some(q => inside(HA, q))) return false;
  return true;
}
function segsTouch(a, b, c, d) {
  const o1 = Math.sign(cross2(a, b, c)), o2 = Math.sign(cross2(a, b, d)), o3 = Math.sign(cross2(c, d, a)), o4 = Math.sign(cross2(c, d, b));
  if (o1 !== o2 && o3 !== o4) return true;
  const on = (p, q, r) => Math.min(p[0], q[0]) <= r[0] && r[0] <= Math.max(p[0], q[0]) && Math.min(p[1], q[1]) <= r[1] && r[1] <= Math.max(p[1], q[1]);
  return (o1 === 0 && on(a, b, c)) || (o2 === 0 && on(a, b, d)) || (o3 === 0 && on(c, d, a)) || (o4 === 0 && on(c, d, b));
}
function fullyTriplySeparated(S) {
  const by = (i) => S.pts.filter(p => p.c === mod1(i, S.k)).map(p => [p.x, p.y]);
  for (let i = 1; i <= S.k; i++) {
    const T = [by(i - 1), by(i), by(i + 1)];
    for (let a = 0; a < 3; a++) if (!separable(T[a], T[(a + 1) % 3].concat(T[(a + 2) % 3]))) return false;
  }
  return true;
}
function generalPosition(S) {
  const P = S.pts.map(p => [p.x, p.y]);
  let scale = 0; for (const p of P) scale = Math.max(scale, Math.abs(p[0]), Math.abs(p[1]));
  for (let i = 0; i < P.length; i++) for (let j = i + 1; j < P.length; j++) {
    if (Math.hypot(P[i][0] - P[j][0], P[i][1] - P[j][1]) < 0.012 * scale) return false;       // too close to draw
    for (let l = j + 1; l < P.length; l++) if (Math.abs(cross2(P[i], P[j], P[l])) < 1e-6 * scale * scale) return false;
  }
  return true;
}

// --- every non-crossing k-sequential-chromatic Hamiltonian path (and cycle) ---
// A path is directed: each step goes from color i to color i+1 (mod k).
function allSolutions(S, cap, budgetMs) {
  cap = cap || 500; budgetMs = budgetMs || 3000;
  const P = S.pts.map(p => [p.x, p.y]), col = S.pts.map(p => p.c), N = P.length, k = S.k;
  const byColor = [...Array(k + 1)].map(() => []);
  col.forEach((c, i) => byColor[c].push(i));
  const used = new Array(N).fill(false), path = [], paths = [];
  let cycles = 0, stopped = false; const t0 = Date.now(); let ticks = 0;
  const crosses = (a, b) => {
    for (let i = 0; i + 1 < path.length; i++) {
      const c = path[i], d = path[i + 1];
      if (c === a || c === b || d === a || d === b) continue;
      const o1 = cross2(P[a], P[b], P[c]), o2 = cross2(P[a], P[b], P[d]), o3 = cross2(P[c], P[d], P[a]), o4 = cross2(P[c], P[d], P[b]);
      if (((o1 > 0 && o2 < 0) || (o1 < 0 && o2 > 0)) && ((o3 > 0 && o4 < 0) || (o3 < 0 && o4 > 0))) return true;
    }
    return false;
  };
  const rec = () => {
    if (stopped) return;
    if ((++ticks & 4095) === 0 && Date.now() - t0 > budgetMs) { stopped = true; return; }
    if (path.length === N) {
      if (paths.length < cap) paths.push(path.slice());
      // a cycle: the last point's color is followed by the first's, and the closing edge crosses nothing
      const a = path[N - 1], b = path[0];
      if (mod1(col[a] + 1, k) === col[b]) { path.shift(); const x = crosses(a, b); path.unshift(b); if (!x) cycles++; }
      return;
    }
    const v = path[path.length - 1], next = mod1(col[v] + 1, k);
    for (const w of byColor[next]) {
      if (used[w] || crosses(v, w)) continue;
      used[w] = true; path.push(w); rec(); path.pop(); used[w] = false;
      if (stopped) return;
    }
  };
  for (let s = 0; s < N && !stopped; s++) { used[s] = true; path.push(s); rec(); path.pop(); used[s] = false; }
  return { paths, count: paths.length, cycles: cycles / N, complete: !stopped && paths.length < cap };
}


// --- the same paths, found with Theorem (pi* is the ascending or descending spiral of P*) ---
// For each start p (color i) and end q (color i-1, so the colors come out right), the rest of the
// path must visit each color's remaining points in order of distance from its separating line,
// all nearest-first or all farthest-first. Each such candidate is then checked directly: every
// step goes to the next color and no two edges cross. The tests compare this with allSolutions.
function spiralSolutions(S) {
  const P = S.pts.map(p => [p.x, p.y]), col = S.pts.map(p => p.c), N = P.length, k = S.k;
  const depth = (idx) => dot(P[idx], S.sepN[col[idx] - 1]) - S.sepO[col[idx] - 1];
  const byColor = [...Array(k + 1)].map(() => []);
  col.forEach((c, i) => byColor[c].push(i));
  // tentpole order: increasing distance from L_i if the triple (P_{i-1}, P_i, P_{i+1}) turns clockwise, decreasing if not
  const cen = [null]; for (let c = 1; c <= k; c++) { const L = byColor[c]; cen.push([L.reduce((s, i) => s + P[i][0], 0) / L.length, L.reduce((s, i) => s + P[i][1], 0) / L.length]); }
  for (let c = 1; c <= k; c++) {
    const cw = cross2(cen[mod1(c - 1, k)], cen[c], cen[mod1(c + 1, k)]) < 0;
    byColor[c].sort((a, b) => cw ? depth(a) - depth(b) : depth(b) - depth(a));
  }
  const ok = (path) => {
    if (path.length !== N) return false;
    for (let t = 0; t + 1 < N; t++) if (mod1(col[path[t]] + 1, k) !== col[path[t + 1]]) return false;
    for (let a = 0; a + 1 < N; a++) for (let b = a + 2; b + 1 < N; b++) {
      const A = P[path[a]], B = P[path[a + 1]], C2 = P[path[b]], D = P[path[b + 1]];
      const o1 = cross2(A, B, C2), o2 = cross2(A, B, D), o3 = cross2(C2, D, A), o4 = cross2(C2, D, B);
      if (((o1 > 0 && o2 < 0) || (o1 < 0 && o2 > 0)) && ((o3 > 0 && o4 < 0) || (o3 < 0 && o4 > 0))) return false;
    }
    return true;
  };
  const seen = new Set(), paths = [];
  for (let p = 0; p < N; p++) for (const q of byColor[mod1(col[p] - 1, k)]) {
    if (q === p) continue;
    for (const rev of [false, true]) {
      const lists = byColor.map(L => { const r = L.filter(x => x !== p && x !== q); return rev ? r.reverse() : r; });
      const ptr = new Array(k + 1).fill(0), path = [p];
      let c = mod1(col[p] + 1, k), bad = false;
      for (let t = 0; t < N - 2; t++) { if (ptr[c] >= lists[c].length) { bad = true; break; } path.push(lists[c][ptr[c]++]); c = mod1(c + 1, k); }
      if (bad) continue;
      path.push(q);
      const key = path.join(",");
      if (!seen.has(key) && ok(path)) { seen.add(key); paths.push(path); }
    }
  }
  let cycles = 0;
  for (const path of paths) {                    // closing edge: right colors, crosses nothing
    const a = path[N - 1], b = path[0];
    if (mod1(col[a] + 1, k) !== col[b]) continue;
    let x = false;
    for (let t = 1; t + 2 < N && !x; t++) {
      const C2 = P[path[t]], D = P[path[t + 1]], A = P[a], B = P[b];
      const o1 = cross2(A, B, C2), o2 = cross2(A, B, D), o3 = cross2(C2, D, A), o4 = cross2(C2, D, B);
      if (((o1 > 0 && o2 < 0) || (o1 < 0 && o2 > 0)) && ((o3 > 0 && o4 < 0) || (o3 < 0 && o4 > 0))) x = true;
    }
    if (!x) cycles++;
  }
  return { paths, count: paths.length, cycles: cycles / N, complete: true };
}

// --- the spiral check (Theorem: pi* is the ascending or descending spiral of P*) ---
// Here only a light consequence is used for labelling: which color a path starts on.
function makeSet(k, n, seed, jitter) {
  const rand = mulberry32(seed);
  for (let tries = 0; tries < 400; tries++) {
    const S = generatePointSet(k, n, jitter === undefined ? 0.25 : jitter, rand);
    if (!generalPosition(S) || !fullyTriplySeparated(S)) continue;
    S.seedTries = tries;
    return S;
  }
  return null;
}
if (typeof module !== "undefined") module.exports = { spiralSolutions, generatePointSet, fullyTriplySeparated, generalPosition, allSolutions, makeSet, mulberry32, separable, hull };

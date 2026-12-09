// ============================================================
// core: the planar shape and counts of the high-genus construction (thesis Ch. 6,
// "Many Surfaces of High Genus"). Coordinates and triangle lists follow the text:
// strip L_j=(2j,0), H_j=(2j+1,1); E_j=L_j H_j L_{j+1}, O_j=H_j L_{j+1} H_{j+1};
// outer triangle U=(-2,-1), V=(2m+3,-1), W=(m+1/2, 2m+4); a hole in each strip
// triangle (shrunk about its centroid, then nudged so every x-coordinate is new),
// six refined triangles around each hole. Pure functions; also loaded by the tests.
// ============================================================
const TRI = (() => {
  const HOLE = 0.34;                                   // hole size: fraction of its strip triangle

  function planarShape(s) {
    const m = s / 2;
    const V = [], tris = [];                           // V: {x, y, kind: "interior" | "boundary", name}
    const add = (x, y, kind, name) => { V.push({ x, y, kind, name }); return V.length - 1; };
    const L = [], H = [];
    for (let j = 0; j <= m; j++) { L.push(add(2 * j, 0, "interior", `L${j}`)); H.push(add(2 * j + 1, 1, "interior", `H${j}`)); }
    const U = add(-2, -1, "boundary", "U"), Vv = add(2 * m + 3, -1, "boundary", "V"), W = add(m + 0.5, 2 * m + 4, "boundary", "W");
    const T = (a, b, c, group, sub) => tris.push({ v: [a, b, c], group, sub });
    // lower surrounding region
    for (let j = 0; j < m; j++) T(U, L[j], L[j + 1], "lower");
    T(U, Vv, L[m], "lower"); T(Vv, L[m], H[m], "lower");
    // strip triangles, each with a hole and six refined triangles
    let nudge = 0;
    const holes = [];
    const refine = (a, b, c, group) => {
      const cx = (V[a].x + V[b].x + V[c].x) / 3, cy = (V[a].y + V[b].y + V[c].y) / 3;
      const inner = [a, b, c].map(o => {
        nudge++;
        return add(cx + HOLE * (V[o].x - cx) + 0.0137 * nudge / (3 * s + 1), cy + HOLE * (V[o].y - cy), "boundary", "hole");
      });
      const [a2, b2, c2] = inner;
      holes.push(inner);
      const out = [a, b, c], inn = [a2, b2, c2];
      for (let t = 0; t < 3; t++) {                    // the quadrilateral out[t] out[t+1] inn[t+1] inn[t], cut along out[t]-inn[t+1]
        const p = out[t], q = out[(t + 1) % 3], p2 = inn[t], q2 = inn[(t + 1) % 3];
        T(p, q, q2, group); T(p, q2, p2, group);
      }
    };
    for (let j = 0; j < m; j++) refine(L[j], H[j], L[j + 1], `E${j}`);
    for (let j = 0; j < m; j++) refine(H[j], L[j + 1], H[j + 1], `O${j}`);
    // upper surrounding region
    for (let j = 0; j < m; j++) T(W, H[j], H[j + 1], "upper");
    T(U, L[0], H[0], "upper"); T(U, H[0], W, "upper"); T(Vv, W, H[m], "upper");
    // orient every triangle counterclockwise
    for (const t of tris) {
      const [a, b, c] = t.v.map(i => V[i]);
      if ((b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x) < 0) t.v = [t.v[0], t.v[2], t.v[1]];
    }
    return { s, m, V, tris, holes, outer: [U, Vv, W] };
  }

  // the vertical interval a triangle cuts on the line at x (or null)
  function interval(S, t, x) {
    const P = t.v.map(i => S.V[i]), ys = [];
    for (let e = 0; e < 3; e++) {
      const a = P[e], b = P[(e + 1) % 3];
      if ((a.x - x) * (b.x - x) <= 0 && a.x !== b.x) ys.push(a.y + (b.y - a.y) * (x - a.x) / (b.x - a.x));
    }
    return ys.length ? [Math.min(...ys), Math.max(...ys)] : null;
  }
  // below[a] = triangles directly above a (a is below them), using the overlap of open x-projections
  function belowRelation(S) {
    const n = S.tris.length, span = S.tris.map(t => { const xs = t.v.map(i => S.V[i].x); return [Math.min(...xs), Math.max(...xs)]; });
    const above = [...Array(n)].map(() => []);
    for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) {
      const lo = Math.max(span[a][0], span[b][0]), hi = Math.min(span[a][1], span[b][1]);
      if (hi - lo < 1e-9) continue;
      const x = (lo + hi) / 2, ia = interval(S, S.tris[a], x), ib = interval(S, S.tris[b], x);
      if (ia[1] <= ib[0] + 1e-9) above[a].push(b); else if (ib[1] <= ia[0] + 1e-9) above[b].push(a);
      else throw new Error("triangles overlap");
    }
    return above;
  }
  // one bottom-up order of a set of triangles (Kahn's algorithm, ties by lowest centroid)
  function fixedOrder(S, above, ids) {
    const inSet = new Set(ids), indeg = new Map(ids.map(i => [i, 0]));
    for (const a of ids) for (const b of above[a]) if (inSet.has(b)) indeg.set(b, indeg.get(b) + 1);
    const cy = (i) => S.tris[i].v.reduce((s, v) => s + S.V[v].y, 0);
    const ready = ids.filter(i => indeg.get(i) === 0), out = [];
    while (ready.length) {
      ready.sort((p, q) => cy(q) - cy(p)); const i = ready.pop(); out.push(i);
      for (const b of above[i]) if (inSet.has(b)) { indeg.set(b, indeg.get(b) - 1); if (indeg.get(b) === 0) ready.push(b); }
    }
    if (out.length !== ids.length) throw new Error("cycle in the below relation");
    return out;
  }
  // the counted family: lower region, then the E_j lists interleaved, then the O_j lists interleaved, then the upper region
  function countedOrder(S, above, rand) {
    rand = rand || Math.random;
    const ids = (g) => S.tris.map((t, i) => [t, i]).filter(([t]) => g(t.group)).map(([, i]) => i);
    const interleave = (lists) => {
      lists = lists.map(l => l.slice()); const out = [];
      let left = lists.reduce((s, l) => s + l.length, 0);
      while (left) { let r = rand() * left; for (const l of lists) { if (r < l.length) { out.push(l.shift()); break; } r -= l.length; } left--; }
      return out;
    };
    const E = [], O = [];
    for (let j = 0; j < S.m; j++) { E.push(fixedOrder(S, above, ids(g => g === `E${j}`))); O.push(fixedOrder(S, above, ids(g => g === `O${j}`))); }
    return [...fixedOrder(S, above, ids(g => g === "lower")), ...interleave(E), ...interleave(O), ...fixedOrder(S, above, ids(g => g === "upper"))];
  }
  function isBottomUp(order, above) {
    const pos = new Map(order.map((t, k) => [t, k]));
    for (let a = 0; a < above.length; a++) for (const b of above[a]) if (pos.get(a) > pos.get(b)) return false;
    return pos.size === above.length;
  }

  // ---- counts (all as base-10 logarithms where they get big) ----
  const LN10 = Math.log(10);
  function log10Fact(x) {
    if (x < 30) { let s = 0; for (let i = 2; i <= x; i++) s += Math.log10(i); return s; }
    return (x * Math.log(x) - x + 0.5 * Math.log(2 * Math.PI * x) + 1 / (12 * x) - 1 / (360 * x ** 3)) / LN10;
  }
  const sizeN = (s) => 4 * (7 * s + 5) * (5 * s + 7);   // = 140 s^2 + 296 s + 140
  function largestS(n) {                               // the largest even s >= 2 with N(s) <= n, or null
    let s = Math.floor(Math.sqrt(n / 140)) + 2; s -= s % 2;
    while (s >= 2 && sizeN(s) > n) s -= 2;
    return s >= 2 ? s : null;
  }
  function counts(s, n) {
    const m = s / 2, k = 5 * s + 7, r = 7 * s + 5, N = sizeN(s);
    const log10q = 2 * (log10Fact(6 * m) - m * log10Fact(6));
    return { s, m, k, r, N, extra: n - N, pillows: 4 * r, tubes: 4 * r * r, genus: 4 * r * s + 4 * r * r - 4 * r + 1,
             log10q, log10Bound: 8 * r * log10q, log10Fact: log10Fact(n) };
  }
  return { planarShape, belowRelation, fixedOrder, countedOrder, isBottomUp, counts, largestS, sizeN, log10Fact, interval };
})();
if (typeof module !== "undefined") module.exports = TRI;

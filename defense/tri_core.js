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
  // ---- placing the pillows (thesis "Placing the pillows" / "Choosing ports") ----
  // A_i = (i*sp, 0, 0), B_j = (0, Y0, j*sp), i, j in {-r..-1, 1..r}; M_A(x,y,z) = (x,y,z), M_B(x,y,z) = (z,-y,-x).
  // Local z = +delta*h on the right sheet (side +1), -delta*h on the left (side -1).
  // ports[key][side] lists that sheet's r ports in bottom-up order; they are matched to neighbours in
  // increasing exit slope Y0/|j|, i.e. the lowest port goes to the farthest neighbour (|j| = r).
  // The right sheet faces the positive-indexed neighbours, the left sheet the negative-indexed ones.
  // A tube is the boundary of conv(F u F') with the two port interiors removed.
  const idx = (r) => [...Array(2 * r).keys()].map(k => (k < r ? k - r : k - r + 1));
  function layout(S, ports, o) {
    const { Y0, lam, delta, sp } = o;
    const AI = o.A || idx(o.r), BJ = o.B || idx(o.r);
    // the neighbours one sheet faces, in increasing exit slope (farthest first)
    const facingList = (others, side) => others.filter(k => Math.sign(k) === side).sort((a, b) => Math.abs(b) - Math.abs(a));
    const xs = S.V.map(v => v.x), ys = S.V.map(v => v.y);
    const mx = (Math.min(...xs) + Math.max(...xs)) / 2, my = (Math.min(...ys) + Math.max(...ys)) / 2;
    const loc = (v, side) => [v.x - mx, v.y - my, side * delta * (v.kind === "interior" ? 1 : 0)];
    const place = (line, i, [x, y, z]) => line === "A" ? [i * sp + lam * x, lam * y, lam * z]
                                                      : [lam * z, Y0 - lam * y, i * sp - lam * x];
    const P = (line, i, side, vi) => place(line, i, loc(S.V[vi], side));
    const faces = [], tubes = [], errors = [];
    const pillows = [];
    for (const i of AI) pillows.push({ line: "A", i, key: "A" + i });
    for (const j of BJ) pillows.push({ line: "B", i: j, key: "B" + j });
    for (const pl of pillows) for (const side of [1, -1]) {
      const used = new Set(ports[pl.key][side]);
      S.tris.forEach((t, ti) => {
        if (used.has(ti)) return;
        faces.push({ kind: "sheet", pillow: pl.key, side, group: t.group, tri: ti, ids: t.v.map(v => `${pl.key}:${side}:${v}`),
                     q: t.v.map(v => P(pl.line, pl.i, side, v)) });
      });
    }
    // a boundary vertex is shared by the two sheets: give it one id
    for (const f of faces) f.ids = f.ids.map(id => { const [k, , v] = id.split(":"); return S.V[+v].kind === "interior" ? id : `${k}:0:${v}`; });
    const sub = (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
    const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
    const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
    for (const i of AI) for (const j of BJ) {
      const sa = Math.sign(j), sb = Math.sign(i);
      const fa = ports["A" + i][sa][facingList(BJ, sa).indexOf(j)], fb = ports["B" + j][sb][facingList(AI, sb).indexOf(i)];
      const vid = (key, side, v) => S.V[v].kind === "interior" ? `${key}:${side}:${v}` : `${key}:0:${v}`;
      const pts = [...S.tris[fa].v.map(v => ({ p: P("A", i, sa, v), id: vid("A" + i, sa, v), port: 0 })),
                   ...S.tris[fb].v.map(v => ({ p: P("B", j, sb, v), id: vid("B" + j, sb, v), port: 1 }))];
      // convex hull of six points, by brute force over triples
      const hull = [];
      const scale = Math.max(...pts.flatMap(a => pts.map(b => Math.hypot(...sub(a.p, b.p)))));
      for (let a = 0; a < 6; a++) for (let b = a + 1; b < 6; b++) for (let c = b + 1; c < 6; c++) {
        const n = cross(sub(pts[b].p, pts[a].p), sub(pts[c].p, pts[a].p)), nl = Math.hypot(...n);
        if (nl < 1e-14) continue;
        let pos = 0, neg = 0;
        for (let d = 0; d < 6; d++) if (d !== a && d !== b && d !== c) {
          const s = dot(n, sub(pts[d].p, pts[a].p)) / nl;
          if (s > 1e-9 * scale) pos++; else if (s < -1e-9 * scale) neg++;
        }
        if (pos && neg) continue;
        if (pos + neg < 3) errors.push(`tube A${i}-B${j}: coplanar hull points`);
        hull.push(pos ? [a, c, b] : [a, b, c]);       // outward orientation
      }
      const isPort = (f, k) => f.every(x => pts[x].port === k);
      if (!hull.some(f => isPort(f, 0)) || !hull.some(f => isPort(f, 1))) errors.push(`tube A${i}-B${j}: a port is not a hull face`);
      const tf = hull.filter(f => !isPort(f, 0) && !isPort(f, 1)).map(f => ({ kind: "tube", tube: `A${i}-B${j}`, q: f.map(x => pts[x].p), ids: f.map(x => pts[x].id) }));
      tubes.push({ i, j, fa, fb, sa, sb, faces: tf });
      faces.push(...tf);
    }
    return { faces, tubes, errors, pillows };
  }
  // random ports for a small picture: each sheet gets its own counted bottom-up order, and
  // r of its strip triangles are taken as ports in that order
  // Ports listed in slope order are admissible for viewing direction (c, 1) if, whenever two of them
  // overlap across that direction, the one met first along it comes first (gets the smaller slope).
  function viewingOK(S, list, c) {
    const xs = S.V.map(v => v.x), ys = S.V.map(v => v.y);
    const mx = (Math.min(...xs) + Math.max(...xs)) / 2, my = (Math.min(...ys) + Math.max(...ys)) / 2;
    const P = (vi) => [S.V[vi].x - mx, S.V[vi].y - my];
    const xi = (p) => p[0] - c * p[1];
    for (let a = 0; a < list.length; a++) for (let b = a + 1; b < list.length; b++) {
      const A = S.tris[list[a]].v.map(P), B = S.tris[list[b]].v.map(P);
      const lo = Math.max(Math.min(...A.map(xi)), Math.min(...B.map(xi))), hi = Math.min(Math.max(...A.map(xi)), Math.max(...B.map(xi)));
      if (hi - lo < 1e-12) continue;
      const x0 = (lo + hi) / 2;
      const span = (T) => {                           // the t-interval of the line (x0 + c t, t) inside T
        const ts = [];
        for (let e = 0; e < 3; e++) {
          const p = T[e], q = T[(e + 1) % 3], fp = xi(p) - x0, fq = xi(q) - x0;
          if (fp * fq <= 0 && fp !== fq) { const u = fp / (fp - fq); ts.push(p[1] + u * (q[1] - p[1])); }
        }
        return [Math.min(...ts), Math.max(...ts)];
      };
      if (span(A)[0] > span(B)[0]) return false;      // b is below a along the viewing direction
    }
    return true;
  }
  // c for each pillow's viewing direction: B_j - A_i in A_i's local coordinates is (-i sp, Y0, j sp),
  // A_i - B_j in B_j's is (j sp, Y0, i sp)
  const viewC = (key, Y0, sp) => (key[0] === "A" ? -1 : 1) * +key.slice(1) * sp / Y0;
  function randomPorts(S, above, r, rand, Y0, sp, A, B) {
    rand = rand || Math.random;
    A = A || idx(r); B = B || idx(r);
    const out = {};
    for (const [line, mine, others] of [["A", A, B], ["B", B, A]]) for (const i of mine) {
      out[line + i] = {};
      const c = Y0 ? viewC(line + i, Y0, sp) : 0;
      for (const side of [1, -1]) {
        const need = others.filter(k => Math.sign(k) === side).length;
        for (let tries = 0; ; tries++) {
          const ord = countedOrder(S, above, rand).filter(t => /^[EO]/.test(S.tris[t].group)), pos = new Set();
          while (pos.size < need) pos.add(Math.floor(rand() * ord.length));
          const list = [...pos].sort((x, y) => x - y).map(k => ord[k]);
          if (viewingOK(S, list, c) || tries > 500) { out[line + i][side] = list; break; }
        }
      }
    }
    return out;
  }
  return { planarShape, belowRelation, fixedOrder, countedOrder, isBottomUp, counts, largestS, sizeN, log10Fact, interval, layout, randomPorts, idx, viewingOK, viewC };
})();
if (typeof module !== "undefined") module.exports = TRI;

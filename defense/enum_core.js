// ============================================================
// core: the Chapter 4 search trees on a straight-line graph, ported from
// path_experiments.jl (Trees 1-4 for non-crossing Hamiltonian paths, Tree 5,
// my cycle search) and cycle_experiments.jl (Yamanaka et al.'s family tree of
// surrounding polygons, with the missing Case 3 check, complete graphs only).
// Undirected graphs. Pure functions; also loaded by the tests.
// ============================================================
function orient(a, b, c) { const v = (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]); return (v > 0) - (v < 0); }
const onSeg = (a, b, c) => Math.min(a[0], b[0]) <= c[0] && c[0] <= Math.max(a[0], b[0]) && Math.min(a[1], b[1]) <= c[1] && c[1] <= Math.max(a[1], b[1]);
function segIntersect(a, b, c, d) {
  const o1 = orient(a, b, c), o2 = orient(a, b, d), o3 = orient(c, d, a), o4 = orient(c, d, b);
  if (o1 !== o2 && o3 !== o4) return true;
  if (o1 === 0 && onSeg(a, b, c)) return true;
  if (o2 === 0 && onSeg(a, b, d)) return true;
  if (o3 === 0 && onSeg(c, d, a)) return true;
  if (o4 === 0 && onSeg(c, d, b)) return true;
  return false;
}

// An instance: points relabelled 0..n-1 in lexicographic order (x, then y), so
// a < b means a precedes b. `order[i]` is the original index of point i.
// Edges through a third point are dropped. Pivot: smallest degree, ties by order.
function makeInstance(pts, edges) {
  const n = pts.length;
  const order = pts.map((p, i) => i).sort((i, j) => pts[i][0] - pts[j][0] || pts[i][1] - pts[j][1]);
  const rank = []; order.forEach((o, i) => rank[o] = i);
  const P = order.map(o => pts[o]);
  const has = Array.from({ length: n }, () => new Array(n).fill(false));
  for (const [a0, b0] of edges) {
    const a = rank[a0], b = rank[b0];
    if (a === b) continue;
    let through = false;
    for (let k = 0; k < n; k++) if (k !== a && k !== b && orient(P[a], P[b], P[k]) === 0 && onSeg(P[a], P[b], P[k])) { through = true; break; }
    if (through) continue;
    has[a][b] = has[b][a] = true;
  }
  const nb = has.map(row => row.map((x, j) => x ? j : -1).filter(j => j >= 0));
  const eid = Array.from({ length: n }, () => new Array(n).fill(-1)), ends = [];
  for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) if (has[a][b]) { eid[a][b] = eid[b][a] = ends.length; ends.push([a, b]); }
  const crosses = ends.map(() => []);
  for (let i = 0; i < ends.length; i++) for (let j = i + 1; j < ends.length; j++) {
    const [a, b] = ends[i], [c, d] = ends[j];
    if (a === c || a === d || b === c || b === d) continue;
    if (segIntersect(P[a], P[b], P[c], P[d])) { crosses[i].push(j); crosses[j].push(i); }
  }
  const deg = nb.map(x => x.length);
  let pivot = 0; for (let v = 1; v < n; v++) if (deg[v] < deg[pivot]) pivot = v;
  return { n, P, order, has, nb, eid, ends, crosses, pivot, m: ends.length };
}

// ---- the state of a search: the path (tail first) and the forbidden edges ----
class St {
  constructor(I) { this.I = I; this.path = []; this.inp = new Array(I.n).fill(false); this.cross = new Array(I.m).fill(0);
    this.forbH = new Set(); this.forbT = new Set(); this.fstack = []; }
  get L() { return this.path.length; }
  tailv() { return this.path[0]; }
  headv() { return this.path[this.path.length - 1]; }
  push(u, tail) {
    const other = this.L === 0 ? -1 : (tail ? this.tailv() : this.headv());
    if (tail) this.path.unshift(u); else this.path.push(u);
    this.inp[u] = true;
    if (other >= 0) for (const j of this.I.crosses[this.I.eid[u][other]]) this.cross[j]++;
  }
  pop(tail) {
    const u = tail ? this.path.shift() : this.path.pop();
    this.inp[u] = false;
    if (this.L > 0) { const other = tail ? this.tailv() : this.headv(); for (const j of this.I.crosses[this.I.eid[u][other]]) this.cross[j]--; }
  }
  usable(v, w) { return this.cross[this.I.eid[v][w]] === 0; }
  forbid(p, g, tail) { const F = tail ? this.forbT : this.forbH, k = p * 64 + g; if (F.has(k)) return; F.add(k); this.fstack.push([p, g, tail]); }
  unforbidTo(k) { while (this.fstack.length > k) { const [p, g, tail] = this.fstack.pop(); (tail ? this.forbT : this.forbH).delete(p * 64 + g); } }
  // the generators: neighbours of the end, not on the path, edge crossing no path edge, not forbidden
  generators(tail) {
    if (this.L === 0) return [...Array(this.I.n).keys()];
    const p = tail ? this.tailv() : this.headv(), F = tail ? this.forbT : this.forbH;
    return this.I.nb[p].filter(q => !this.inp[q] && this.usable(p, q) && !F.has(p * 64 + q));
  }
  // buildComponents: lab[v] = component (1..k) reached from the generators, 0 if none
  components(tail) {
    const I = this.I, gens = this.generators(tail), lab = new Array(I.n).fill(0), par = gens.map((_, i) => i);
    const find = (x) => { while (par[x] !== x) { par[x] = par[par[x]]; x = par[x]; } return x; };
    const union = (x, y) => { x = find(x); y = find(y); if (x !== y) par[x] = y; };
    gens.forEach((g, gi) => {
      if (lab[g] !== 0) { union(gi, lab[g] - 1); return; }
      lab[g] = gi + 1; const Q = [g];
      for (let qh = 0; qh < Q.length; qh++) {
        const v = Q[qh];
        for (const w of I.nb[v]) {
          if (this.inp[w] || !this.usable(v, w)) continue;
          if (lab[w] === 0) { lab[w] = gi + 1; Q.push(w); } else union(gi, lab[w] - 1);
        }
      }
    });
    const rootid = new Array(gens.length).fill(0); let k = 0; const gcomp = [];
    for (let i = 0; i < gens.length; i++) { const r = find(i); if (!rootid[r]) rootid[r] = ++k; gcomp.push(rootid[r]); }
    for (let v = 0; v < I.n; v++) if (lab[v]) lab[v] = rootid[find(lab[v] - 1)];
    return { k, lab, gens, gcomp };
  }
  // Property 1 (one direction): at most one component, containing every point not on the path
  uniOk(tail) {
    const { k, lab } = this.components(tail);
    if (k > 1) return false;
    for (let v = 0; v < this.I.n; v++) if (!this.inp[v] && lab[v] === 0) return false;
    return true;
  }
  // Algorithm simplifyPrincipal; records its forbids on fstack
  simplify() {
    const I = this.I, H = this.components(false), Tt = this.components(true);
    if (H.k > 2 || Tt.k > 2) return false;
    const keepH = [true, true, true], keepT = [true, true, true];
    const gamma = (tail) => {
      const [C, O] = tail ? [Tt, H] : [H, Tt];
      const [keep, okeep] = tail ? [keepT, keepH] : [keepH, keepT];
      for (let c = 1; c <= C.k; c++) {
        if (!keep[c]) continue;
        let exclusive = false;
        for (let v = 0; v < I.n; v++) if (C.lab[v] === c && !(O.lab[v] !== 0 && okeep[O.lab[v]])) { exclusive = true; break; }
        if (!exclusive) continue;
        const p = tail ? this.tailv() : this.headv();
        C.gens.forEach((g, i) => { if (C.gcomp[i] !== c && keep[C.gcomp[i]]) this.forbid(p, g, tail); });
        for (let c2 = 1; c2 <= C.k; c2++) if (c2 !== c) keep[c2] = false;
        return true;
      }
      return false;
    };
    for (const tail of [false, true]) if (gamma(tail)) gamma(!tail);
    for (let v = 0; v < I.n; v++) {
      if (this.inp[v]) continue;
      const inh = H.lab[v] !== 0 && keepH[H.lab[v]], int_ = Tt.lab[v] !== 0 && keepT[Tt.lab[v]];
      if (!inh && !int_) return false;
    }
    return true;
  }
  pivotpos() { return this.path.indexOf(this.I.pivot) + 1; }     // 1-based from the tail, 0 if absent
  // canonicity (undirected): every path is listed once
  canonical() {
    const k = this.pivotpos(), L = this.L, n = this.I.n;
    if (k === 0 || k === L) return true;
    if (2 * k > n + 1) return true;
    if (2 * k === n + 1 && this.path[k - 2] < this.path[k]) return true;
    return false;
  }
  cycleOk() {
    const I = this.I;
    if (this.L === I.n) { const h = this.headv(), t = this.tailv(); return I.has[h][t] && this.usable(h, t); }
    return this.uniOk(true) && this.uniOk(false);
  }
}

// ---- the five trees ----
// kinds: uni_vis (Tree 1, Eppstein), bi_vis (Tree 2), uni_reach (Tree 3), bi_reach (Tree 4), cycle (Tree 5)
function buildTree(I, kind, cap) {
  cap = cap || 20000;
  const S = new St(I);
  let lastOk = true, count = 0, truncated = false;
  const initRoot = () => {
    if (kind === "uni_vis") return true;
    if (kind === "uni_reach") return S.uniOk(false);
    S.push(I.pivot, false);
    if (kind === "bi_reach") return S.simplify();
    if (kind === "cycle") return S.cycleOk();
    return true;
  };
  const apply = (mv) => {
    const tok = S.fstack.length;
    if (mv.side === 2) { S.push(mv.b, false); S.push(mv.a, true); }
    else { S.push(mv.a, mv.side === 0); if (kind === "bi_reach" && mv.side === 0) lastOk = S.simplify(); }
    return tok;
  };
  const undo = (mv, tok) => {
    S.unforbidTo(tok);
    if (mv.side === 2) { S.pop(true); S.pop(false); } else S.pop(mv.side === 0);
  };
  // the tree's own test, apart from canonicity
  const rest = (mv) => {
    if (kind === "uni_vis" || kind === "bi_vis") return true;
    if (kind === "uni_reach") return S.uniOk(false);
    if (kind === "bi_reach") return mv.side === 0 ? lastOk : S.uniOk(false);
    return S.cycleOk();
  };
  const canon = () => kind === "cycle" || S.canonical();
  const candidates = () => {
    const C = [];
    if (kind === "uni_vis" || kind === "uni_reach") { for (const u of S.generators(false)) C.push({ a: u, side: 1 }); }
    else if (kind === "cycle") {
      if (S.L === 1) { const p = I.pivot; for (const q of I.nb[p]) for (const r of I.nb[p]) if (q !== r && q < r) C.push({ a: q, b: r, side: 2 }); }
      else for (const u of S.generators(true)) C.push({ a: u, side: 0 });
    } else {
      if (S.headv() === I.pivot) for (const u of S.generators(true)) C.push({ a: u, side: 0 });
      for (const u of S.generators(false)) C.push({ a: u, side: 1 });
    }
    return C;
  };
  // children, and how many candidates were skipped only because they would
  // list a path a second time (in reverse): those are not dead ends
  const children = () => {
    const out = []; let skipped = 0;
    for (const mv of candidates()) {
      const tok = apply(mv); const r = rest(mv), c = canon(); undo(mv, tok);
      if (r && c) out.push(mv); else if (r && !c) skipped++;
    }
    out.skipped = skipped;
    return out;
  };
  if (!initRoot()) return { root: null, nodes: 0, solutions: 0, leaves: 0, deadEnds: 0, repeats: 0, truncated: false };
  let nodes = 0, solutions = 0, leaves = 0, deadEnds = 0, repeats = 0;
  const rec = () => {
    nodes++;
    const node = { path: S.path.slice(), kids: [], solution: false };
    if (nodes > cap) { truncated = true; return node; }
    const ch = children();
    if (!ch.length) {
      leaves++;
      if (S.L === I.n) { node.solution = true; solutions++; }
      else if (ch.skipped) { node.repeat = true; repeats++; }     // only reversed repeats below
      else { node.deadEnd = true; deadEnds++; }
      return node;
    }
    for (const mv of ch) { const tok = apply(mv); node.kids.push(rec()); undo(mv, tok); if (truncated) break; }
    return node;
  };
  const root = rec();
  return { root, nodes, solutions, leaves, deadEnds, repeats, truncated };
}

// ---- Yamanaka et al.'s family tree of surrounding polygons (complete graphs only) ----
function yamanakaTree(P, cap) {
  cap = cap || 20000;
  const n = P.length;
  const inTri = (a, b, c, x) => { const o1 = orient(P[a], P[b], P[x]), o2 = orient(P[b], P[c], P[x]), o3 = orient(P[c], P[a], P[x]); return (o1 > 0 && o2 > 0 && o3 > 0) || (o1 < 0 && o2 < 0 && o3 < 0); };
  const emptyTri = (a, b, c) => { for (let x = 0; x < n; x++) if (x !== a && x !== b && x !== c && inTri(a, b, c, x)) return false; return true; };
  let ul = 0; for (let i = 1; i < n; i++) if (P[i][0] < P[ul][0] || (P[i][0] === P[ul][0] && P[i][1] > P[ul][1])) ul = i;
  const hull = () => {
    const idx = [...Array(n).keys()].sort((i, j) => P[i][0] - P[j][0] || P[i][1] - P[j][1]);
    const half = (seq) => { const h = []; for (const i of seq) { while (h.length >= 2 && orient(P[h[h.length - 2]], P[h[h.length - 1]], P[i]) <= 0) h.pop(); h.push(i); } return h; };
    const lo = half(idx), up = half(idx.slice().reverse());
    const H = lo.slice(0, -1).concat(up.slice(0, -1)), s = H.indexOf(ul);
    return H.slice(s).concat(H.slice(0, s));
  };
  const crossesPoly = (poly, a, b) => {
    const k = poly.length;
    for (let i = 0; i < k; i++) { const c = poly[i], d = poly[(i + 1) % k]; if (c === a || c === b || d === a || d === b) continue; if (segIntersect(P[a], P[b], P[c], P[d])) return true; }
    return false;
  };
  const embeddable = (poly, i) => {   // i 0-based
    const k = poly.length; if (k <= 3) return false;
    const a = poly[(i - 1 + k) % k], p = poly[i], b = poly[(i + 1) % k];
    if (orient(P[a], P[p], P[b]) >= 0) return false;
    if (!emptyTri(a, p, b)) return false;
    return !crossesPoly(poly, a, b);
  };
  const larg = (poly) => { for (let i = poly.length - 1; i >= 1; i--) if (embeddable(poly, i)) return i; return -1; };
  const digOk = (poly, i, p) => { const k = poly.length, a = poly[i], b = poly[(i + 1) % k]; if (!emptyTri(a, p, b)) return false; return !crossesPoly(poly, a, p) && !crossesPoly(poly, p, b); };
  const childrenOf = (poly) => {
    const on = new Set(poly), inside = [...Array(n).keys()].filter(x => !on.has(x));
    const L = larg(poly), first = L < 0 ? 0 : L - 1, out = [];
    for (let i = first; i < poly.length; i++) for (const p of inside) {
      if (!digOk(poly, i, p)) continue;
      const child = poly.slice(0, i + 1).concat([p], poly.slice(i + 1));
      if (L >= 0 && i === L - 1 && embeddable(child, L + 1)) continue;                 // Case 2
      if (i + 2 <= child.length - 1 && embeddable(child, i + 2)) continue;          // the missing check (Case 3)
      out.push(child);
    }
    return out;
  };
  let nodes = 0, solutions = 0, leaves = 0, deadEnds = 0, truncated = false;
  const rec = (poly) => {
    nodes++;
    const node = { path: poly.concat([poly[0]]), kids: [], solution: poly.length === n };
    if (node.solution) solutions++;
    if (nodes > cap) { truncated = true; return node; }
    const ch = childrenOf(poly);
    if (!ch.length) { leaves++; if (!node.solution) { node.deadEnd = true; deadEnds++; } }
    for (const c of ch) { node.kids.push(rec(c)); if (truncated) break; }
    return node;
  };
  const root = rec(hull());
  return { root, nodes, solutions, leaves, deadEnds, repeats: 0, truncated };
}

// ---- brute force, for the tests ----
function brutePaths(I) {
  const n = I.n, used = new Array(n).fill(false), p = []; let cnt = 0;
  const crossesPath = (a, b) => { for (let i = 0; i + 1 < p.length; i++) { const c = p[i], d = p[i + 1]; if (c === a || c === b || d === a || d === b) continue; if (segIntersect(I.P[a], I.P[b], I.P[c], I.P[d])) return true; } return false; };
  const rec = () => { if (p.length === n) { cnt++; return; } const v = p[p.length - 1]; for (const w of I.nb[v]) { if (used[w] || crossesPath(v, w)) continue; p.push(w); used[w] = true; rec(); p.pop(); used[w] = false; } };
  for (let s = 0; s < n; s++) { p.push(s); used[s] = true; rec(); p.pop(); used[s] = false; }
  return cnt / 2;
}
function bruteCycles(I) {
  const n = I.n, used = new Array(n).fill(false), p = [0]; used[0] = true; let cnt = 0;
  const crosses = (q, a, b) => { for (let i = 0; i + 1 < q.length; i++) { const c = q[i], d = q[i + 1]; if (c === a || c === b || d === a || d === b) continue; if (segIntersect(I.P[a], I.P[b], I.P[c], I.P[d])) return true; } return false; };
  const rec = () => { const v = p[p.length - 1]; if (p.length === n) { if (I.has[v][0] && !crosses(p.slice(1), v, 0)) cnt++; return; } for (const w of I.nb[v]) { if (used[w] || crosses(p, v, w)) continue; p.push(w); used[w] = true; rec(); p.pop(); used[w] = false; } };
  if (n >= 3) rec();
  return cnt / 2;
}
if (typeof module !== "undefined") module.exports = { makeInstance, buildTree, yamanakaTree, brutePaths, bruteCycles, segIntersect, orient };

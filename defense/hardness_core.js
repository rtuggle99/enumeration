// ============================================================
// core: the 3-SAT -> NCHP / NCHC construction (thesis Ch. 3), ported from
// np_hardness.jl (graph_positions, build_edges, build_ham_path,
// cycle_graph_positions, build_cycle_edges, build_ham_cycle), plus the
// vertex-splitting gadget of Section "Extension to Undirected Embeddings".
// Pure functions; also loaded by the tests.
// A formula is an array of clauses; a clause is 3 literals [variable (1..n), positive?]
// with distinct variables. m must be even for the layout (the page duplicates the
// last clause when m is odd, as the notebook does).
// ============================================================
const K = (...a) => a.join(",");                 // vertex key: "s", "t", "v,i,k", "c,l,j", ...

// --- the path graph G_phi ---------------------------------------------------
function pathPositions(n, m) {
  const vs = 0.35, vr = 1.25, hd = 2.5, hs = 1.0, hr = 0.5;
  const T = 3 * m + 2, bh = (3 * m) / 2, hm = (3 * m + 2) / 2, ah = (3 * m + 4) / 2, half = m / 2;
  const pos = {};
  pos.s = [0, 0.25 * vs];
  pos.t = [0, -n * vs - 1.25 * vs];
  for (let i = 1; i <= n; i++) {
    pos[K("v", i, 0)] = [hs, -i * vs];
    pos[K("v", i, T)] = [-hs, -i * vs];
    { const x0 = hs, y0 = -i * vs, x2 = hs + hd + (n - i) * hr, y2 = -n * vs - vr;
      pos[K("v", i, 1)] = [(x0 + x2) / 2, (y0 + y2) / 2]; }
    for (let k = 2; k <= bh; k++) pos[K("v", i, k)] = [hs + hd + (n - i) * hr, -n * vs - vr * (k - 1)];
    pos[K("v", i, hm)] = [0, -n * vs - vr * (bh - 1 + 0.75) + vs * (-n + i)];
    for (let k = ah; k <= T - 2; k++) pos[K("v", i, k)] = [-(hs + hd) + (-n + i) * hr, -n * vs - vr * (T - k - 1)];
    { const xl = -(hs + hd) + (-n + i) * hr, yl = -n * vs - vr, xr = -hs, yr = -i * vs;
      pos[K("v", i, T - 1)] = [(xl + xr) / 2, (yl + yr) / 2]; }
  }
  for (let j = 1; j <= half; j++)
    for (let l = 0; l <= n; l++)
      pos[K("c", l, j)] = [(1 - (l + 1) / (n + 1)) * hd + hs, -n * vs + (-1 - 3 * (j - 1) - 0.5) * vr];
  for (let j = half + 1; j <= m; j++) {
    const ji = j - half - 1;
    for (let l = 0; l <= n; l++)
      pos[K("c", l, j)] = [(-1 + (l + 1) / (n + 1)) * hd - hs, -n * vs + (-(3 * m - 2) / 2 + 3 * ji + 0.5) * vr];
  }
  return pos;
}

function pathEdges(n, m, formula) {
  const T = 3 * m + 2, bidi = [], dirs = [];
  for (let i = 1; i <= n; i++) for (let k = 0; k < T; k++) bidi.push([K("v", i, k), K("v", i, k + 1)]);
  dirs.push(["s", K("v", 1, 0)], ["s", K("v", 1, T)]);
  for (let i = 1; i < n; i++) {
    dirs.push([K("v", i, 0), K("v", i + 1, 0)], [K("v", i, 0), K("v", i + 1, T)],
              [K("v", i, T), K("v", i + 1, 0)], [K("v", i, T), K("v", i + 1, T)]);
  }
  dirs.push([K("v", n, 0), "t"], [K("v", n, T), "t"]);
  for (let j = 1; j <= m; j++) for (let l = 0; l < n; l++) dirs.push([K("c", l, j), K("c", l + 1, j)]);
  for (let j = 1; j <= m; j++) {
    for (let i = 1; i <= n; i++) { bidi.push([K("v", i, 3 * j - 1), K("c", i, j)]); bidi.push([K("v", i, 3 * j), K("c", i, j)]); }
    for (const [v, pol] of formula[j - 1]) dirs.push([pol ? K("v", v, 3 * j - 1) : K("v", v, 3 * j), K("c", 0, j)]);
  }
  return { bidi, dirs, dummyBidi: [], dummyDirs: [] };
}

// the path an assignment produces (Theorem: forward direction). For an
// assignment that does not satisfy every clause, the walk simply never enters
// the unsatisfied clauses, so it misses their points.
function hamPath(n, m, formula, asg) {      // asg[1..n] booleans
  const T = 3 * m + 2, path = ["s"], c0 = new Array(m + 1).fill(false);
  path.push(asg[1] ? K("v", 1, 0) : K("v", 1, T));
  const has = (j, lit) => formula[j - 1].some(([v, p]) => v === lit[0] && p === lit[1]);
  for (let i = 1; i <= n; i++) {
    if (asg[i]) {
      path.push(K("v", i, 1));
      for (let j = 1; j <= m; j++) {
        path.push(K("v", i, 3 * j - 1));
        if (!c0[j] && has(j, [i, true])) { for (let l = 0; l <= i; l++) path.push(K("c", l, j)); c0[j] = true; }
        else if (c0[j]) path.push(K("c", i, j));
        path.push(K("v", i, 3 * j), K("v", i, 3 * j + 1));
      }
      path.push(K("v", i, T));
    } else {
      path.push(K("v", i, T - 1));
      for (let j = m; j >= 1; j--) {
        path.push(K("v", i, 3 * j));
        if (!c0[j] && has(j, [i, false])) { for (let l = 0; l <= i; l++) path.push(K("c", l, j)); c0[j] = true; }
        else if (c0[j]) path.push(K("c", i, j));
        path.push(K("v", i, 3 * j - 1), K("v", i, 3 * (j - 1) + 1));
      }
      path.push(K("v", i, 0));
    }
    path.push(i < n ? (asg[i + 1] ? K("v", i + 1, 0) : K("v", i + 1, T)) : "t");
  }
  return path;
}

// --- the cycle graph G_phi^cycle ---------------------------------------------
function cyclePositions(n, m) {
  const vs = 0.35, vr = 1.25, hd = 2.5, hs = 1.0, hr = 0.5;
  const T = 3 * m + 2, bh = (3 * m) / 2, hm = (3 * m + 2) / 2, ah = (3 * m + 4) / 2, half = m / 2, ne = 3 * n - 2;
  const rpos = (r, k) => {
    if (k === 0) return [hs, -r * vs];
    if (k === T) return [-hs, -r * vs];
    if (k === 1) { const x0 = hs, y0 = -r * vs, x2 = hs + hd + (ne - r) * hr, y2 = -ne * vs - vr; return [(x0 + x2) / 2, (y0 + y2) / 2]; }
    if (k === T - 1) { const xl = -(hs + hd) + (-ne + r) * hr, yl = -ne * vs - vr, xr = -hs, yr = -r * vs; return [(xl + xr) / 2, (yl + yr) / 2]; }
    if (k >= 2 && k <= bh) return [hs + hd + (ne - r) * hr, -ne * vs - vr * (k - 1)];
    if (k === hm) return [0, -ne * vs + vr * (-bh + 1 - 0.75) + vs * (-ne + r)];
    if (k >= ah && k <= 3 * m) return [-(hs + hd) + (-ne + r) * hr, -ne * vs + vr * (-3 * m + k - 1)];
    throw new Error("rpos " + k);
  };
  const cpos = (p, j) => j <= half
    ? [(1 - (p + 1) / (ne + 1)) * hd + hs, -ne * vs + (-1 - 3 * (j - 1) - 0.5) * vr]
    : [(-1 + (p + 1) / (ne + 1)) * hd - hs, -ne * vs + (-(3 * m - 2) / 2 + 3 * (j - half - 1) + 0.5) * vr];
  const realRow = (i) => 3 * i - 2;
  const pos = {};
  pos.s = [0, -(realRow(1) - 1) * vs + 0.25 * vs];
  pos.t = [0, -realRow(n) * vs - 1.25 * vs];
  for (let i = 1; i <= n; i++) for (let k = 0; k <= T; k++) pos[K("v", i, k)] = rpos(3 * i - 2, k);
  for (let i = 1; i < n; i++) for (let k = 0; k <= T; k++) { pos[K("d", i, k)] = rpos(3 * i - 1, k); pos[K("dp", i, k)] = rpos(3 * i, k); }
  for (let j = 1; j <= m; j++) for (let l = 0; l <= n; l++) pos[K("c", l, j)] = cpos(l === 0 ? 0 : 3 * l - 2, j);
  for (let i = 1; i < n; i++) for (let j = 1; j <= m; j++) { pos[K("e", i, j)] = cpos(3 * i - 1, j); pos[K("ep", i, j)] = cpos(3 * i, j); }
  return pos;
}

function cycleEdges(n, m, formula) {
  const T = 3 * m + 2, bidi = [], dirs = [], dummyBidi = [], dummyDirs = [];
  for (let i = 1; i <= n; i++) for (let k = 0; k < T; k++) bidi.push([K("v", i, k), K("v", i, k + 1)]);
  for (let i = 1; i < n; i++) for (let k = 0; k < T; k++) {
    dummyBidi.push([K("d", i, k), K("d", i, k + 1)], [K("dp", i, k), K("dp", i, k + 1)],
                   [K("d", i, k), K("dp", i, k)], [K("d", i, k), K("dp", i, k + 1)], [K("dp", i, k), K("d", i, k + 1)]);
  }
  for (let i = 1; i < n; i++) dummyBidi.push([K("d", i, T), K("dp", i, T)]);
  for (let i = 1; i < n; i++) for (let j = 1; j <= m; j++) {
    dummyBidi.push([K("d", i, 3 * j - 1), K("e", i, j)], [K("d", i, 3 * j), K("e", i, j)],
                   [K("dp", i, 3 * j - 1), K("ep", i, j)], [K("dp", i, 3 * j), K("ep", i, j)]);
    dummyDirs.push([K("e", i, j), K("ep", i, j)]);
  }
  for (let j = 1; j <= m; j++) for (let i = 1; i <= n; i++) { bidi.push([K("v", i, 3 * j - 1), K("c", i, j)]); bidi.push([K("v", i, 3 * j), K("c", i, j)]); }
  for (let j = 1; j <= m; j++) for (const [v, pol] of formula[j - 1]) dirs.push([pol ? K("v", v, 3 * j - 1) : K("v", v, 3 * j), K("c", 0, j)]);
  dirs.push(["s", K("v", 1, 0)], ["s", K("v", 1, T)]);
  for (let i = 1; i < n; i++) dirs.push([K("v", i, 0), K("v", i + 1, 0)], [K("v", i, 0), K("v", i + 1, T)], [K("v", i, T), K("v", i + 1, 0)], [K("v", i, T), K("v", i + 1, T)]);
  dirs.push([K("v", n, 0), "t"], [K("v", n, T), "t"]);
  for (let j = 1; j <= m; j++) {
    dirs.push([K("c", 0, j), K("c", 1, j)]);
    for (let i = 1; i < n; i++) dirs.push([K("c", i, j), K("e", i, j)], [K("ep", i, j), K("c", i + 1, j)]);
  }
  dummyDirs.push([K("d", 1, 0), "s"], [K("d", 1, T), "s"]);
  if (n > 1) dummyDirs.push(["t", K("dp", n - 1, 0)], ["t", K("dp", n - 1, T)]);
  for (let i = 2; i < n; i++) dummyDirs.push([K("d", i, 0), K("dp", i - 1, T)], [K("d", i, T), K("dp", i - 1, 0)]);
  return { bidi, dirs, dummyBidi, dummyDirs };
}

// the cycle an assignment produces. fs[j] = first variable (in ring order)
// whose literal satisfies clause j; Infinity when nothing does (that clause's
// points are then never visited).
function hamCycle(n, m, formula, asg) {
  const T = 3 * m + 2, fs = new Array(m + 1).fill(Infinity);
  for (let j = 1; j <= m; j++)
    for (let i = 1; i <= n && fs[j] === Infinity; i++)
      if (formula[j - 1].some(([v, p]) => v === i && (p ? asg[i] : !asg[i]))) fs[j] = i;
  const path = ["s"];
  path.push(asg[1] ? K("v", 1, 0) : K("v", 1, T));
  const chain = (i, j) => {
    path.push(K("c", 0, j), K("c", 1, j));
    for (let k = 1; k < i; k++) path.push(K("e", k, j), K("ep", k, j), K("c", k + 1, j));
  };
  for (let i = 1; i <= n; i++) {
    if (asg[i]) {
      path.push(K("v", i, 1));
      for (let j = 1; j <= m; j++) {
        path.push(K("v", i, 3 * j - 1));
        if (i === fs[j]) chain(i, j); else if (i > fs[j]) path.push(K("c", i, j));
        path.push(K("v", i, 3 * j), K("v", i, 3 * j + 1));
      }
      path.push(K("v", i, T));
    } else {
      path.push(K("v", i, T - 1));
      for (let j = m; j >= 1; j--) {
        path.push(K("v", i, 3 * j));
        if (i === fs[j]) chain(i, j); else if (i > fs[j]) path.push(K("c", i, j));
        path.push(K("v", i, 3 * j - 1));
        if (j > 1) path.push(K("v", i, 3 * j - 2));
      }
      path.push(K("v", i, 1), K("v", i, 0));
    }
    if (i < n) path.push(asg[i + 1] ? K("v", i + 1, 0) : K("v", i + 1, T));
  }
  path.push("t");
  if (n > 1) {
    for (let i = n - 1; i >= 1; i--) {
      const entry = asg[i + 1] ? T : 0, exit = asg[i] ? 0 : T;
      if (i === n - 1) path.push(K("dp", i, entry));
      if (entry === 0 && exit === 0) {
        for (let k = 0; k < T; k++) {
          let fired = false;
          for (let j = 1; j <= m; j++) if (k === 3 * j - 1 && fs[j] <= i) { path.push(K("ep", i, j), K("dp", i, 3 * j)); fired = true; break; }
          if (!fired) path.push(K("dp", i, k + 1));
        }
        path.push(K("d", i, T));
        for (let k = T; k >= 1; k--) {
          let fired = false;
          for (let j = m; j >= 1; j--) if (k === 3 * j && fs[j] <= i) { path.push(K("e", i, j), K("d", i, 3 * j - 1)); fired = true; break; }
          if (!fired) path.push(K("d", i, k - 1));
        }
      } else if (entry === T && exit === T) {
        for (let k = T; k >= 1; k--) {
          let fired = false;
          for (let j = m; j >= 1; j--) if (k === 3 * j && fs[j] <= i) { path.push(K("ep", i, j), K("dp", i, 3 * j - 1)); fired = true; break; }
          if (!fired) path.push(K("dp", i, k - 1));
        }
        path.push(K("d", i, 0));
        for (let k = 0; k < T; k++) {
          let fired = false;
          for (let j = 1; j <= m; j++) if (k === 3 * j - 1 && fs[j] <= i) { path.push(K("e", i, j), K("d", i, 3 * j)); fired = true; break; }
          if (!fired) path.push(K("d", i, k + 1));
        }
      } else if (entry === 0 && exit === T) {
        path.push(K("d", i, 0));
        for (let j = 1; j <= m; j++) {
          const k = 3 * (j - 1);
          path.push(K("d", i, k + 1), K("dp", i, k + 1), K("dp", i, k + 2), K("d", i, k + 2));
          if (fs[j] <= i) path.push(K("e", i, j), K("ep", i, j), K("dp", i, k + 3)); else path.push(K("dp", i, k + 3));
          if (j < m) path.push(K("d", i, k + 3));
        }
        path.push(K("d", i, 3 * m), K("d", i, 3 * m + 1), K("dp", i, 3 * m + 1), K("dp", i, 3 * m + 2), K("d", i, 3 * m + 2));
      } else {
        path.push(K("d", i, T), K("d", i, 3 * m + 1), K("dp", i, 3 * m + 1), K("dp", i, 3 * m), K("d", i, 3 * m));
        for (let j = m; j >= 1; j--) {
          if (fs[j] <= i) path.push(K("e", i, j), K("ep", i, j), K("dp", i, 3 * j - 1)); else path.push(K("dp", i, 3 * j - 1));
          path.push(K("d", i, 3 * j - 1), K("d", i, 3 * j - 2), K("dp", i, 3 * j - 2), K("dp", i, 3 * j - 3), K("d", i, 3 * j - 3));
        }
      }
      path.push(i > 1 ? K("dp", i - 1, asg[i] ? T : 0) : "s");
    }
  }
  return path;
}

// --- the undirected version (vertex splitting) --------------------------------
// Every vertex with a directed edge becomes v.in, v.mid, v.out (edges in-mid,
// mid-out); a directed edge u->v becomes u.out - v.in, and an undirected edge
// u - v becomes u.out - v.in and v.out - u.in (an unsplit vertex is its own in
// and out). Placement (thesis, "The Vertex-Splitting Gadget"): real ring ends
// vertical with in on top; dummy ring ends, s and t vertical with out on top;
// clause-connection points horizontal; clause-chain points horizontal with in
// facing back along the chain (toward c_0) and out facing forward.
const R_SPLIT = 0.075;
function splitGraph(pos, E, n, m) {
  const T = 3 * m + 2;
  const allDirs = E.dirs.concat(E.dummyDirs), allBidi = E.bidi.concat(E.dummyBidi);
  const split = new Set();
  for (const [u, v] of allDirs) { split.add(u); split.add(v); }
  const P = {}, part = (v, w) => (split.has(v) ? `${v}|${w}` : v);
  const chainNext = (v) => {   // the next point along v's clause chain, for its direction
    const [t, a, j] = v.split(","), i = +a;
    const cands = t === "c" ? [K("c", i + 1, j), K("e", i, j)] : t === "e" ? [K("ep", i, j)] : [K("c", i + 1, j)];
    for (const c of cands) if (pos[c]) return c;
    const back = t === "c" ? [K("ep", i - 1, j), K("c", i - 1, j)] : t === "e" ? [K("c", i, j)] : [K("e", i, j)];
    for (const c of back) if (pos[c]) return "-" + c;
    return null;
  };
  for (const v in pos) {
    const [x, y] = pos[v];
    if (!split.has(v)) { P[v] = [x, y]; continue; }
    const [t, a, b] = v.split(",");
    let dx = 0, dy = 0;
    if (v === "s" || v === "t") { dx = 0; dy = 1; }                              // out on top
    else if ((t === "v") && (+b === 0 || +b === T)) { dx = 0; dy = -1; }        // in on top
    else if ((t === "d" || t === "dp") && (+b === 0 || +b === T)) { dx = 0; dy = 1; }
    else if (t === "c" || t === "e" || t === "ep") {
      let nx = chainNext(v), sgn = 1;
      if (nx && nx[0] === "-") { nx = nx.slice(1); sgn = -1; }
      const [px, py] = pos[nx];
      const L = Math.hypot(px - x, py - y) || 1;
      dx = sgn * (px - x) / L; dy = sgn * (py - y) / L;
    } else { dx = 1; dy = 0; }                                                  // clause-connection points
    // (dx, dy) points from in to out
    P[v + "|in"] = [x - dx * R_SPLIT, y - dy * R_SPLIT];
    P[v + "|mid"] = [x, y];
    P[v + "|out"] = [x + dx * R_SPLIT, y + dy * R_SPLIT];
  }
  const edges = [];
  for (const v of split) edges.push([v + "|in", v + "|mid"], [v + "|mid", v + "|out"]);
  for (const [u, v] of allDirs) edges.push([part(u, "out"), part(v, "in")]);
  for (const [u, v] of allBidi) {
    if (!split.has(u) && !split.has(v)) edges.push([u, v]);
    else { edges.push([part(u, "out"), part(v, "in")]); edges.push([part(v, "out"), part(u, "in")]); }
  }
  // drop exact duplicates
  const seen = new Set(), uniq = [];
  for (const [a, b] of edges) { const k = a < b ? a + "#" + b : b + "#" + a; if (!seen.has(k)) { seen.add(k); uniq.push([a, b]); } }
  const isDummy = (v) => /^(d|dp|e|ep),/.test(v);
  return { pos: P, edges: uniq, split, expand: (walk, cycle) => {
    const w = cycle ? walk.slice(0, -1) : walk;
    const e = w.flatMap(v => split.has(v) ? [v + "|in", v + "|mid", v + "|out"] : [v]);
    if (cycle) e.push(e[0]);                    // back to where the cycle started
    return e;
  }, isDummy };
}

// --- checks: is a walk a Hamiltonian path/cycle of the graph, and non-crossing? ---
function segCross(a, b, c, d) {
  const o = (p, q, r) => (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0]);
  const eps = 1e-12;
  const d1 = o(c, d, a), d2 = o(c, d, b), d3 = o(a, b, c), d4 = o(a, b, d);
  if (((d1 > eps && d2 < -eps) || (d1 < -eps && d2 > eps)) && ((d3 > eps && d4 < -eps) || (d3 < -eps && d4 > eps))) return true;
  return false;
}
function checkWalk(walk, pos, edgeOk, cycle) {
  const verts = Object.keys(pos);
  const inner = cycle ? walk.slice(0, -1) : walk;
  const seen = new Set(inner);
  const missing = verts.filter(v => !seen.has(v));
  const repeats = inner.length - seen.size;
  const badEdges = [];
  for (let i = 0; i + 1 < walk.length; i++) if (!edgeOk(walk[i], walk[i + 1])) badEdges.push([walk[i], walk[i + 1]]);
  const crossings = [];
  for (let i = 0; i + 1 < walk.length; i++)
    for (let j = i + 2; j + 1 < walk.length; j++) {
      if (cycle && i === 0 && j === walk.length - 2) continue;
      if (segCross(pos[walk[i]], pos[walk[i + 1]], pos[walk[j]], pos[walk[j + 1]])) crossings.push([i, j]);
    }
  return { missing, repeats, badEdges, crossings, ok: !missing.length && !repeats && !badEdges.length && !crossings.length && (!cycle || walk[0] === walk[walk.length - 1]) };
}
function edgeChecker(E) {
  const s = new Set();
  for (const [u, v] of E.bidi.concat(E.dummyBidi)) { s.add(u + ">" + v); s.add(v + ">" + u); }
  for (const [u, v] of E.dirs.concat(E.dummyDirs)) s.add(u + ">" + v);
  return (u, v) => s.has(u + ">" + v);
}
function undirectedChecker(edges) {
  const s = new Set();
  for (const [u, v] of edges) { s.add(u + ">" + v); s.add(v + ">" + u); }
  return (u, v) => s.has(u + ">" + v);
}

// --- 3-SAT ----------------------------------------------------------------------
function satisfies(formula, asg) { return formula.every(c => c.some(([v, p]) => (p ? asg[v] : !asg[v]))); }
function solveSAT(formula, n) {           // all variables are few: try every assignment
  for (let mask = (1 << n) - 1; mask >= 0; mask--) {
    const asg = [null]; for (let i = 1; i <= n; i++) asg.push(!!(mask & (1 << (n - i))));
    if (satisfies(formula, asg)) return asg;
  }
  return null;
}
if (typeof module !== "undefined") module.exports = { K, pathPositions, pathEdges, hamPath, cyclePositions, cycleEdges, hamCycle, splitGraph, checkWalk, edgeChecker, undirectedChecker, satisfies, solveSAT, segCross };

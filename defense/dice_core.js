// ============================================================
// core: Zach's constant-time rolling-cube algorithm (thesis Ch. 7, appendix
// "Rolling Cube Algorithm Details"), with these corrections, each checked
// against breadth-first search on every instance of every board up to 10x10:
//  1. repeat counts are taken from the reduced start (Δ' - D), so the δ
//     correction is not subtracted twice;
//  2. handle3/handle4 drop candidates that leave the board, enter the goal
//     before the last roll, or come back False, before taking the shortest;
//  3. small6 sends (Δx',Δy') = (0,0) to small6case1 (False), not small1case1;
//  4. small6case3, Δx' = 1: NWSEE only with a row above; else SWNEE with a row below;
//  5. small6case3: the NEEESWW branch needs x_r < n - 2 (three E rolls fit);
//  6. small6case4, Δx' = 1: y_f < m - 1 and x_f < n - 1 (were m - 2, n - 2).
// Coordinates as in the thesis: x = column 1..n (east), y = row 1..m (north).
// The die: [top, bottom, north, south, east, west]; standard orientation
// top 1, bottom 6, north 4, south 3, east 5, west 2.
// ============================================================
const STD = [1, 6, 4, 3, 5, 2];
const T_ = 0, B_ = 1, N_ = 2, S_ = 3, E_ = 4, W_ = 5;
const STEP = { N: [0, 1], S: [0, -1], E: [1, 0], W: [-1, 0] };
function roll(d, m) {
  if (m === "N") return [d[S_], d[N_], d[T_], d[B_], d[E_], d[W_]];
  if (m === "S") return [d[N_], d[S_], d[B_], d[T_], d[E_], d[W_]];
  if (m === "E") return [d[W_], d[E_], d[N_], d[S_], d[T_], d[B_]];
  if (m === "W") return [d[E_], d[W_], d[N_], d[S_], d[B_], d[T_]];
  throw new Error(m);
}
class Fail extends Error {}
const rep = (m, k) => { if (k < 0) throw new Fail("negative repeat"); return m.repeat(k); };
const swapNE = (g) => g.replace(/[NESW]/g, c => ({ N: "E", E: "N", S: "W", W: "S" })[c]);
const convGPS = (q, g) => { if (q[0]) g = g.replace(/[EW]/g, c => (c === "E" ? "W" : "E")); if (q[1]) g = g.replace(/[NS]/g, c => (c === "N" ? "S" : "N")); return g; };
function mapToQuad1(m, n, xi, yi, xf, yf, l) {
  let newL = l; const q = [0, 0];
  if (xf < xi) { q[0] = 1; if (l === 2) newL = 5; else if (l === 5) newL = 2; }
  if (yf < yi) { q[1] = 1; if (l === 3) newL = 4; else if (l === 4) newL = 3; }
  return [q[0] ? n - xi + 1 : xi, q[1] ? m - yi + 1 : yi, q[0] ? n - xf + 1 : xf, q[1] ? m - yf + 1 : yf, newL, q];
}
const large1 = (dx, dy) => "N" + rep("E", dx - 2) + "NE" + rep("N", dy - 2) + "E";
function large6(dx, dy) {
  if (dx > 1 && dy > 3) return "NNE" + rep("N", dy - 4) + "EN" + rep("E", dx - 2) + "N";
  if (dx > 3 && dy > 1) return "EEN" + rep("E", dx - 4) + "NE" + rep("N", dy - 2) + "E";
  throw new Fail("large6");
}
function small1(m, n, xr, yr, xf, yf, dx, dy) {
  if (dy > dx) return swapNE(small1(n, m, yr, xr, yf, xf, dy, dx));
  if (dx === 0 && dy === 0) return "";
  if (dx % 4 === 0) return rep("E", dx - 1) + rep("N", dy) + "E";
  if (dy === 0) {
    if (yf < m) return "N" + rep("E", dx) + "S";
    if (yr > 1) return "S" + rep("E", dx) + "N";
    throw new Fail("small1case3");
  }
  if (dy === 1) {
    if (dx > 3) return "N" + rep("E", dx - 4) + "SENEEE";
    if (dx === 2 || dx === 3) {
      if (yf < m) return "N" + rep("E", dx - 2) + "NESE";
      if (yr > 1) return "ESEN" + rep("E", dx - 2) + "N";
      return "ENWS" + rep("E", dx) + "N";
    }
    if (dx === 1) {
      if (yr > 1) return "SENWNE";
      if (xr > 1) return "WNESEN";
      if (yf < m - 1) return "NNENWSES";
      if (xf < n - 1) return "EENESWNW";
      throw new Fail("small1case4");
    }
  }
  throw new Fail("small1");
}
function small6(m, n, xr, yr, xf, yf, dx, dy) {
  if (dy > dx) return swapNE(small6(n, m, yr, xr, yf, xf, dy, dx));
  if (dx === 0 && dy === 0) throw new Fail("small6case1");                              // fix 3
  if (dx % 4 === 2) return rep("E", dx - 1) + rep("N", dy) + "E";
  if (dy === 0) {
    if (m === 1) throw new Fail("small6case3");
    if (dx > 1 && yf < m) return "N" + rep("E", dx - 2) + "SEE";
    if (dx > 1 && yr > 1) return "S" + rep("E", dx - 2) + "NEE";
    if (dx === 1) {
      if (xr > 1 && yf < m) return "NWSEE";                                               // fix 4
      if (xr > 1 && yr > 1) return "SWNEE";                                               // fix 4
      if (yf < m - 1) return "NENWSSE";
      if (yr > 2) return "SESWNNE";
      if (xr < n - 2) {                                                                   // fix 5
        if (yf < m) return "NEEESWW";
        if (yr > 1) return "SEEENWW";
        if (xr > 1 && yr > 1) return "SWNESEENW";
      }
    }
    throw new Fail("small6case3");
  }
  if (dy === 1) {
    if (dx > 1) return "ENES" + rep("E", dx - 2) + "N";
    if (dx === 1) {
      if (yr > 1) return "ESWNEN";
      if (xr > 1) return "NWSENE";
      if (yf < m - 1) return "NNNESWSE";                                                  // fix 6
      if (xf < n - 1) return "EEENWSWN";                                                  // fix 6
    }
    throw new Fail("small6case4");
  }
  if (dy === 2) return "N" + rep("E", dx) + "N";
  if (dy === 3) return "NENESENN";
  throw new Fail("small6");
}
function handle1(m, n, xr, yr, xf, yf) { const dx = xf - xr, dy = yf - yr; return dx > 1 && dy > 1 ? large1(dx, dy) : small1(m, n, xr, yr, xf, yf, dx, dy); }
function handle6(m, n, xr, yr, xf, yf) { const dx = xf - xr, dy = yf - yr; return (dx > 3 && dy > 1) || (dx > 1 && dy > 3) ? large6(dx, dy) : small6(m, n, xr, yr, xf, yf, dx, dy); }
function SRCReduction(m, n, xr, yr, xf, yf, l) {
  const [a, b, c, d, L, q] = mapToQuad1(m, n, xr, yr, xf, yf, l);
  return convGPS(q, L === 1 ? handle1(m, n, a, b, c, d) : handle6(m, n, a, b, c, d));
}
// a GPS is legal here if it stays on the board, enters the goal only at the end
// and ends on it with label l on top (from the standard orientation)
function legal(g, m, n, xi, yi, xf, yf, l) {
  let x = xi, y = yi, d = STD;
  for (let i = 0; i < g.length; i++) {
    x += STEP[g[i]][0]; y += STEP[g[i]][1]; d = roll(d, g[i]);
    if (x < 1 || y < 1 || x > n || y > m) return false;
    if (x === xf && y === yf && i < g.length - 1) return false;
  }
  return x === xf && y === yf && d[T_] === l;
}
function handle34(m, n, xi, yi, xf, yf, which) {     // fix 2: candidates are checked
  const lN = which === 3 ? 1 : 6, lS = which === 3 ? 6 : 1, out = [];
  for (let i = 0; i < 4; i++) {
    for (const [pre, xr, yr, l] of [["E".repeat(i) + "N", xi + i, yi + 1, lN], ["E".repeat(i) + "S", xi + i, yi - 1, lS],
                                    ["W".repeat(i) + "N", xi - i, yi + 1, lN], ["W".repeat(i) + "S", xi - i, yi - 1, lS]]) {
      let g; try { g = pre + SRCReduction(m, n, xr, yr, xf, yf, l); } catch (e) { if (e instanceof Fail) continue; throw e; }
      if (legal(g, m, n, xi, yi, xf, yf, which)) out.push(g);
    }
  }
  if (!out.length) throw new Fail("handle" + which);
  return out.reduce((a, b) => (b.length < a.length ? b : a));
}
// SRC: fewest rolls from (xi, yi) in the standard orientation to (xf, yf) with l on top; null if none
function SRC(m, n, xi, yi, xf, yf, l) {
  try {
    const [a, b, c, d, L, q] = mapToQuad1(m, n, xi, yi, xf, yf, l);
    let g;
    if (L === 1) g = handle1(m, n, a, b, c, d);
    else if (L === 6) g = handle6(m, n, a, b, c, d);
    else if (L === 3 || L === 4) g = handle34(m, n, a, b, c, d, L);
    else g = swapNE(handle34(n, m, b, a, d, c, L === 2 ? 3 : 4));       // handle2 / handle5: transpose
    return convGPS(q, g);
  } catch (e) { if (e instanceof Fail) return null; throw e; }
}
// From any orientation d: the algorithm assumes the standard orientation, so
// relabel. Only which face must end on top matters, and the face now in
// position P has the standard label of P.
function fewestRoute(m, n, x, y, d, xf, yf, label) {
  const at = d.indexOf(label);                    // where the goal's number is now
  return SRC(m, n, x, y, xf, yf, STD[at]);
}
if (typeof module !== "undefined") module.exports = { SRC, fewestRoute, roll, STD, STEP };

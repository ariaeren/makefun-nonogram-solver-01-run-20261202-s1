// nonogram-solver-01: general nonogram solver. Line propagation + probing + most-constrained-cell search.
// Deterministic: every limit is a counted amount of line work, never the clock.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const U = 0, F = 1, E = 2, C = 128;
const fwd = new Uint8Array(C * C), bwd = new Uint8Array(C * C);
const em = new Int32Array(C + 1), fmk = new Int32Array(C + 1);
const ce = new Uint8Array(C), lc = new Int8Array(C), oc = new Int8Array(C);
let work = 0, workMax = 0, aborted = false, budget = 650000;

// Solve one line exactly; oc gets every cell that all arrangements agree on. -1 on contradiction.
function sl(grid, off, str, len, clue) {
  for (let i = 0; i < len; i++) lc[i] = grid[off + i * str];
  let unk = 0, ff = len, lf = -1;
  for (let i = 0; i < len; i++) {
    const v = lc[i];
    if (v === U) unk++;
    else if (v === F) { if (ff === len) ff = i; lf = i; }
  }
  if (unk === 0) {
    let b = 0, r = 0;
    for (let i = 0; i < len; i++) {
      if (lc[i] === F) r++;
      else if (r > 0) {
        if (b >= clue.length || clue[b] !== r) return -1;
        b++; r = 0;
      }
    }
    if (r > 0) { if (b >= clue.length || clue[b] !== r) return -1; b++; }
    if (b !== clue.length) return -1;
    for (let i = 0; i < len; i++) oc[i] = lc[i];
    return 0;
  }
  const k = clue.length;
  // em[i] = earliest empty at or after i
  let ne = len;
  for (let i = len; i >= 0; i--) { em[i] = ne; if (i > 0 && lc[i - 1] === E) ne = i - 1; }
  const S = len + 1;
  for (let i = 0; i <= len; i++) fwd[i] = i <= ff ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const base = j * S, prev = base - S, bl = clue[j - 1];
    fwd[base] = 0;
    for (let i = 1; i <= len; i++) {
      let ok = lc[i - 1] !== F && fwd[base + i - 1] === 1;
      if (!ok) {
        const s = i - bl;
        if (s >= 0 && i <= em[s]) {
          if (j === 1) ok = fwd[s] === 1;
          else ok = s >= 1 && lc[s - 1] !== F && fwd[prev + s - 1] === 1;
        }
      }
      fwd[base + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * S + len] !== 1) return -1;
  const last = k * S;
  for (let i = 0; i <= len; i++) bwd[last + i] = i > lf ? 1 : 0;
  for (let i = 0; i < len; i++) {
    ce[i] = lc[i] !== F && fwd[last + i] === 1 && bwd[last + i + 1] === 1 ? 1 : 0;
    fmk[i] = 0;
  }
  fmk[len] = 0;
  for (let j = k - 1; j >= 0; j--) {
    const base = j * S, next = base + S, bl = clue[j];
    bwd[base + len] = 0;
    for (let i = len - 1; i >= 0; i--) {
      const e = i + bl;
      let po = false;
      if (e <= len && e <= em[i]) {
        if (j === k - 1) po = bwd[last + e] === 1;
        else po = e < len && lc[e] !== F && bwd[next + e + 1] === 1;
      }
      if (po && (j === 0 ? fwd[i] === 1 : i >= 1 && lc[i - 1] !== F && fwd[base + i - 1] === 1)) { fmk[i]++; fmk[e]--; }
      let ok = lc[i] !== F && bwd[base + i + 1] === 1;
      if (!ok && po) ok = true;
      bwd[base + i] = ok ? 1 : 0;
      if (lc[i] !== F && fwd[base + i] === 1 && bwd[base + i + 1] === 1) ce[i] = 1;
    }
  }
  let run = 0;
  for (let c = 0; c < len; c++) {
    run += fmk[c];
    const cf = run > 0, me = ce[c] === 1;
    if (!cf && !me) return -1;
    oc[c] = cf && me ? U : cf ? F : E;
  }
  return 0;
}

// Propagate lines to a fixed point from the given seed line ids (rows, then H+cols), or all when seeds is null.
function pg(grid, W, H, rows, cols, seeds, sc, uR, uC, rD, cD, q) {
  const cap = q.length;
  let h = 0, t = 0;
  for (let y = 0; y < H; y++) rD[y] = 0;
  for (let x = 0; x < W; x++) cD[x] = 0;
  if (seeds === null) {
    for (let y = 0; y < H; y++) { rD[y] = 1; q[t++] = y; }
    for (let x = 0; x < W; x++) { cD[x] = 1; q[t++] = H + x; }
  } else {
    for (let i = 0; i < sc; i++) {
      const c = seeds[i];
      if (c < H) { if (!rD[c]) { rD[c] = 1; q[t++] = c; } }
      else { const x = c - H; if (!cD[x]) { cD[x] = 1; q[t++] = c; } }
    }
  }
  while (h !== t) {
    const code = q[h++];
    if (h === cap) h = 0;
    if (code < H) {
      const y = code, off = y * W;
      rD[y] = 0;
      if (++work > workMax) { aborted = true; return -1; }
      if (sl(grid, off, 1, W, rows[y]) < 0) return -1;
      let un = 0;
      for (let x = 0; x < W; x++) {
        const v = oc[x];
        if (v !== grid[off + x]) {
          grid[off + x] = v;
          if (!cD[x]) { cD[x] = 1; q[t++] = H + x; if (t === cap) t = 0; }
        }
        if (v === U) un++;
      }
      if (uR !== null) uR[y] = un;
    } else {
      const x = code - H;
      cD[x] = 0;
      if (++work > workMax) { aborted = true; return -1; }
      if (sl(grid, x, W, H, cols[x]) < 0) return -1;
      let un = 0;
      for (let y = 0; y < H; y++) {
        const v = oc[y], idx = y * W + x;
        if (v !== grid[idx]) {
          grid[idx] = v;
          if (!rD[y]) { rD[y] = 1; q[t++] = y; if (t === cap) t = 0; }
        }
        if (v === U) un++;
      }
      if (uC !== null) uC[x] = un;
    }
  }
  return 0;
}

function parse(t) {
  const ls = t.trim().split('\n');
  const [width, height] = ls[0].trim().split(/\s+/).map(Number);
  const c = (l) => { const s = l.trim(); return s === '0' || s === '' ? [] : s.split(/\s+/).map(Number); };
  return { width, height, rows: ls.slice(1, 1 + height).map(c), cols: ls.slice(1 + height, 1 + height + width).map(c) };
}

function solve(pz) {
  const W = pz.width, H = pz.height, rows = pz.rows, cols = pz.cols;
  const tot = W * H;
  const grid = new Int8Array(tot), uR = new Int32Array(H), uC = new Int32Array(W);
  const rD = new Uint8Array(H), cD = new Uint8Array(W), q = new Int32Array(H + W + 2);
  const seeds = new Int32Array(2), sSeen = new Uint8Array(H + W), sList = new Int32Array(H + W);
  let best = null, bestU = tot + 1, done = false;

  const recount = () => {
    for (let y = 0; y < H; y++) { let n = 0; const o = y * W; for (let x = 0; x < W; x++) if (grid[o + x] === U) n++; uR[y] = n; }
    for (let x = 0; x < W; x++) { let n = 0; for (let y = 0; y < H; y++) if (grid[y * W + x] === U) n++; uC[x] = n; }
  };
  const total = () => { let n = 0; for (let y = 0; y < H; y++) n += uR[y]; return n; };
  const sc = (i) => { const x = i % W; seeds[0] = (i - x) / W; seeds[1] = H + x; };
  const settle = (cells, n) => {
    let m = 0;
    for (let i = 0; i < n; i++) {
      const id = cells[i], x = id % W, y = (id - x) / W;
      if (!sSeen[y]) { sSeen[y] = 1; sList[m++] = y; }
      if (!sSeen[H + x]) { sSeen[H + x] = 1; sList[m++] = H + x; }
    }
    for (let i = 0; i < m; i++) sSeen[sList[i]] = 0;
    return pg(grid, W, H, rows, cols, sList, m, uR, uC, rD, cD, q);
  };

  // One probing pass: a cell whose filled or empty trial contradicts takes the other value; cells both
  // surviving trials agree on are forced. 1 = progress, 0 = none, -1 = contradiction.
  const probe = () => {
    const list = [];
    for (let i = 0; i < tot; i++) if (grid[i] === U) list.push(i);
    const forced = [];
    let moved = false;
    for (let li = 0; li < list.length; li++) {
      if (aborted) return 0;
      const id = list[li];
      if (grid[id] !== U) continue;
      const saved = grid.slice();
      sc(id);
      grid[id] = F;
      if (pg(grid, W, H, rows, cols, seeds, 2, uR, uC, rD, cD, q) < 0) {
        grid.set(saved); recount(); grid[id] = E;
        if (pg(grid, W, H, rows, cols, seeds, 2, uR, uC, rD, cD, q) < 0) return -1;
        moved = true;
        continue;
      }
      const ft = grid.slice();
      grid.set(saved); recount(); grid[id] = E;
      if (pg(grid, W, H, rows, cols, seeds, 2, uR, uC, rD, cD, q) < 0) {
        grid.set(ft); recount(); moved = true;
        continue;
      }
      forced.length = 0;
      for (let k = 0; k < list.length; k++) {
        const j = list[k];
        if (saved[j] === U && ft[j] !== U && ft[j] === grid[j]) { saved[j] = ft[j]; forced.push(j); }
      }
      grid.set(saved); recount();
      if (forced.length > 0) { moved = true; if (settle(forced, forced.length) < 0) return -1; }
    }
    return moved ? 1 : 0;
  };

  // Depth-first search on single cells; the grid is propagated when a node is entered.
  const dfs = () => {
    if (aborted) return false;
    const left = total();
    if (left === 0) { done = true; return true; }
    if (left < bestU) { bestU = left; best = grid.slice(); }
    let bl = -1, bn = tot + 1, isRow = true;
    for (let y = 0; y < H; y++) if (uR[y] > 0 && uR[y] < bn) { bn = uR[y]; bl = y; isRow = true; }
    for (let x = 0; x < W; x++) if (uC[x] > 0 && uC[x] < bn) { bn = uC[x]; bl = x; isRow = false; }
    let cell = -1, bc = tot + 1;
    if (isRow) {
      const o = bl * W;
      for (let x = 0; x < W; x++) if (grid[o + x] === U && uC[x] < bc) { bc = uC[x]; cell = o + x; }
    } else {
      for (let y = 0; y < H; y++) if (grid[y * W + bl] === U && uR[y] < bc) { bc = uR[y]; cell = y * W + bl; }
    }
    if (cell < 0) return false;
    const saved = grid.slice();
    sc(cell);
    grid[cell] = F;
    if (pg(grid, W, H, rows, cols, seeds, 2, uR, uC, rD, cD, q) >= 0 && dfs()) return true;
    if (aborted) return false;
    grid.set(saved); recount(); grid[cell] = E;
    if (pg(grid, W, H, rows, cols, seeds, 2, uR, uC, rD, cD, q) >= 0 && dfs()) return true;
    if (aborted) return false;
    grid.set(saved); recount();
    return false;
  };

  work = 0; aborted = false;
  const side = W > H ? W : H;
  const passes = side <= 30 ? 24 : side <= 55 ? 60 : 1;
  const searchOk = side <= 55;
  const cap = side <= 30 ? 350000 : side <= 55 ? 650000 : 45000;
  workMax = Math.min(cap, budget > 2500 ? budget : 2500);
  if (pg(grid, W, H, rows, cols, null, 0, uR, uC, rD, cD, q) < 0) return grid;
  if (total() === 0) { done = true; return grid; }
  for (let p = 0; p < passes; p++) {
    if (aborted) break;
    const r = probe();
    if (r < 0) break;
    if (r === 0) break;
    if (total() === 0) { done = true; return grid; }
  }
  if (searchOk && !done && !aborted && total() > 0) dfs();
  if (done) return grid;
  return best === null ? grid : best;
}

const txt = (pz, g) => {
  const out = [];
  for (let y = 0; y < pz.height; y++) {
    let s = '';
    for (let x = 0; x < pz.width; x++) s += g[y * pz.width + x] === F ? '#' : '.';
    out.push(s);
  }
  return out.join('\n') + '\n';
};

for (const id of readdirSync(I).sort()) {
  let t;
  try { t = readFileSync(join(I, id, 'puzzle.txt'), 'utf8'); } catch { continue; }
  const pz = parse(t);
  const g = solve(pz);
  budget -= work;
  if (budget < 0) budget = 0;
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), txt(pz, g));
}
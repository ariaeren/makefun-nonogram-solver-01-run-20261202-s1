// nonogram-solver-01 entry: a general nonogram solver.
// Reads every puzzle under MAKEFUN_INPUT_DIR and writes a clue-satisfying grid under MAKEFUN_OUTPUT_DIR.
// Deterministic: every search limit is a counted amount of work, never the clock.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const PROBE_PASSES = process.env.MF_PROBE === undefined ? 40 : Number(process.env.MF_PROBE);

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Scratch for one line solve (a line is under 128 cells with under 128 blocks).
const CAP = 128;
const fwd = new Uint8Array(CAP * CAP);
const bwd = new Uint8Array(CAP * CAP);
const emptyBefore = new Int32Array(CAP + 1);
const filledBefore = new Int32Array(CAP + 1);
const canEmpty = new Uint8Array(CAP);
const fillMark = new Int32Array(CAP + 1);
const lineCells = new Int8Array(CAP);
const outCells = new Int8Array(CAP);
const lim = new Int32Array(CAP + 1);
const nxt = new Int32Array(CAP + 1);

let work = 0;
let workMax = 0;
let aborted = false;

// Solve one line exactly: outCells gets every cell that all arrangements of the clue agree on.
// Returns 0 on success, -1 when no arrangement fits the known cells.
function solveLine(grid, offset, stride, length, clue) {
  for (let i = 0; i < length; i++) lineCells[i] = grid[offset + i * stride];
  let unknown = 0;
  for (let i = 0; i < length; i++) if (lineCells[i] === UNKNOWN) unknown++;
  if (unknown === 0) {
    let block = 0;
    let run = 0;
    let ok = true;
    for (let i = 0; i < length; i++) {
      if (lineCells[i] === FILLED) run++;
      else if (run > 0) {
        if (block >= clue.length || clue[block] !== run) { ok = false; break; }
        block++; run = 0;
      }
    }
    if (ok && run > 0) {
      if (block >= clue.length || clue[block] !== run) ok = false;
      else block++;
    }
    if (!ok || block !== clue.length) return -1;
    for (let i = 0; i < length; i++) outCells[i] = lineCells[i];
    return 0;
  }

  const k = clue.length;
  emptyBefore[0] = 0;
  filledBefore[0] = 0;
  for (let i = 0; i < length; i++) {
    const v = lineCells[i];
    emptyBefore[i + 1] = emptyBefore[i] + (v === EMPTY ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i] + (v === FILLED ? 1 : 0);
  }
  const S = CAP;
  // fwd[j*S+i]: the first j blocks fit inside the prefix [0, i).
  for (let i = 0; i <= length; i++) fwd[i] = filledBefore[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const base = j * S;
    const prev = base - S;
    const len = clue[j - 1];
    fwd[base] = 0;
    for (let i = 1; i <= length; i++) {
      let ok = lineCells[i - 1] !== FILLED && fwd[base + i - 1] === 1;
      const s = i - len;
      if (!ok && s >= 0 && emptyBefore[i] === emptyBefore[s]) {
        if (j === 1) ok = fwd[s] === 1;
        else ok = s >= 1 && lineCells[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
      }
      fwd[base + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * S + length] !== 1) return -1;

  // bwd[j*S+i]: blocks j..k-1 fit inside the suffix [i, length).
  const last = k * S;
  for (let i = 0; i <= length; i++) bwd[last + i] = filledBefore[length] - filledBefore[i] === 0 ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const base = j * S;
    const next = base + S;
    const len = clue[j];
    bwd[base + length] = 0;
    for (let i = length - 1; i >= 0; i--) {
      let ok = lineCells[i] !== FILLED && bwd[base + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= length && emptyBefore[e] === emptyBefore[i]) {
        if (j === k - 1) ok = bwd[last + e] === 1;
        else ok = e < length && lineCells[e] !== FILLED && bwd[next + e + 1] === 1;
      }
      bwd[base + i] = ok ? 1 : 0;
    }
  }

  for (let c = 0; c < length; c++) {
    if (lineCells[c] === FILLED) { canEmpty[c] = 0; continue; }
    let ce = 0;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * S + c] === 1 && bwd[j * S + c + 1] === 1) { ce = 1; break; }
    }
    canEmpty[c] = ce;
  }
  for (let c = 0; c <= length; c++) fillMark[c] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    const base = j * S;
    for (let s = 0; s + len <= length; s++) {
      if (emptyBefore[s + len] !== emptyBefore[s]) continue;
      const left = j === 0
        ? fwd[s] === 1
        : s >= 1 && lineCells[s - 1] !== FILLED && fwd[base + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1
        ? bwd[last + e] === 1
        : e < length && lineCells[e] !== FILLED && bwd[(j + 1) * S + e + 1] === 1;
      if (!right) continue;
      fillMark[s]++;
      fillMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < length; c++) {
    run += fillMark[c];
    const canFill = run > 0;
    const mayEmpty = canEmpty[c] === 1;
    if (!canFill && !mayEmpty) return -1;
    outCells[c] = canFill && mayEmpty ? UNKNOWN : canFill ? FILLED : EMPTY;
  }
  return 0;
}

// Faster version of solveLine: two DP passes instead of four, with the empty/next-empty bounds
// precomputed, and the canEmpty and placement marks folded into the backward pass.
function solveLineFast(grid, offset, stride, length, clue) {
  const line = lineCells;
  for (let i = 0; i < length; i++) line[i] = grid[offset + i * stride];
  let unknown = 0;
  for (let i = 0; i < length; i++) if (line[i] === UNKNOWN) unknown++;
  if (unknown === 0) {
    let block = 0;
    let run = 0;
    let ok = true;
    for (let i = 0; i < length; i++) {
      if (line[i] === FILLED) run++;
      else if (run > 0) {
        if (block >= clue.length || clue[block] !== run) { ok = false; break; }
        block++; run = 0;
      }
    }
    if (ok && run > 0) {
      if (block >= clue.length || clue[block] !== run) ok = false;
      else block++;
    }
    if (!ok || block !== clue.length) return -1;
    for (let i = 0; i < length; i++) outCells[i] = line[i];
    return 0;
  }
  const k = clue.length;
  let firstFilled = length;
  for (let i = 0; i < length; i++) if (line[i] === FILLED) { firstFilled = i; break; }
  let lastFilled = -1;
  for (let i = length - 1; i >= 0; i--) if (line[i] === FILLED) { lastFilled = i; break; }
  let previousEmpty = -1;
  for (let i = 0; i <= length; i++) {
    lim[i] = previousEmpty + 1;
    if (i < length && line[i] === EMPTY) previousEmpty = i;
  }
  let followingEmpty = length;
  for (let i = length; i >= 0; i--) {
    nxt[i] = followingEmpty;
    if (i > 0 && line[i - 1] === EMPTY) followingEmpty = i - 1;
  }
  const S = length + 1;
  for (let i = 0; i <= length; i++) fwd[i] = i <= firstFilled ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const base = j * S;
    const prev = base - S;
    const len = clue[j - 1];
    fwd[base] = 0;
    for (let i = 1; i <= length; i++) {
      let ok = line[i - 1] !== FILLED && fwd[base + i - 1] === 1;
      if (!ok) {
        const s = i - len;
        if (s >= 0 && i <= nxt[s]) {
          if (j === 1) ok = fwd[s] === 1;
          else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
        }
      }
      fwd[base + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * S + length] !== 1) return -1;

  const lastK = k * S;
  for (let i = 0; i <= length; i++) bwd[lastK + i] = i > lastFilled ? 1 : 0;
  for (let i = 0; i < length; i++) {
    canEmpty[i] = line[i] !== FILLED && fwd[lastK + i] === 1 && bwd[lastK + i + 1] === 1 ? 1 : 0;
    fillMark[i] = 0;
  }
  fillMark[length] = 0;
  for (let j = k - 1; j >= 0; j--) {
    const base = j * S;
    const next = base + S;
    const len = clue[j];
    bwd[base + length] = 0;
    for (let i = length - 1; i >= 0; i--) {
      const e = i + len;
      let placeOk = false;
      if (e <= length && e <= nxt[i]) {
        if (j === k - 1) placeOk = bwd[lastK + e] === 1;
        else placeOk = e < length && line[e] !== FILLED && bwd[next + e + 1] === 1;
      }
      if (placeOk) {
        const leftOk = j === 0
          ? fwd[i] === 1
          : i >= 1 && line[i - 1] !== FILLED && fwd[base + i - 1] === 1;
        if (leftOk) { fillMark[i]++; fillMark[e]--; }
      }
      let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
      if (!ok && placeOk) ok = true;
      bwd[base + i] = ok ? 1 : 0;
      if (line[i] !== FILLED && fwd[base + i] === 1 && bwd[base + i + 1] === 1) canEmpty[i] = 1;
    }
  }
  let run = 0;
  for (let c = 0; c < length; c++) {
    run += fillMark[c];
    const canFill = run > 0;
    const mayEmpty = canEmpty[c] === 1;
    if (!canFill && !mayEmpty) return -1;
    outCells[c] = canFill && mayEmpty ? UNKNOWN : canFill ? FILLED : EMPTY;
  }
  return 0;
}

// Propagate lines to a fixed point, starting from `seeds` (rows, then H+columns) or every line when null.
// Returns 0 when consistent, -1 on a contradiction or an exhausted work budget.
function propagate(grid, W, H, rows, cols, seeds, seedCount, unkR, unkC, rowDirty, colDirty, queue) {
  const cap = queue.length;
  let head = 0;
  let tail = 0;
  for (let y = 0; y < H; y++) rowDirty[y] = 0;
  for (let x = 0; x < W; x++) colDirty[x] = 0;
  if (seeds === null) {
    for (let y = 0; y < H; y++) { rowDirty[y] = 1; queue[tail++] = y; }
    for (let x = 0; x < W; x++) { colDirty[x] = 1; queue[tail++] = H + x; }
  } else {
    for (let i = 0; i < seedCount; i++) {
      const c = seeds[i];
      if (c < H) {
        if (!rowDirty[c]) { rowDirty[c] = 1; queue[tail++] = c; }
      } else {
        const x = c - H;
        if (!colDirty[x]) { colDirty[x] = 1; queue[tail++] = c; }
      }
    }
  }
  while (head !== tail) {
    const code = queue[head++];
    if (head === cap) head = 0;
    if (code < H) {
      const y = code;
      rowDirty[y] = 0;
      const off = y * W;
      if (++work > workMax) { aborted = true; return -1; }
      if (solveLineFast(grid, off, 1, W, rows[y]) < 0) return -1;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        const v = outCells[x];
        if (v !== grid[off + x]) {
          grid[off + x] = v;
          if (!colDirty[x]) { colDirty[x] = 1; queue[tail++] = H + x; if (tail === cap) tail = 0; }
        }
        if (v === UNKNOWN) unknown++;
      }
      if (unkR !== null) unkR[y] = unknown;
    } else {
      const x = code - H;
      colDirty[x] = 0;
      if (++work > workMax) { aborted = true; return -1; }
      if (solveLineFast(grid, x, W, H, cols[x]) < 0) return -1;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        const v = outCells[y];
        const idx = y * W + x;
        if (v !== grid[idx]) {
          grid[idx] = v;
          if (!rowDirty[y]) { rowDirty[y] = 1; queue[tail++] = y; if (tail === cap) tail = 0; }
        }
        if (v === UNKNOWN) unknown++;
      }
      if (unkC !== null) unkC[x] = unknown;
    }
  }
  return 0;
}

export function debugLineFast(cells, clue) {
  const g = Int8Array.from(cells);
  const r = solveLineFast(g, 0, 1, cells.length, clue);
  return { count: r, out: Array.from(outCells.subarray(0, cells.length)) };
}

// Diagnostic only: number of arrangements of a line consistent with the current cells (capped).
function countLine(grid, offset, stride, length, clue) {
  const cnt = new Float64Array((clue.length + 1) * (length + 2));
  const S = length + 2;
  const eb = new Int32Array(length + 1);
  const fb = new Int32Array(length + 1);
  for (let i = 0; i < length; i++) {
    const v = grid[offset + i * stride];
    eb[i + 1] = eb[i] + (v === EMPTY ? 1 : 0);
    fb[i + 1] = fb[i] + (v === FILLED ? 1 : 0);
  }
  cnt[0] = fb[0] === 0 ? 1 : 0;
  for (let i = 1; i <= length; i++) cnt[i] = fb[i] === 0 ? 1 : 0;
  const k = clue.length;
  for (let j = 1; j <= k; j++) {
    const base = j * S, prev = base - S, len = clue[j - 1];
    for (let i = 1; i <= length; i++) {
      let v = grid[offset + (i - 1) * stride] !== FILLED ? cnt[base + i - 1] : 0;
      const s = i - len;
      if (s >= 0 && eb[i] === eb[s]) {
        if (j === 1) v += cnt[s];
        else if (s >= 1 && grid[offset + (s - 1) * stride] !== FILLED) v += cnt[prev + s - 1];
      }
      cnt[base + i] = v > 1e15 ? 1e15 : v;
    }
  }
  return cnt[k * S + length];
}

function puzzleFromText(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l) => {
    const t = l.trim();
    return t === '0' || t === '' ? [] : t.split(/\s+/).map(Number);
  };
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

function solvePuzzle(puzzle) {
  const W = puzzle.width;
  const H = puzzle.height;
  const rows = puzzle.rows;
  const cols = puzzle.cols;
  const total = W * H;
  const grid = new Int8Array(total);
  const unkR = new Int32Array(H);
  const unkC = new Int32Array(W);
  const rowDirty = new Uint8Array(H);
  const colDirty = new Uint8Array(W);
  const queue = new Int32Array(H + W + 2);
  const seeds = new Int32Array(2);
  const seedSeen = new Uint8Array(H + W);
  const seedList = new Int32Array(H + W);
  let best = null;
  let bestUnknown = total + 1;
  let solved = false;

  const recount = () => {
    for (let y = 0; y < H; y++) {
      let n = 0;
      const off = y * W;
      for (let x = 0; x < W; x++) if (grid[off + x] === UNKNOWN) n++;
      unkR[y] = n;
    }
    for (let x = 0; x < W; x++) {
      let n = 0;
      for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) n++;
      unkC[x] = n;
    }
  };

  const remaining = () => {
    let n = 0;
    for (let y = 0; y < H; y++) n += unkR[y];
    return n;
  };

  const seedCell = (idx) => {
    const x = idx % W;
    seeds[0] = (idx - x) / W;
    seeds[1] = H + x;
  };

  const settleCells = (cells, count) => {
    let n = 0;
    for (let i = 0; i < count; i++) {
      const idx = cells[i];
      const x = idx % W;
      const y = (idx - x) / W;
      if (!seedSeen[y]) { seedSeen[y] = 1; seedList[n++] = y; }
      if (!seedSeen[H + x]) { seedSeen[H + x] = 1; seedList[n++] = H + x; }
    }
    for (let i = 0; i < n; i++) seedSeen[seedList[i]] = 0;
    return propagate(grid, W, H, rows, cols, seedList, n, unkR, unkC, rowDirty, colDirty, queue);
  };

  // One probing pass: a cell whose filled (or empty) trial contradicts must take the other value,
  // and a cell both surviving trials agree on is forced. Returns 1 on progress, 0 when nothing
  // moves, -1 on a contradiction.
  const probePass = () => {
    const list = [];
    for (let i = 0; i < total; i++) if (grid[i] === UNKNOWN) list.push(i);
    const forced = [];
    let changed = false;
    for (let li = 0; li < list.length; li++) {
      if (aborted) return 0;
      const idx = list[li];
      if (grid[idx] !== UNKNOWN) continue;
      const saved = grid.slice();
      seedCell(idx);
      grid[idx] = FILLED;
      if (propagate(grid, W, H, rows, cols, seeds, 2, unkR, unkC, rowDirty, colDirty, queue) < 0) {
        grid.set(saved);
        recount();
        grid[idx] = EMPTY;
        if (propagate(grid, W, H, rows, cols, seeds, 2, unkR, unkC, rowDirty, colDirty, queue) < 0) return -1;
        changed = true;
        continue;
      }
      const filledTrial = grid.slice();
      grid.set(saved);
      recount();
      grid[idx] = EMPTY;
      if (propagate(grid, W, H, rows, cols, seeds, 2, unkR, unkC, rowDirty, colDirty, queue) < 0) {
        grid.set(filledTrial);
        recount();
        changed = true;
        continue;
      }
      forced.length = 0;
      for (let k = 0; k < list.length; k++) {
        const j = list[k];
        if (saved[j] === UNKNOWN && filledTrial[j] !== UNKNOWN && filledTrial[j] === grid[j]) {
          saved[j] = filledTrial[j];
          forced.push(j);
        }
      }
      grid.set(saved);
      recount();
      if (forced.length > 0) {
        changed = true;
        if (settleCells(forced, forced.length) < 0) return -1;
      }
    }
    return changed ? 1 : 0;
  };

  // Depth-first search over single cells; the grid is already propagated when a node is entered.
  const search = () => {
    if (aborted) return false;
    const left = remaining();
    if (left === 0) { solved = true; return true; }
    if (left < bestUnknown) {
      bestUnknown = left;
      best = grid.slice();
    }
    let bestLine = -1;
    let bestUnknownLine = total + 1;
    let bestIsRow = true;
    for (let y = 0; y < H; y++) {
      if (unkR[y] > 0 && unkR[y] < bestUnknownLine) { bestUnknownLine = unkR[y]; bestLine = y; bestIsRow = true; }
    }
    for (let x = 0; x < W; x++) {
      if (unkC[x] > 0 && unkC[x] < bestUnknownLine) { bestUnknownLine = unkC[x]; bestLine = x; bestIsRow = false; }
    }
    let cell = -1;
    let bestCross = total + 1;
    if (bestIsRow) {
      const off = bestLine * W;
      for (let x = 0; x < W; x++) {
        if (grid[off + x] === UNKNOWN && unkC[x] < bestCross) { bestCross = unkC[x]; cell = off + x; }
      }
    } else {
      for (let y = 0; y < H; y++) {
        if (grid[y * W + bestLine] === UNKNOWN && unkR[y] < bestCross) { bestCross = unkR[y]; cell = y * W + bestLine; }
      }
    }
    if (cell < 0) return false;
    const saved = grid.slice();
    seedCell(cell);
    grid[cell] = FILLED;
    if (propagate(grid, W, H, rows, cols, seeds, 2, unkR, unkC, rowDirty, colDirty, queue) >= 0) {
      if (search()) return true;
    }
    if (aborted) return false;
    grid.set(saved);
    recount();
    grid[cell] = EMPTY;
    if (propagate(grid, W, H, rows, cols, seeds, 2, unkR, unkC, rowDirty, colDirty, queue) >= 0) {
      if (search()) return true;
    }
    if (aborted) return false;
    grid.set(saved);
    recount();
    return false;
  };

  work = 0;
  aborted = false;
  const side = W > H ? W : H;
  const probePasses = process.env.MF_PROBE !== undefined ? Number(process.env.MF_PROBE) : side <= 30 ? 24 : side <= 55 ? 60 : 3;
  const doSearch = process.env.MF_NOSEARCH ? false : side <= 55;
  workMax = Number(process.env.MF_BUDGET ?? 0) ||
    (side <= 30 ? 180000 + total * 80 : side <= 55 ? 500000 + total * 300 : 150000 + total * 30);

  if (propagate(grid, W, H, rows, cols, null, 0, unkR, unkC, rowDirty, colDirty, queue) < 0) return grid;
  if (remaining() === 0) { solved = true; return grid; }
  for (let p = 0; p < probePasses; p++) {
    if (aborted) break;
    const r = probePass();
    if (r < 0) break;
    if (r === 0) break;
    if (remaining() === 0) { solved = true; return grid; }
  }
  if (process.env.MF_STATS) {
    let minCount = Infinity;
    let minLine = '';
    for (let y = 0; y < H; y++) {
      if (unkR[y] === 0) continue;
      const c = countLine(grid, y * W, 1, W, rows[y]);
      if (c < minCount) { minCount = c; minLine = 'r' + y; }
    }
    for (let x = 0; x < W; x++) {
      if (unkC[x] === 0) continue;
      const c = countLine(grid, x, W, H, cols[x]);
      if (c < minCount) { minCount = c; minLine = 'c' + x; }
    }
    console.error('STATS rem', remaining(), 'minCount', minCount, minLine, 'work', work, 'aborted', aborted);
  }
  if (process.env.MF_NOSEARCH) return solved ? grid : (best === null ? grid : best);
  if (doSearch && !solved && !aborted && remaining() > 0) search();
  if (solved) return grid;
  return best === null ? grid : best;
}

function gridText(puzzle, grid) {
  const out = [];
  const W = puzzle.width;
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < W; x++) row += grid[y * W + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

if (process.env.MF_LIB !== '1') for (const id of readdirSync(INPUT).sort()) {
  let text;
  try {
    text = readFileSync(join(INPUT, id, 'puzzle.txt'), 'utf8');
  } catch {
    continue;
  }
  const puzzle = puzzleFromText(text);
  const started = Date.now();
  const grid = solvePuzzle(puzzle);
  if (process.env.MF_DEBUG) console.error(id, puzzle.width + 'x' + puzzle.height, 'work', work, 'ms', Date.now() - started);
  mkdirSync(join(OUTPUT, id), { recursive: true });
  writeFileSync(join(OUTPUT, id, 'solution.txt'), gridText(puzzle, grid));
}

export { solveLine, solveLineFast, puzzleFromText, solvePuzzle, gridText };
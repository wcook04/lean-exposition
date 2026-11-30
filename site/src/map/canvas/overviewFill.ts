// The overview's tiles sized to the canvas they open in. A whole-paper map is drawn so that, at the
// scale it opens at, every tile shows its complete title at one shared size. The drawing's gaps and
// line lanes are world-sized while words are screen-sized (tree.css divides font sizes and strokes by
// the camera's scale), so the map opens at the smallest scale that keeps its gaps readable, and the
// tiles take everything else. Each rank gets its own tile shape: a rank of few tiles has wide ones,
// whose titles need fewer lines, and every rank is only as tall as its titles need; what height is
// left opens the gaps between ranks. Only when even the smallest size cannot be read does the map
// fall back to colour chips (CHIP_W, CHIP_H in representation.ts).

import { DENSE_TITLE_SIZES, KICKER_LINE, KICKER_MIN_TITLE, wrapLines, type MeasuredTitle, type TileBox } from "./representation";

/** Screen widths a fitted overview's tiles stay between. */
export const FILL_W_MIN = 64;
export const FILL_W_MAX = 280;
/** A rank of few tiles widens them at most this much beyond the widest rank's tiles. */
const STRETCH_MAX = 2.6;
/** The gaps a fitted overview keeps on screen: between tiles in a row, and on average between rows. */
const GAP_X = 5;
const GAP_Y = 11;
/** A row gap grows to at most this much (screen pixels); past that the drawing is centred instead. */
const GAP_MAX = 56;
/** The main result's plate on screen: its title and the "Main result" line. */
const PLATE_H = 66;

/** One rank of the trial layout: how many tiles it has, and their titles. */
export interface OverviewRank {
  tiles: number;
  titles: readonly MeasuredTitle[];
  /** Whether any tile in the rank shows a printed name above its title. */
  kicker: boolean;
}

/** How a dense layout's span responds to its tile size, from two trial layouts. */
export interface OverviewSpan {
  /** Trial tile size, in world pixels, and the plate's trial height. */
  w0: number;
  h0: number;
  rootH0: number;
  /** The drawing's width and height at the trial size, padding included. */
  W0: number;
  H0: number;
  /** World pixels of drawing width per pixel of tile width (about the widest row's tile count). */
  slopeW: number;
  /** The world gap between neighbouring tiles in a row. */
  sepX: number;
  /** The ranks under the main result, top to bottom. */
  ranks: readonly OverviewRank[];
}

export interface OverviewPlan {
  /** Each rank's tile size in world pixels, top to bottom under the plate, and the extra gap between ranks. */
  widths: number[];
  heights: number[];
  gap: number;
  /** The main result's plate, in world pixels. */
  rootW: number;
  rootH: number;
  /** The scale the fitted drawing opens at. */
  k: number;
  /** The shared title size on screen, and whether tiles show their result's printed name. */
  size: number;
  kickers: boolean;
}

/**
 * The size every title of one map takes: the largest in the table at which each title fits whole in
 * `width` and `room` (screen pixels). Null when no size fits them all.
 */
export function sharedTitleSize(titles: readonly MeasuredTitle[], width: number, room: number, table = DENSE_TITLE_SIZES.card): number | null {
  for (const size of table.sizes) {
    const max = Math.max(1, Math.floor((room + 0.5) / (size * table.lineH)));
    if (titles.every((t) => wrapLines(t, size, width) <= max)) return size;
  }
  return null;
}

/** The screen height a tile needs to show every title whole at `size`, or Infinity when a word is wider than the line. */
export function tileHeightFor(titles: readonly MeasuredTitle[], size: number, width: number, box: TileBox, reserve: number, lineH = DENSE_TITLE_SIZES.card.lineH): number {
  let lines = 1;
  for (const t of titles) lines = Math.max(lines, wrapLines(t, size, width));
  return 2 * box.border + box.padTop + box.padBottom + reserve + lines * size * lineH;
}

/**
 * Tile sizes, row gap, opening scale and title size for an overview opened in a canvas `vp` wide and
 * tall. `rail` is the coloured bar a toned tile's words start after. `widthScale` narrows every rank's
 * tiles, for a second pass when the laid-out drawing came out wider than planned.
 */
export function planOverview(span: OverviewSpan, vp: { width: number; height: number }, box: TileBox, rail: number, widthScale = 1): OverviewPlan {
  const { w0, h0, rootH0, W0, H0, slopeW, sepX, ranks } = span;
  const table = DENSE_TITLE_SIZES.card;
  const n = ranks.length;
  const slope = Math.max(1, slopeW);
  // What of the drawing is not tiles, in world pixels: lanes, gaps and padding.
  const lanesW = Math.max(0, W0 - slope * w0);
  const lanesH = Math.max(0, H0 - n * h0 - rootH0);
  const rowGap = n > 0 ? lanesH / n : lanesH;
  const k = Math.min(1, Math.max(0.25, GAP_X / Math.max(1, sepX), n > 0 ? GAP_Y / Math.max(1, rowGap) : 0));
  // On screen: the widest rank's tiles share the width its gaps leave; a rank of fewer tiles widens them.
  const unit = Math.max(FILL_W_MIN, Math.min(FILL_W_MAX, ((vp.width - k * lanesW) / slope) * widthScale));
  const most = Math.max(1, ...ranks.map((r) => r.tiles));
  const widths = ranks.map((r) => Math.max(unit, Math.min(FILL_W_MAX * widthScale, unit * Math.min(STRETCH_MAX, most / Math.max(1, r.tiles)))));
  const lines = widths.map((w) => w - 2 * box.border - 2 * box.padX - rail);
  const fixed = k * lanesH + PLATE_H;
  const heightsAt = (size: number, kick: boolean) =>
    ranks.map((r, i) => tileHeightFor(r.titles, size, lines[i], box, kick && r.kicker ? KICKER_LINE : 0, table.lineH));
  const total = (hs: number[]) => fixed + hs.reduce((a, b) => a + b, 0);
  const best = (kick: boolean) => {
    for (const size of table.sizes) {
      const hs = heightsAt(size, kick);
      if (total(hs) <= vp.height) return { size, hs };
    }
    return null;
  };
  const anyKicker = ranks.some((r) => r.kicker);
  let kick = anyKicker;
  let pick = kick ? best(true) : null;
  if (!pick || pick.size < KICKER_MIN_TITLE) {
    const plain = best(false);
    if (plain && (!pick || plain.size > pick.size)) {
      pick = plain;
      kick = false;
    }
  }
  const smallest = table.sizes[table.sizes.length - 1];
  if (!pick) {
    // Nothing fits whole even at the smallest size: share the height there is in proportion to need,
    // and let the longest titles be cut.
    kick = false;
    const hs = heightsAt(smallest, false).map((h) => (Number.isFinite(h) ? h : 4 * smallest * table.lineH));
    const scale = Math.max(0.2, (vp.height - fixed) / Math.max(1, hs.reduce((a, b) => a + b, 0)));
    const floor = 2 * box.border + box.padTop + box.padBottom + smallest * table.lineH;
    pick = { size: smallest, hs: hs.map((h) => Math.max(floor, h * Math.min(1, scale))) };
  }
  const heights = pick.hs.map((h) => Math.ceil(h));
  const spare = vp.height - total(heights);
  const gap = n > 0 ? Math.max(0, Math.min(spare / n, GAP_MAX)) * 0.9 : 0;
  return {
    widths: widths.map((w) => w / k),
    heights: heights.map((h) => h / k),
    gap: gap / k,
    rootW: Math.max(240, Math.min(420, 2.4 * unit)) / k,
    rootH: PLATE_H / k,
    k,
    size: pick.size,
    kickers: kick,
  };
}

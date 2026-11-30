// The overview's tiles sized to the canvas they open in. A whole-paper map is drawn so that, at the
// scale it opens at, every tile shows its complete title at one shared size. The drawing's gaps and
// line lanes are world-sized while words are screen-sized (tree.css divides font sizes and strokes by
// the camera's scale), so the map opens at the smallest scale that keeps its gaps readable, and the
// tiles take everything else: the canvas's width, then as much height as the longest title needs,
// and what height is left opens the gaps between rows. Only when even the smallest size cannot be
// read does the map fall back to colour chips (CHIP_W, CHIP_H in representation.ts).

import { DENSE_TITLE_SIZES, KICKER_LINE, KICKER_MIN_TITLE, wrapLines, type MeasuredTitle, type TileBox } from "./representation";

/** Screen widths a fitted overview's tiles stay between. */
export const FILL_W_MIN = 64;
export const FILL_W_MAX = 260;
/** The gaps a fitted overview keeps on screen: between tiles in a row, and on average between rows. */
const GAP_X = 5;
const GAP_Y = 12;
/** A row gap grows to at most this many tile heights; past that the drawing is centred instead. */
const GAP_MAX = 1.1;

/** How a dense layout's span responds to its tile size, from two trial layouts. */
export interface OverviewSpan {
  /** Trial tile size, in world pixels. */
  w0: number;
  h0: number;
  /** The drawing's width and height at the trial size, padding included. */
  W0: number;
  H0: number;
  /** World pixels of drawing width per pixel of tile width (about the widest row's tile count). */
  slopeW: number;
  /** Ranks, each as tall as its tiles: drawing height per pixel of tile height. */
  rows: number;
  /** The world gap between neighbouring tiles in a row. */
  sepX: number;
}

export interface OverviewPlan {
  /** Tile size in world pixels, and the extra gap between ranks. */
  w: number;
  h: number;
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
 * Tile size, row gap, opening scale and title size for an overview opened in a canvas `vp` wide and
 * tall. `rail` is the coloured bar a toned tile's words start after; `kickers` says whether any tile
 * has a printed name to show above its title.
 */
export function planOverview(span: OverviewSpan, vp: { width: number; height: number }, titles: readonly MeasuredTitle[], box: TileBox, rail: number, kickers: boolean): OverviewPlan {
  const { w0, h0, W0, H0, slopeW, rows, sepX } = span;
  const table = DENSE_TITLE_SIZES.card;
  const n = Math.max(1, rows);
  const slope = Math.max(1, slopeW);
  // What of the drawing is not tiles, in world pixels: row gaps and lanes, the plate's extra height, padding.
  const lanesW = Math.max(0, W0 - slope * w0);
  const lanesH = Math.max(0, H0 - n * h0);
  const rowGap = n > 1 ? lanesH / (n - 1) : lanesH;
  const k = Math.min(1, Math.max(0.25, GAP_X / Math.max(1, sepX), n > 1 ? GAP_Y / Math.max(1, rowGap) : 0));
  // On screen: the tiles' width, then the height each may take if the rows keep their smallest gaps.
  const tw = Math.max(FILL_W_MIN, Math.min(FILL_W_MAX, (vp.width - k * lanesW) / slope));
  const room = (vp.height - k * lanesH) / n;
  const line = tw - 2 * box.border - 2 * box.padX - rail;
  const best = (reserve: number) => {
    for (const size of table.sizes) {
      const need = tileHeightFor(titles, size, line, box, reserve, table.lineH);
      if (need <= room) return { size, need };
    }
    return null;
  };
  let kick = kickers;
  let pick = kick ? best(KICKER_LINE) : null;
  if (!pick || pick.size < KICKER_MIN_TITLE) {
    const plain = best(0);
    if (plain && (!pick || plain.size > pick.size)) {
      pick = plain;
      kick = false;
    }
  }
  const smallest = table.sizes[table.sizes.length - 1];
  // Nothing fits whole even at the smallest size: keep the room there is, and let the longest titles be cut.
  if (!pick) {
    kick = false;
    pick = { size: smallest, need: Math.max(room, 2 * box.border + box.padTop + box.padBottom + 2 * smallest * table.lineH) };
  }
  const th = Math.ceil(pick.need);
  const spare = vp.height - (k * lanesH + n * th);
  const gap = n > 1 ? (Math.max(0, Math.min(spare / (n - 1), GAP_MAX * th)) * 0.92) / k : 0;
  return {
    w: tw / k,
    h: th / k,
    gap,
    rootW: Math.max(240, Math.min(400, 2.2 * tw)) / k,
    rootH: Math.max(58, th + 18) / k,
    k,
    size: pick.size,
    kickers: kick,
  };
}

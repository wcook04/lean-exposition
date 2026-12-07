// The argument as a map you unfold. The goal sits at the top as a compact plate;
// beneath it are the results it uses, each a card with its name in words. A
// card's inputs control (or Enter on the selected card) shows what that result
// uses, one level at a time. A click selects a card and lights its direct inputs
// and one route up to the goal, moving the camera only as far as that needs.
// Each line runs from a result up into the result it helps establish, typed by
// colour and pattern: recorded support, explicit assumption, recorded Lean
// correspondence. The underlying graph is not a tree: a result used several
// times is drawn once. The drawing is simplified only where a longer chain of
// recorded support already joins two records, and says so.
//
// Every record always shows words (DESIGN.md). Past k = 0.8 a card shows its
// title alone in a tile. "Steps" opens at reading size. "Overview" draws
// the whole argument in a dense layout that fits the visible canvas.
//
// Layout, connectors and motion are this project's own engine (./engine): a
// layered layout, an orthogonal connector router planned once per layout and
// routed every frame, and one animation clock for cards, connectors and camera.
// Camera input: d3-zoom. Screen-space parts (edge chips, notes) live in ./canvas.

import { cardLeanNames, toneNumber } from "./topicTone";
import { forwardRef, useCallback, useEffect, useId, useImperativeHandle, useLayoutEffect, useMemo, useRef, useState, type ReactNode, type RefObject } from "react";
import { select } from "d3-selection";
import { zoom as d3zoom, zoomIdentity, type ZoomBehavior, type ZoomTransform } from "d3-zoom";
import type { Stage } from "../api/types";
import { closure, type ArgEdge, type ArgGraph, type ArgNode } from "../model/graph";
import type { Trace } from "../app/router";
import { kindName, relationPhrase } from "./labels";
import { createPortal } from "react-dom";
import { graphRecordTitle, shortTitle as tileTitle } from "../compare/useAlignment";
import { hasLean } from "./levels";
import { walkStep, type WalkKey } from "./walk";
import { expandTo, lensArgument, neededExpansion, openBelow, pathFromGoal, reach, routeTo, scopedGraph, usesOf, visibleEdges, visibleSet, type ThroughEdge } from "./treeModel";
import { transitiveReduction } from "./engine/skeleton";
import { edgeKeyOf, layoutScope, recordOf, splitSharedLeaves } from "./engine/occurrences";
import { layoutBounds, layoutTree } from "./engine/layout";
import { arrowHead, polygonPath, roundedPath, route, type Plan, type Pt, type Routed } from "./engine/router";
import { graphWheel } from "./graphWheel";
import { clampView, ensureVisible, fitBounds, frameBox, revealBox, travelMs, zoomPath, type Bounds, type View, type Viewport } from "./engine/camera";
import { CAMERA_MS, MOVE_MS, easeMove, lerp } from "./engine/motion";
import { METRICS, METRICS_COMPACT, METRICS_DENSE, type EngineEdge, type Layout, type Rect, type Size } from "./engine/types";
import { CHIP_H, CHIP_W, COMPACT_FLOOR, DENSE_RAIL, DENSE_TITLE_SIZES, DENSE_H, DENSE_H_SECTION, DENSE_ROOT_H, DENSE_ROOT_W, DENSE_TILE, DENSE_W, KICKER_LINE, KICKER_MIN_TITLE, LEAN_BREAK, MAX_K, REF_PX, STEPS_FLOOR, STEPS_K, TILE, fitPlate, fitTitle, floorK, repFor, resultKicker, titlePieces, wrapLines, type MapMode, type MeasuredTitle, type Rep, type TitleKind } from "./canvas/representation";
import { planOverview, type OverviewPlan } from "./canvas/overviewFill";
import type { MapScene } from "./canvas/scene";
import type { LeanMark } from "../model/leanStatus";
import { leanFill, markWords } from "../model/leanStatus";
import { useReducedMotion } from "./canvas/useReducedMotion";
import { SIDES, beyond, chipAt, chipText, freeSpot, panToward, sameBeyond, screenRects, type Beyond, type Side } from "./canvas/chips";
import { traceTiming } from "./canvas/trace";
import { SimplifiedMap } from "./canvas/SimplifiedMap";
import "./tree.css";

export type { MapScene } from "./canvas/scene";
export type { MapMode } from "./canvas/representation";

export interface Insets {
  top: number;
  right: number;
  bottom: number;
  left: number;
}

/** The smallest size a title that does not fit at its map's size may take before it is cut. */
const OVERFLOW_MIN = 9;

/** The overview's tiles sit close: the room goes to the tiles and their words. */
const OVERVIEW_METRICS = { ...METRICS_DENSE, sepCard: 10, sepDummy: 5 };

export interface MapViewHandle {
  fitAll(animate?: boolean): void;
  /** Fit the current drawing inside the visible canvas. */
  fit(animate?: boolean): void;
  /** Move the camera by screen pixels, stopping where the drawing would leave the canvas. */
  panBy(dx: number, dy: number): void;
  /** Frame these records as large as they fit, never below the readable scale; `dur` sets the glide. */
  fitNodes(ids: Iterable<string>, animate?: boolean, dur?: number): void;
  zoomBy(factor: number): void;
  focusNode(id: string): void;
  expandAll(): void;
  collapseAll(): void;
  getScene(): MapScene;
  /** Apply a remembered scene at once, before any automatic framing. */
  restoreScene(scene: MapScene): void;
  /** Commit the unfolding that shows these records, then frame them. */
  revealIds(ids: readonly string[]): void;
  /** Move keyboard focus to a drawn card; false when it is not drawn. */
  focusCard(id: string): boolean;
  /**
   * Draw these records and frame them. With `exclusive`, the unfolding becomes
   * exactly the branches needed to draw them from the goal (everything else
   * folds) in one synchronised move; otherwise their routes are added to what
   * is open. False when the goal's argument draws none of them.
   */
  focusIds(ids: readonly string[], options?: { exclusive?: boolean }): boolean;
  /** The record an arrow key moves the selection to; null when there is none. Opens a folded result to reach its first input. */
  walk(key: WalkKey): string | null;
  /** Open or close one record's inputs. */
  toggleInputs(id: string): void;
  /** Draw everything below one record, holding that record still. */
  openBelow(id: string): void;
}

export interface TreeProps {
  graph: ArgGraph;
  /** The result at the top. Defaults to the first part's goal (the main theorem). */
  goal?: string;
  /** Accepted for compatibility with the earlier map view; ignored. */
  layout?: unknown;
  region?: string;
  onRegion?(id: string | null): void;
  selected?: string;
  trace?: Trace;
  lens?: Stage;
  /**
   * In the side pane (compact): the records of the passage being read; the
   * tree opens the route to them. On the map page: a transient preview, as
   * `previewIds` (kept until every caller passes previewIds).
   */
  echo?: ReadonlySet<string> | null;
  /** Records lit from elsewhere (a passage or ribbon under the pointer). Tints only; never unfolds or moves. */
  previewIds?: ReadonlySet<string> | null;
  insets: Insets;
  intro?: boolean;
  compact?: boolean;
  /** "steps" reads at k = 1; "overview" fits the whole goal. Uncontrolled when omitted. */
  mode?: MapMode;
  onModeChange?(mode: MapMode): void;
  /** After layout and camera settle (including the end of a pan or zoom). */
  onSceneSettled?(scene: MapScene): void;
  /** The body of the goal's plate: the theorem as a paper states it, and its checks. */
  rootContent?: ReactNode;
  /** The theorem's first sentence, shown under the plate's title in compact form when the tile has room. */
  rootExcerpt?: ReactNode;
  /** The words over the root's title; "Main result" unless the drawing is of something else. */
  rootKicker?: string;
  onSelect(id: string | null): void;
  onTrace(id: string): void;
  onHover?(id: string | null): void;
  /** The selected edge, as an ArgEdge.key (`${from}→${to}→${kind}`). */
  selectedEdge?: string;
  onEdgeSelect?(key: string | null): void;
  /** A per-account view: when set, the tree only shows records in this set (the root always). */
  within?: ReadonlySet<string>;
  /**
   * Records linked to the passage being read: an amber outline (distinct from
   * the selection), with the lines and assumption tags between them lit in
   * their type colours. Never unfolds or moves anything by itself.
   */
  litIds?: ReadonlySet<string> | null;
  /** Records the paper beside the map discusses; every other record is drawn faded (is-elsewhere). */
  coverage?: ReadonlySet<string> | null;
  /** The dense layout's tile width, for a narrower canvas that should hold the whole argument. */
  tileWidth?: number;
  /** The dense layout's tile height, for names that need a third line. */
  tileHeight?: number;
  /**
   * Fill the canvas: the overview's tiles are sized so that, at the scale it opens at, the drawing
   * spans the canvas and every tile shows its whole title at one shared size (canvas/overviewFill.ts).
   * "gaps" keeps the tiles' size and only opens the gaps between rows.
   */
  fill?: boolean | "gaps";
  /**
   * A record's topic colour (any CSS colour). Dense tiles carry it as an edge; where a fill map is
   * too crowded to hold a title's first word, the tile becomes a chip of that colour, read on hover.
   */
  toneOf?(id: string): string | undefined;
  /** A record's topic name, shown above a card while the pointer is on it. */
  topicOf?(id: string): string | undefined;
  /** Remember unfolded branches for the session (default). Off for a map that follows something else. */
  persist?: boolean;
  /** The reader moved the map themselves: a pan, a zoom, an unfold or an edge chip. */
  onUserMove?(): void;
  /** An arrow key moved the selection from a focused card; defaults to onSelect. */
  onWalk?(id: string): void;
  /** With a paper lens on, the section where that paper first discusses each record. */
  sectionOf?: ReadonlyMap<string, string> | null;
  /** Where the list of links the map leaves out goes; without it the list is not shown. */
  notesHost?: HTMLElement | null;
  /** A quiet line in a free corner of the canvas: the full title of a shortened tile, or the relation under the pointer. */
  captionRef?: RefObject<HTMLElement | null>;
  /**
   * What the Lean holds of a record: the card's shape and its soft fill, green when it is in
   * Lean, much paler for a part. Without it, cards are drawn as they always were.
   */
  statusOf?(id: string, node: ArgNode): LeanMark | null;
  /** Tile titles keep one size in the drawing, so they zoom with it and are never cut. */
  worldText?: boolean;
  /** Let the camera go below the scale where every tile holds its whole title; a title then shortens, and the caption has it whole. */
  minScale?: number;
  /** Off, a record many results use stays one card with a line from each, as a dependency graph draws it. */
  copyLeaves?: boolean;
}

const STORE = "lx-tree-expanded:";

/** Leaving cards and lines are gone this soon into a move, before they can cross another card. */
const EXIT_MS = 120;
/** Arriving cards fade in at their final places over the move's last part (from this fraction on). */
const ARRIVE_AT = 0.55;
/** World widths. Narrow enough that a goal's first row usually reads at k = 1 on a laptop. */
function widthOf(node: ArgNode, isRoot: boolean, compact: boolean, rootW: number): number {
  if (isRoot) return compact ? 260 : rootW;
  if (compact) return 184;
  if (node.kind === "declaration") return 196;
  return 176;
}

/** Layout ids of each record, per layout. */
const lidCache = new WeakMap<Layout, Map<string, string[]>>();
function lidsOf(l: Layout, record: string): string[] {
  let m = lidCache.get(l);
  if (!m) {
    m = new Map();
    for (const lid of l.boxes.keys()) {
      const r = recordOf(lid);
      if (!m.has(r)) m.set(r, []);
      m.get(r)!.push(lid);
    }
    lidCache.set(l, m);
  }
  return m.get(record) ?? [];
}

function guessHeight(node: ArgNode, isRoot: boolean, compact: boolean): number {
  if (isRoot) return compact ? 76 : 200;
  if (compact) return 62;
  return node.kind === "declaration" ? 112 : 124;
}

/**
 * How much a dense layout drawn to fill a canvas should grow: the room its uniform fit leaves
 * empty, in world units. A wide map grows its tiles' height (up to three title lines on screen)
 * and its row gaps; a tall map grows its tiles' width. Null when there is nothing worth filling.
 */
const DENSE_ZOOM_FLOOR = 0.06;

export function fillRoom(l: Layout, vp: { width: number; height: number } | null, gapsOnly = false, readableLabels = false): { dw: number; dh: number; gap: number } | null {
  if (!vp || vp.width < 200 || vp.height < 150 || l.boxes.size < 3) return null;
  const pad = 16;
  const b = layoutBounds(l);
  const W = b.x1 - b.x0 + 2 * pad;
  const H = b.y1 - b.y0 + 2 * pad;
  const kx = vp.width / W;
  const ky = vp.height / H;
  const rows = Math.max(1, l.rowHeight.filter((h) => h > 0).length);
  const tiles = [...l.boxes.entries()].filter(([id]) => id !== l.root).map(([, r]) => r);
  if (!tiles.length) return null;
  const tileH = Math.min(...tiles.map((r) => r.h));
  if (kx < ky) {
    const k = Math.min(kx, 1);
    const spare = vp.height / k - H;
    if (spare < 8) return null;
    // Spend spare height on a third complete title line before opening the row gaps.
    const want = (readableLabels ? 3 * 13 * 1.22 + 12 : 2 * 15 * 1.25 + 12) / k;
    const forCards = readableLabels ? spare : spare * 0.55;
    const dh = gapsOnly ? 0 : Math.max(0, Math.min(want - tileH, forCards / rows));
    const gap = Math.max(0, Math.min((spare - dh * rows) / Math.max(1, rows - 1), (gapsOnly ? 6 : 3) * (tileH + dh)));
    return dh < 1 && gap < 1 ? null : { dw: 0, dh, gap: gap * 0.92 };
  }
  if (gapsOnly) return null;
  const k = Math.min(ky, 1);
  const spareW = vp.width / k - W;
  if (spareW < 8) return null;
  // The widest row of cards sets the width; routing lanes between them do not grow.
  const cols = Math.max(1, ...l.layers.map((layer) => layer.filter((id) => l.boxes.has(id)).length));
  const dw = Math.max(0, Math.min(180, (spareW * 0.9) / cols));
  return dw < 1 ? null : { dw, dh: 0, gap: 0 };
}

function hashSet(set: ReadonlySet<string>): string {
  let h = 0;
  for (const id of [...set].sort()) for (let i = 0; i < id.length; i++) h = (Math.imul(h, 31) + id.charCodeAt(i)) | 0;
  return (h >>> 0).toString(36);
}

interface CardState {
  rect: Rect;
  op: number;
  sc: number;
}

interface Motion {
  start: number;
  dur: number;
  from: Map<string, CardState>;
  to: Map<string, CardState>;
  dummyFrom: Map<string, number>;
  entering: Set<string>;
  /** The lines reached their last position; a camera still moving does not route them again. */
  routed?: boolean;
  /** The camera's leg: its own start and length on the same clock, so a relayout never cuts it short. */
  view?: CameraLeg;
}

interface CameraLeg {
  from: View;
  to: View;
  start: number;
  dur: number;
  at(t: number): View;
}

interface Built {
  layout: Layout;
  plan: Plan;
  routed: Routed;
  paintedBounds: Bounds;
  /** Drawn edges between layout ids (records, or occurrences of shared leaves); keys are drawn keys. */
  skeleton: EngineEdge[];
  /** Records drawn as several occurrences, with their number of drawn consumers. */
  shared: Map<string, number>;
  implied: Set<string>;
  provisional: boolean;
  pin: string | null;
  /** The overview's tiles as sized to the canvas, when it fills one. */
  overview?: OverviewPlan | null;
}

/** The bounds of the painted cards, wires and arrowheads in world coordinates. */
function drawingBounds(layout: Layout, routed: Routed): Bounds {
  const bounds = { x0: Infinity, y0: Infinity, x1: -Infinity, y1: -Infinity };
  const include = ({ x, y }: Pt) => {
    bounds.x0 = Math.min(bounds.x0, x);
    bounds.y0 = Math.min(bounds.y0, y);
    bounds.x1 = Math.max(bounds.x1, x);
    bounds.y1 = Math.max(bounds.y1, y);
  };
  for (const box of layout.boxes.values()) {
    include(box);
    include({ x: box.x + box.w, y: box.y + box.h });
  }
  for (const edge of routed.edges.values()) edge.points.forEach(include);
  for (const bus of routed.buses.values()) {
    bus.stem.forEach(include);
    bus.head.forEach(include);
  }
  for (const head of routed.heads.values()) head.forEach(include);
  return bounds;
}

export const ArgumentTree = forwardRef<MapViewHandle, TreeProps>(function ArgumentTree(props, ref) {
  const { graph: fullGraph, selected, trace, lens, echo, insets, intro, compact = false, rootContent, rootExcerpt, onSelect, onTrace, onHover, selectedEdge, onEdgeSelect, within } = props;
  const goal = props.goal && fullGraph.nodes.has(props.goal) ? props.goal : (fullGraph.regions[0]?.goal ?? fullGraph.goals[0]);
  // Through a paper's lens, the records it leaves out are closed up (lensArgument).
  const graph = useMemo(() => {
    const scoped = scopedGraph(fullGraph, goal);
    return within && !compact ? lensArgument(scoped, goal, within) : scoped;
  }, [fullGraph, goal, within, compact]);
  const goalRef = useRef(goal);
  goalRef.current = goal;
  const uid = useId().replace(/[^a-zA-Z0-9_-]/g, "");
  const wrapRef = useRef<HTMLDivElement>(null);
  const worldRef = useRef<HTMLDivElement>(null);
  const zoomRef = useRef<ZoomBehavior<HTMLDivElement, unknown> | null>(null);
  const viewRef = useRef<View>({ x: 0, y: 0, k: 1 });
  const sizeRef = useRef({ width: 1, height: 1 });
  const insetsRef = useRef(insets);
  insetsRef.current = insets;
  const [ready, setReady] = useState(false);
  const readyRef = useRef(false);
  readyRef.current = ready;
  // The plate narrows on a small screen so it reads whole at k = 1.
  const [paneW, setPaneW] = useState(0);
  const [paneH, setPaneH] = useState(0);
  /** Bumped when the web fonts arrive, so a canvas-filling overview is sized with their widths. */
  const [fontEpoch, setFontEpoch] = useState(0);
  useEffect(() => {
    const fonts = typeof document !== "undefined" ? (document as Document & { fonts?: FontFaceSet }).fonts : undefined;
    if (!fonts?.ready) return;
    let alive = true;
    void fonts.ready.then(() => {
      if (!alive) return;
      labelWidths.clear();
      setFontEpoch((n) => n + 1);
    });
    return () => {
      alive = false;
    };
  }, []);
  const rootW = paneW > 0 && paneW < 760 ? Math.max(300, Math.min(720, Math.floor(paneW - 32))) : 720;
  const [hover, setHover] = useState<string | null>(null);
  const [focusId, setFocusId] = useState<string | null>(null);
  const [moving, setMoving] = useState(false);
  const [hoverEdge, setHoverEdge] = useState<string | null>(null);
  const reduced = useReducedMotion();
  const reducedRef = useRef(reduced);
  reducedRef.current = reduced;
  const repRef = useRef<Rep>("card");
  const onSettledRef = useRef(props.onSceneSettled);
  onSettledRef.current = props.onSceneSettled;
  const captionRefRef = useRef(props.captionRef);
  captionRefRef.current = props.captionRef;
  const minKRef = useRef(1);
  /** While the whole drawing is fitted, keep it fitted as the canvas or layout changes. */
  const fitActive = useRef(false);
  const worldTextRef = useRef(props.worldText);
  worldTextRef.current = props.worldText;
  const compactRef = useRef(compact);
  compactRef.current = compact;
  const onUserMoveRef = useRef(props.onUserMove);
  onUserMoveRef.current = props.onUserMove;
  const persist = props.persist ?? true;
  const litIds = props.litIds && props.litIds.size ? props.litIds : null;

  // ---- Mode -------------------------------------------------------------------------

  const [modeState, setModeState] = useState<MapMode>("steps");
  const mode: MapMode = compact ? "steps" : (props.mode ?? modeState);
  const modeRef = useRef(mode);
  modeRef.current = mode;
  /** Overview: the whole argument as tiles, at every scale. */
  const dense = !compact && mode === "overview";
  const denseRef = useRef(dense);
  denseRef.current = dense;
  const metrics = compact ? METRICS_COMPACT : dense ? OVERVIEW_METRICS : METRICS;
  const fillOn = dense && !!props.fill;
  const fillRef = useRef(fillOn);
  fillRef.current = fillOn;
  const onModeChangeRef = useRef(props.onModeChange);
  onModeChangeRef.current = props.onModeChange;
  const controlled = props.mode !== undefined;
  const requestMode = useCallback(
    (m: MapMode) => {
      if (!controlled) setModeState(m);
      onModeChangeRef.current?.(m);
    },
    [controlled],
  );

  // On the map page, the echo channel is a transient preview; in the side pane it is the passage.
  const preview = compact ? null : (props.previewIds ?? echo ?? null);

  // ---- What is unfolded -------------------------------------------------------------

  // A paper's lens keeps what is unfolded: its records leave and close up, and nothing else changes.
  const storeKey = STORE + goal + (within && compact ? `|${hashSet(within)}` : "");
  const derived = !!(compact && within && echo && echo.size);
  const readStore = (key: string) => {
    if (!persist) return new Set<string>();
    try {
      const raw = sessionStorage.getItem(key);
      if (raw) return new Set(JSON.parse(raw) as string[]);
    } catch {
      /* storage unavailable */
    }
    return new Set<string>();
  };
  const [expandedState, setExpanded] = useState<Set<string>>(() => readStore(storeKey));
  const keyRef = useRef(storeKey);
  useEffect(() => {
    if (keyRef.current === storeKey) return;
    keyRef.current = storeKey;
    setExpanded(readStore(storeKey));
  }, [storeKey]);
  useEffect(() => {
    if (derived || !persist) return;
    try {
      sessionStorage.setItem(storeKey, JSON.stringify([...expandedState]));
    } catch {
      /* storage unavailable */
    }
  }, [expandedState, storeKey, derived, persist]);

  // In a passage view (side pane), the route to the passage's records is open; their
  // own uses stay folded. Toggles there flip that default until the passage changes.
  const [flips, setFlips] = useState<{ echo: ReadonlySet<string> | null | undefined; ids: Set<string> }>({ echo, ids: new Set() });
  const routeSet = useMemo(() => (derived ? routeTo(graph, goal, echo!, within) : null), [derived, graph, goal, echo, within]);
  const expanded = useMemo(() => {
    if (!derived || !routeSet) return expandedState;
    const open = new Set<string>();
    for (const id of routeSet) if (id !== goal && usesOf(graph, id, within).some((e) => routeSet.has(e.to))) open.add(id);
    if (flips.echo === echo) for (const id of flips.ids) open.has(id) ? open.delete(id) : open.add(id);
    return open;
  }, [derived, routeSet, expandedState, graph, goal, within, flips, echo]);

  const goalReach = useMemo(() => reach(graph, goal, within), [graph, goal, within]);
  /** What a card unfolds: its recorded supports and Lean correspondences. */
  const inputsOf = (id: string) => usesOf(graph, id, within).filter((e) => e.kind !== "assumes");
  /** Its explicit assumptions, drawn on the card as premise tags. */
  const tagsOf = (id: string) => usesOf(graph, id, within).filter((e) => e.kind === "assumes");

  const traced = useMemo(() => {
    if (!selected || !trace || !graph.nodes.has(selected)) return null;
    const all = closure(fullGraph, selected, trace === "rests" ? "prerequisites" : "consumers");
    return new Set([...all].filter((id) => goalReach.has(id)));
  }, [fullGraph, graph, selected, trace, goalReach]);

  const edgeObj = useMemo(() => (selectedEdge ? fullGraph.edges.find((e) => e.key === selectedEdge) ?? null : null), [fullGraph, selectedEdge]);

  // Whatever is selected or traced is unfolded into view: a deliberate act. A preview never is.
  useEffect(() => {
    if (derived) return;
    const targets = new Set<string>();
    if (selected && goalReach.has(selected)) targets.add(selected);
    if (traced) traced.forEach((id) => targets.add(id));
    if (edgeObj) [edgeObj.from, edgeObj.to].forEach((id) => goalReach.has(id) && targets.add(id));
    if (!targets.size) return;
    setExpanded((prev) => {
      const next = new Set(prev);
      let changed = expandTo(graph, goal, targets, next, within);
      if (edgeObj && goalReach.has(edgeObj.from) && edgeObj.from !== goal && !next.has(edgeObj.from)) {
        next.add(edgeObj.from);
        changed = true;
      }
      if (traced && trace === "rests") {
        for (const id of traced) {
          if (id !== goal && usesOf(graph, id, within).length && !next.has(id)) {
            next.add(id);
            changed = true;
          }
        }
      }
      return changed ? next : prev;
    });
  }, [derived, selected, traced, trace, edgeObj, graph, goal, goalReach, within]);

  // Overview draws everything without touching what is unfolded, so Steps comes back as it was.
  const allOpen = useMemo(() => new Set([...goalReach].filter((id) => id !== goal && usesOf(graph, id, within).length)), [goalReach, goal, graph, within]);
  const drawnOpen = dense ? allOpen : expanded;
  const visible = useMemo(() => visibleSet(graph, goal, drawnOpen, within), [graph, goal, drawnOpen, within]);
  const shownEdges = useMemo(() => visibleEdges(graph, goal, visible, drawnOpen, within), [graph, goal, visible, drawnOpen, within]);
  const skel = useMemo(() => transitiveReduction(visible, shownEdges), [visible, shownEdges]);

  // ---- Sizes and layout -------------------------------------------------------------

  const [heights, setHeights] = useState<Map<string, number>>(() => new Map());
  const committed = useRef<Built | null>(null);
  const committedGoal = useRef<string | null>(null);
  const pinRef = useRef<string | null>(null);
  /** The last Steps layout, which Overview leaves alone and Steps comes back to. */
  const lastSteps = useRef<Layout | null>(null);
  /** The next layout keeps the cards' order: showing all, collapsing, or a change of lens. */
  const keepOrder = useRef(false);
  /** Collapse rebuilds from the layout from before "Show all branches". */
  const orderHome = useRef<Layout | null>(null);
  const lastWithin = useRef(within);

  const built: Built = useMemo(() => {
    const prev = committedGoal.current === `${goal}|${compact}` ? committed.current : null;
    let provisional = false;
    // Assumptions are premise tags on their consumers, not nodes; a shared record
    // with nothing drawn below it is drawn under each of its consumers (a clone).
    const scope = layoutScope(goal, visible, skel.edges, (id) => graph.nodes.get(id)?.kind === "assumption");
    const split = props.copyLeaves === false ? { nodes: scope.nodes, edges: scope.edges, shared: new Map<string, number>() } : splitSharedLeaves(goal, scope.nodes, scope.edges);
    // Every overview tile has one size; the main result's plate is wider and a little taller.
    let tile: Size = { w: props.tileWidth ?? DENSE_W, h: props.tileHeight ?? (lens ? DENSE_H_SECTION : DENSE_H) };
    let plate: Size | null = null;
    /** A fitted overview's tile size for each rank, and each tile's rank. */
    let rankSize: Map<number, Size> | null = null;
    let rankOf: ReadonlyMap<string, number> | null = null;
    const size = (lid: string): Size => {
      const id = recordOf(lid);
      const node = graph.nodes.get(id) ?? fullGraph.nodes.get(id)!;
      const isRoot = lid === goal;
      if (dense) return isRoot ? plate ?? { w: DENSE_ROOT_W, h: props.tileHeight ? props.tileHeight + 30 : DENSE_ROOT_H } : rankSize?.get(rankOf?.get(lid) ?? -1) ?? tile;
      const h = heights.get(lid);
      if (h === undefined) provisional = true;
      if (lid !== id) return { w: compact ? 184 : 176, h: h ?? (compact ? 54 : 96) };
      return { w: widthOf(node, isRoot, compact, rootW), h: h ?? guessHeight(node, isRoot, compact) };
    };
    const nodeSet = new Set(split.nodes);
    // Overview's order is its own, the same on every visit; Steps comes back to the order it had.
    const sameForm = prev?.layout.metrics === metrics;
    let prevLayout = orderHome.current ?? (sameForm ? prev!.layout : dense ? null : lastSteps.current);
    const hold = !!prevLayout && (keepOrder.current || !sameForm || within !== lastWithin.current);
    let pin = pinRef.current;
    if (pin && !nodeSet.has(pin)) {
      // An occurrence opened: the record becomes one card where that occurrence was.
      const r = recordOf(pin);
      if (nodeSet.has(r) && prevLayout?.boxes.has(pin)) {
        prevLayout = { ...prevLayout, boxes: new Map(prevLayout.boxes).set(r, prevLayout.boxes.get(pin)!) };
        pin = r;
      } else pin = null;
    }
    const canvas = fillOn ? { width: paneW - insets.left - insets.right, height: paneH - insets.top - insets.bottom } : null;
    const fitted = !!canvas && props.fill !== "gaps" && canvas.width >= 200 && canvas.height >= 150 && typeof document !== "undefined";
    // A fitted overview keeps its ranks as the argument has them; its tiles take the canvas's shape instead.
    const run = (sz: (lid: string) => Size, m: typeof metrics) =>
      layoutTree({ root: goal, nodes: split.nodes, edges: split.edges, size: sz, metrics: m, balanceOverview: dense && !fitted, prev: prevLayout, pin, keepOrder: hold });
    let { layout, plan } = run(size, metrics);
    let overview: OverviewPlan | null = null;
    const cards = [...layout.boxes.keys()].filter((lid) => lid !== goal);
    if (canvas && fitted && cards.length) {
      // Tiles sized to the canvas: two trial layouts say how the drawing's width follows the tiles'
      // width, the titles say how tall each rank's tiles must be, and what height is left opens the gaps.
      const pad = 8;
      const span = (l: Layout) => {
        const b = layoutBounds(l);
        return { W: b.x1 - b.x0 + 2 * pad, H: b.y1 - b.y0 + 2 * pad };
      };
      const w0 = tile.w;
      const h0 = tile.h;
      const rootH0 = size(goal).h;
      const first = span(layout);
      const ranksOf = layout.rank;
      tile = { w: Math.round(w0 * 1.5), h: h0 };
      const wider = span(run(size, metrics).layout);
      tile = { w: w0, h: h0 };
      const byRank = new Map<number, string[]>();
      for (const lid of cards) {
        const r = ranksOf.get(lid) ?? 1;
        byRank.set(r, [...(byRank.get(r) ?? []), lid]);
      }
      const order = [...byRank.keys()].sort((a, b) => a - b);
      const ranks = order.map((r) => {
        const texts = byRank.get(r)!.map((lid) => cardTileText(recordOf(lid), graph.nodes.get(recordOf(lid)) ?? fullGraph.nodes.get(recordOf(lid))!));
        return { tiles: texts.length, titles: texts.map((t) => measureLabel(t.tile, t.lean ? "lean" : "card")), kicker: texts.some((t) => !!t.kicker) };
      });
      const spanIn = { w0, h0, rootH0, W0: first.W, H0: first.H, slopeW: (wider.W - first.W) / Math.max(1, Math.round(w0 * 1.5) - w0), sepX: metrics.sepCard, ranks };
      const titlesOf = new Map(order.map((r, i) => [r, ranks[i]]));
      // Lay out one widening of the sparse ranks, and count the titles it shows whole at the scale it
      // will actually open at (the camera fits the aligned drawing, which may be wider than planned).
      const attempt = (stretch: number, widthScale = 1) => {
        const o = planOverview(spanIn, canvas, DENSE_TILE, DENSE_RAIL, widthScale, stretch);
        const sizes = new Map(order.map((r, i) => [r, { w: Math.round(o.widths[i]), h: Math.round(o.heights[i]) }]));
        rankOf = ranksOf;
        rankSize = sizes;
        plate = { w: Math.round(o.rootW), h: Math.round(o.rootH) };
        const result = run(size, { ...metrics, gapMin: metrics.gapMin + o.gap });
        const b = span(result.layout);
        const k = Math.min(1.15, canvas.width / b.W, canvas.height / b.H);
        const table = DENSE_TITLE_SIZES.card;
        let whole = 0;
        let shared = 0;
        for (const [r, tile] of sizes) {
          const rank = titlesOf.get(r)!;
          const line = tile.w * k - 2 * DENSE_TILE.border - 2 * DENSE_TILE.padX - DENSE_RAIL;
          const room = tile.h * k - 2 * DENSE_TILE.border - DENSE_TILE.padTop - DENSE_TILE.padBottom - (o.kickers && rank.kicker ? KICKER_LINE : 0);
          for (const t of rank.titles) {
            const fits = (px: number) => wrapLines(t, px, line) * px * table.lineH <= room + 0.5;
            if (fits(o.size)) shared++;
            if (fits(o.size) || fits(OVERFLOW_MIN)) whole++;
          }
        }
        return { o, sizes, plate: plate!, result, whole, shared, widthFit: canvas.width / b.W };
      };
      // A large map tries only its plain layout: each attempt is a whole layout.
      const tries = cards.length > 120 ? [1] : [2.4, 1.6, 1.2, 1];
      let pick: ReturnType<typeof attempt> | null = null;
      for (const stretch of tries) {
        const a = attempt(stretch);
        if (!pick || a.whole > pick.whole || (a.whole === pick.whole && a.shared > pick.shared)) pick = a;
        if (a.whole === cards.length && a.shared === cards.length) break;
      }
      // Alignment can make a narrow pane fit at a lower scale than planned. Give the widest
      // rank less width so fitting the drawing can preserve the height set aside for its words.
      if (pick && cards.length <= 120 && pick.whole < cards.length && pick.widthFit < pick.o.k) {
        const narrower = attempt(1, pick.widthFit / pick.o.k);
        if (narrower.whole > pick.whole || (narrower.whole === pick.whole && narrower.shared > pick.shared)) pick = narrower;
      }
      overview = pick!.o;
      rankSize = pick!.sizes;
      plate = pick!.plate;
      ({ layout, plan } = pick!.result);
    }
    const room = !overview && canvas && props.fill === "gaps" && !layout.balanced ? fillRoom(layout, canvas, true) : null;
    if (room) {
      const grown = (lid: string): Size => {
        const s0 = size(lid);
        return lid === goal ? { w: s0.w, h: s0.h + room.dh } : { w: s0.w + room.dw, h: s0.h + room.dh };
      };
      ({ layout, plan } = run(grown, { ...metrics, gapMin: metrics.gapMin + room.gap }));
    }
    const routed = route(plan, { boxes: layout.boxes, dummyX: (key) => layout.dummies.get(key)!.x });
    return { layout, plan, routed, paintedBounds: drawingBounds(layout, routed), skeleton: split.edges, shared: split.shared, implied: skel.implied, provisional, pin, overview };
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [graph, goal, visible, skel, heights, compact, metrics, rootW, dense, lens, fillOn, fillOn ? paneW : 0, fillOn ? paneH : 0, insets, fontEpoch]);
  const layout = built.layout;
  /**
   * Each drawn card's topic colour: its own, or, for a step the paper never names (a Lean helper),
   * the colour of the nearest step above it that has one, so every card shows the topic it serves.
   */
  const toneOfCard = useMemo(() => {
    const out = new Map<string, { tone: string; own: boolean; topic?: string }>();
    const of = props.toneOf;
    if (!of) return out;
    const parents = new Map<string, string[]>();
    for (const e of built.skeleton) parents.set(e.to, [...(parents.get(e.to) ?? []), e.from]);
    for (const layer of layout.layers)
      for (const lid of layer) {
        if (!layout.boxes.has(lid)) continue;
        const own = of(recordOf(lid));
        if (own) {
          out.set(lid, { tone: own, own: true, topic: props.topicOf?.(recordOf(lid)) });
          continue;
        }
        const from = (parents.get(lid) ?? []).map((p) => out.get(p)).find(Boolean);
        if (from) out.set(lid, { tone: from.tone, own: false, topic: from.topic });
      }
    return out;
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [layout, built.skeleton, props.toneOf, props.topicOf]);
  const [cardTip, setCardTip] = useState<{ lid: string; x: number; y: number; width: number; below: boolean; title: string; label?: string; topic?: string; tone?: string; names: readonly string[] } | null>(null);
  const cardTipRef = useRef(cardTip);
  cardTipRef.current = cardTip;
  const showCardTip = (lid: string, el: HTMLElement) => {
    const wrap = wrapRef.current;
    const id = recordOf(lid);
    const node = fullGraph.nodes.get(id);
    if (!wrap || !node) return;
    const t = toneOfCard.get(lid);
    const title = graphRecordTitle(id) ?? tileTitle(id, node.label);
    const label = node.kind !== "declaration" ? node.label.split(":", 1)[0] : undefined;
    const r = el.getBoundingClientRect();
    const w = wrap.getBoundingClientRect();
    const width = Math.max(0, Math.min(420, w.width - 16));
    const x = Math.max(width / 2 + 8, Math.min(w.width - width / 2 - 8, r.left - w.left + r.width / 2));
    const below = r.top - w.top < Math.min(135, w.height / 2);
    setCardTip({ lid, x, y: (below ? r.bottom : r.top) - w.top, width, below, title,
      label: label === title ? undefined : label, topic: t?.topic && (t.own ? t.topic : `Serves: ${t.topic}`),
      tone: t?.tone, names: cardLeanNames(fullGraph, id) });
  };
  /** For each assumption, the drawn cards that carry it as a tag. */
  const tagHolders = useMemo(() => {
    const m = new Map<string, string[]>();
    for (const lid of layout.boxes.keys())
      for (const e of usesOf(graph, recordOf(lid), within))
        if (e.kind === "assumes") {
          if (!m.has(e.to)) m.set(e.to, []);
          m.get(e.to)!.push(lid);
        }
    return m;
  }, [layout, graph, within]);

  // Cards that left: kept mounted while they move into their parent and fade.
  const renderedRef = useRef<Set<string>>(new Set());
  const exiting = useMemo(() => {
    const out = new Set<string>();
    for (const id of renderedRef.current) if (!layout.boxes.has(id) && graph.nodes.has(recordOf(id))) out.add(id);
    return out;
  }, [layout, graph]);
  const [exitCleared, setExitCleared] = useState<Set<string> | null>(null);
  const exitShown = exitCleared === exiting ? new Set<string>() : exiting;

  // Edges that stop being drawn fade out; new ones fade in.
  const ghostsAndFresh = useMemo(() => {
    const prev = committed.current;
    const now = new Set(built.skeleton.map((e) => e.key));
    const ghosts: EngineEdge[] = [];
    const fresh = new Set<string>();
    if (prev && committedGoal.current === `${goal}|${compact}`) {
      const before = new Set(prev.skeleton.map((e) => e.key));
      for (const e of prev.skeleton) if (!now.has(e.key)) ghosts.push(e);
      for (const e of built.skeleton) if (!before.has(e.key)) fresh.add(e.key);
    }
    return { ghosts, fresh };
  }, [built, goal, compact]);

  // ---- Element registries (positions and paths are written per frame, not by React) ----

  const cardEls = useRef(new Map<string, HTMLElement>());
  const cardVersion = useRef(0);
  const pathEls = useRef(new Map<string, SVGPathElement>());
  const cardRefCache = useRef(new Map<string, (el: HTMLElement | null) => void>());
  const cardRef = (id: string) => {
    let fn = cardRefCache.current.get(id);
    if (!fn) {
      fn = (el: HTMLElement | null) => {
        if (el) cardEls.current.set(id, el);
        else cardEls.current.delete(id);
        // A card drawn again is a new element: its title size and text flags are written afresh.
        fitOf.current.delete(id);
        measured.current.delete(id);
        cardVersion.current++;
      };
      cardRefCache.current.set(id, fn);
    }
    return fn;
  };
  const refCache = useRef(new Map<string, (el: SVGPathElement | null) => void>());
  const pathRef = (key: string) => {
    let fn = refCache.current.get(key);
    if (!fn) {
      fn = (el: SVGPathElement | null) => {
        if (el) pathEls.current.set(key, el);
        else pathEls.current.delete(key);
      };
      refCache.current.set(key, fn);
    }
    return fn;
  };
  // ---- The clock -------------------------------------------------------------------

  const motion = useRef<Motion | null>(null);
  const shown = useRef(new Map<string, CardState>());
  const shownDummy = useRef(new Map<string, number>());
  const lastRouted = useRef<Routed | null>(null);
  const raf = useRef(0);
  const builtRef = useRef(built);
  builtRef.current = built;
  const ghostsRef = useRef(ghostsAndFresh);
  ghostsRef.current = ghostsAndFresh;
  const exitingRef = useRef(exiting);
  exitingRef.current = exiting;

  const applyView = useCallback((v: View, onAnimationFrame = false) => {
    const wrap = wrapRef.current;
    const zoom = zoomRef.current;
    if (!wrap || !zoom) return;
    // An automatic camera leg already runs on the paint clock. Keep its scale
    // compensation on that clock too, rather than queueing it one frame later.
    if (onAnimationFrame) paintScale(v.k);
    select(wrap).call(zoom.transform, zoomIdentity.translate(v.x, v.y).scale(v.k));
  }, []);

  /**
   * Tile form: each tile's title at the largest size that fits it whole (13px down to 11px on
   * screen), and the lines the tile holds at that size. The plate adds the theorem's first
   * sentence when it has room (data-statement). Words are measured once per card with a canvas
   * at a reference size and wrapped arithmetically, so nothing is laid out per frame; sizes and
   * flags are written only when they change.
   */
  const fitOf = useRef(new Map<string, string>());
  const measured = useRef(new Map<string, { label: string; kind: TitleKind; title: HTMLElement; t: MeasuredTitle; kicker: boolean }>());
  const lastLineInputs = useRef<{ layout: Layout; k: number; rep: Rep; statementH: number; cards: number } | null>(null);
  /** Tiles whose title is shorter than the full one: pointing at one shows it in the caption. */
  const shortened = useRef(new Set<string>());
  /** The plate's first sentence: its height on screen at STATEMENT_W wide, 0 until measured. */
  const statementH = useRef(0);
  const applyLines = useCallback(() => {
    if (worldTextRef.current) return;
    const k = viewRef.current.k;
    const rep = repRef.current;
    const layout = builtRef.current.layout;
    const dense = denseRef.current;
    const prev = lastLineInputs.current;
    // A representation render, the camera frame and the statement observer can
    // all request the same fit. Their arithmetic and DOM reads are shared until
    // an actual fitting input changes.
    if (prev?.layout === layout && prev.k === k && prev.rep === rep && prev.statementH === statementH.current && prev.cards === cardVersion.current) return;
    lastLineInputs.current = { layout, k, rep, statementH: statementH.current, cards: cardVersion.current };
    const boxes = layout.boxes;
    const tiles: { lid: string; el: HTMLElement; rect: Rect; m: { label: string; kind: TitleKind; title: HTMLElement; t: MeasuredTitle; kicker: boolean }; fitBox: typeof DENSE_TILE; section: number; kicker: boolean }[] = [];
    for (const [lid, el] of cardEls.current) {
      const rect = boxes.get(lid) ?? shown.current.get(lid)?.rect;
      if (!rect) continue;
      let m = measured.current.get(lid);
      const title = m?.title ?? el.querySelector<HTMLElement>(".card__ctitle");
      if (!title) continue;
      const kind: TitleKind = lid === goalRef.current ? "root" : title.classList.contains("lean") ? "lean" : "card";
      const label = title.textContent ?? "";
      if (!m || m.label !== label || m.kind !== kind) {
        m = { label, kind, title, t: measureTitle(title, label, kind), kicker: !!title.parentElement?.querySelector(".card__ckick") };
        measured.current.set(lid, m);
      }
      // A narrow dense tile gives its words the padding: 7px at reading width, down to 3px.
      const box = dense ? { ...DENSE_TILE, padX: Math.max(3, Math.min(DENSE_TILE.padX, Math.round(rect.w * k * 0.05))) } : TILE;
      if (dense) el.style.setProperty("--pad-x", `${box.padX}px`);
      // A coloured card's words start after its bar (tree.css), so they have that much less room.
      const fitBox = dense && el.hasAttribute("data-toned") ? { ...box, padX: box.padX + DENSE_RAIL / 2 } : box;
      const section = el.hasAttribute("data-section") ? 14 : 0;
      tiles.push({ lid, el, rect, m, fitBox, section, kicker: m.kicker });
    }
    // An overview's tiles share one title size: the largest at which every title fits whole, so the
    // map reads as one drawing. Printed names ("Lemma 1.3") sit above the titles while the titles can
    // stay at a reading size beside them. Too small to read at all, every tile is a colour chip.
    const table = DENSE_TITLE_SIZES.card;
    const cards = dense ? tiles.filter((t) => t.m.kind === "card") : [];
    const roomOf = (t: (typeof tiles)[number], reserve: number) => t.rect.h * k - 2 * t.fitBox.border - t.fitBox.padTop - t.fitBox.padBottom - t.section - (t.kicker ? reserve : 0);
    const widthOf = (t: (typeof tiles)[number]) => t.rect.w * k - 2 * t.fitBox.border - 2 * t.fitBox.padX;
    const shared = (reserve: number) => {
      for (const size of table.sizes) {
        if (cards.every((t) => wrapLines(t.m.t, size, widthOf(t)) <= Math.max(1, Math.floor((roomOf(t, reserve) + 0.5) / (size * table.lineH))))) return size;
      }
      return null;
    };
    const kickable = cards.some((t) => t.kicker);
    let kick = false;
    let size: number | null = null;
    if (kickable) {
      size = shared(KICKER_LINE);
      kick = size !== null && size >= KICKER_MIN_TITLE;
    }
    if (!kick) size = cards.length ? shared(0) : null;
    const smallest = table.sizes[table.sizes.length - 1];
    const unit = cards[0]?.rect;
    const chips = dense && !!unit && (unit.w * k < CHIP_W || unit.h * k < CHIP_H);
    wrapRef.current?.toggleAttribute("data-kickers", dense && kick && !chips);
    for (const { lid, el, rect, m, fitBox, section, kicker } of tiles) {
      const { kind, label, title, t } = m;
      const plate = kind === "root" && !denseRef.current ? fitPlate(t, rect.w, rect.h, k, statementH.current) : null;
      // A title that does not fit at the map's size takes a smaller one of its own before it is cut.
      const own = (size ?? smallest) > OVERFLOW_MIN ? table.sizes.filter((s) => s < (size ?? smallest)).concat([9.5, 9].filter((s) => s < smallest)) : [];
      const one = kind === "card" && dense ? { ...DENSE_TITLE_SIZES, card: { sizes: [size ?? smallest, ...own], lineH: table.lineH } } : dense ? DENSE_TITLE_SIZES : undefined;
      const reserve = section + (kick && kicker ? KICKER_LINE : 0);
      let fit = plate ?? fitTitle(t, rect.w, rect.h, k, kind, fitBox, reserve, one);
      // Cut at the map's own size rather than at the smallest one, when even that does not hold it.
      if (!plate && !fit.fits && kind === "card" && dense && own.length) fit = fitTitle(t, rect.w, rect.h, k, kind, fitBox, reserve, { ...DENSE_TITLE_SIZES, card: { sizes: [size ?? smallest], lineH: table.lineH } });
      const statement = plate?.statement ?? false;
      // Tiles that can hold words show their fitted title. At far overview scales the whole map
      // becomes topic chips, and each keeps its title and Lean names available on hover.
      if (dense && kind === "root") el.toggleAttribute("data-title-only", rect.h * k < 44);
      if (dense && kind !== "root") el.toggleAttribute("data-chip", chips);
      if (fit.short || label !== el.dataset.full) shortened.current.add(lid);
      else shortened.current.delete(lid);
      const key = `${fit.size}|${fit.lines}|${statement}|${fit.short ?? ""}`;
      if (fitOf.current.get(lid) === key) continue;
      fitOf.current.set(lid, key);
      el.style.setProperty("--title", `${fit.size}px`);
      el.style.setProperty("--lines", String(fit.lines));
      el.toggleAttribute("data-statement", statement);
      // A title that cannot fit is cut after a whole word (tree.css draws `data-short` in its place).
      if (fit.short) title.dataset.short = fit.short;
      else delete title.dataset.short;
    }
  }, []);
  // The plate's sentence keeps one size on screen, so its height on screen changes only with its
  // text (it arrives once the papers load) and its fonts; each change refits the plate.
  const statementObserver = useRef<ResizeObserver | null>(null);
  const statementRef = useCallback(
    (el: HTMLDivElement | null) => {
      statementObserver.current?.disconnect();
      statementObserver.current = null;
      if (!el) return;
      const observer = new ResizeObserver(() => {
        const h = el.offsetHeight * viewRef.current.k;
        if (Math.abs(h - statementH.current) < 1) return;
        statementH.current = h;
        applyLines();
      });
      observer.observe(el);
      statementObserver.current = observer;
    },
    [applyLines],
  );
  // Measurements made before the web fonts arrived are redone once they have.
  useEffect(() => {
    const fonts = (document as Document & { fonts?: FontFaceSet }).fonts;
    if (!fonts?.addEventListener) return;
    const redo = () => {
      measured.current.clear();
      fitOf.current.clear();
      lastLineInputs.current = null;
      applyLines();
    };
    fonts.addEventListener("loadingdone", redo);
    void fonts.ready?.then(redo);
    return () => fonts.removeEventListener("loadingdone", redo);
  }, [applyLines]);

  // Camera input can arrive several times per frame. The world transform stays
  // synchronous for d3's picking/gesture coordinates; screen-space controls and
  // title fitting consume only the latest view once per frame.
  const chips = useRef<ChipState>(emptyChips());
  const controlsRef = useRef<{ update(chips: ChipState): void }>(null);
  const notesRef = useRef<HTMLDivElement>(null);
  const chipsRaf = useRef(0);
  const refitOnFrame = useRef(false);
  const paintedScale = useRef(1);
  const chipsEnabled = useRef(false);
  chipsEnabled.current = !compact && mode === "steps";
  function paintScale(k: number) {
    const wrap = wrapRef.current;
    if (!wrap || paintedScale.current === k) return;
    wrap.style.setProperty("--k", String(k));
    paintedScale.current = k;
  }
  const refreshChips = useCallback(() => {
    if (chipsRaf.current) return;
    chipsRaf.current = requestAnimationFrame(() => {
      chipsRaf.current = 0;
      const v = viewRef.current;
      // --k is inherited by the whole drawing. Updating it per input event
      // makes the next wheel event's viewport read flush style/layout again,
      // even when both events precede the same paint. Publish only that paint's
      // final scale; gesture coordinates and the world transform stay immediate.
      paintScale(v.k);
      if (refitOnFrame.current) {
        refitOnFrame.current = false;
        applyLines();
      }
      const boxes = builtRef.current.layout.boxes;
      const vp = viewport();
      const showChips = chipsEnabled.current;
      // Hidden chips have no positions or counts to publish. The note still
      // avoids cards, but never needs the connector obstacles used by chips.
      if (!showChips && !notesRef.current) return;
      const ids = showChips ? beyond(boxes, v, vp) : emptyChips().ids;
      // Screen-space controls never sit over a card: each slides along its edge to a free place, or hides.
      const rects = screenRects(boxes.values(), v);
      const { insets } = vp;
      // The notes sit at the bottom-left; when cards fill the bottom edge they move along it, else to the top edge.
      const ne = notesRef.current;
      let notes: { x: number; top: boolean } | null = null;
      if (ne) {
        const w = ne.offsetWidth;
        const h = ne.offsetHeight;
        const bottom = freeSpot("x", vp.height - insets.bottom - h, insets.left + w / 2, w, h, insets.left, vp.width - insets.right, rects, 24);
        const top = bottom === null ? freeSpot("x", insets.top, insets.left + w / 2, w, h, insets.left, vp.width - insets.right, rects, 24) : null;
        notes = bottom !== null ? { x: bottom - w / 2, top: false } : top !== null ? { x: top - w / 2, top: true } : null;
      }
      // Chips keep clear of the notes too.
      if (ne && notes) {
        const w = ne.offsetWidth;
        const h = ne.offsetHeight;
        const y0 = notes.top ? insets.top : vp.height - insets.bottom - h;
        rects.push({ x0: notes.x - 6, x1: notes.x + w + 6, y0: y0 - 6, y1: y0 + h + 6 });
      }
      // And off the lines where a gap between them exists: horizontal runs for chips that slide
      // up and down an edge, vertical runs for chips that slide along the top or bottom.
      const hLines: typeof rects = [];
      const vLines: typeof rects = [];
      const routedNow = lastRouted.current;
      if (showChips && routedNow) {
        const add = (a: Pt, b: Pt) => {
          const x0 = Math.min(a.x, b.x) * v.k + v.x;
          const x1 = Math.max(a.x, b.x) * v.k + v.x;
          const y0 = Math.min(a.y, b.y) * v.k + v.y;
          const y1 = Math.max(a.y, b.y) * v.k + v.y;
          if (Math.abs(a.y - b.y) < 0.5) hLines.push({ x0, x1, y0: y0 - 5, y1: y1 + 5 });
          else if (Math.abs(a.x - b.x) < 0.5) vLines.push({ x0: x0 - 5, x1: x1 + 5, y0, y1 });
        };
        for (const re of routedNow.edges.values()) for (let i = 1; i < re.points.length; i++) add(re.points[i - 1], re.points[i]);
        for (const rb of routedNow.buses.values()) add(rb.stem[0], rb.stem[1]);
      }
      const place = (axis: "x" | "y", fixed: number, want: number, w: number, h: number, lo: number, hi: number) =>
        freeSpot(axis, fixed, want, w, h, lo, hi, [...rects, ...(axis === "y" ? hLines : vLines)]) ?? freeSpot(axis, fixed, want, w, h, lo, hi, rects);
      const at = {} as Record<Side, number | null>;
      for (const side of SIDES) {
        if (!ids[side].length) {
          at[side] = null;
          continue;
        }
        const want = chipAt(side, ids[side], boxes, v, vp);
        const w = 118;
        const h = 30;
        if (side === "left") at[side] = place("y", Math.max(4, insets.left - 12), want, w, h, insets.top, vp.height - insets.bottom);
        else if (side === "right") at[side] = place("y", vp.width - Math.max(4, insets.right - 12) - w, want, w, h, insets.top, vp.height - insets.bottom);
        else if (side === "up") at[side] = place("x", Math.max(4, insets.top - 12), want, w, h, insets.left, vp.width - insets.right);
        else at[side] = place("x", vp.height - insets.bottom - 4 - h, want, w, h, insets.left, vp.width - insets.right);
        // Cards cut by the bottom or top edge leave no free place there; the chip still says
        // what lies beyond, sitting on the cut-off edge of the row rather than over its titles.
        if (at[side] === null && (side === "down" || side === "up")) at[side] = Math.round(want);
      }
      const prev = chips.current;
      if (!sameBeyond(prev.ids, ids) || !SIDES.every((side) => prev.at[side] === at[side] || (prev.at[side] !== null && at[side] !== null && Math.abs(prev.at[side]! - at[side]!) < 2)) || prev.notes?.x !== notes?.x || prev.notes?.top !== notes?.top) {
        chips.current = { ids, at, notes };
        controlsRef.current?.update(chips.current);
      }
    });
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, []);

  const draw = useCallback(
    (now: number) => {
      const b = builtRef.current;
      const m = motion.current;
      const raw = m && m.dur > 0 ? Math.min(1, Math.max(0, (now - m.start) / m.dur)) : 1;
      const e = easeMove(raw);
      // A staged move, so two maps never show through each other: leaving cards fade
      // where they are within EXIT_MS; staying cards and the camera move together;
      // arriving cards fade in at their final places over the last part of the move.
      const fadeOut = m && m.dur > 0 ? Math.min(1, Math.max(0, (now - m.start) / EXIT_MS)) : 1;
      const fadeIn = m && m.dur > 0 ? easeMove(Math.min(1, Math.max(0, (raw - ARRIVE_AT) / (1 - ARRIVE_AT)))) : 1;
      // A camera-only tail changes the viewport; the cards and paths are already at rest.
      if (!m?.routed) {
        // Cards.
        const boxes = new Map<string, Rect>();
        const all = new Map<string, Rect>();
        const states = m ? m.to : new Map([...b.layout.boxes].map(([id, rect]) => [id, { rect, op: 1, sc: 1 }]));
        for (const [id, to] of states) {
          const from = m?.from.get(id) ?? to;
          const leaving = !!m && to.op === 0;
          const arriving = !!m && m.entering.has(id);
          const s: CardState = {
            rect: leaving ? from.rect : { x: lerp(from.rect.x, to.rect.x, e), y: lerp(from.rect.y, to.rect.y, e), w: to.rect.w, h: to.rect.h },
            op: leaving ? from.op * (1 - fadeOut) : arriving ? lerp(from.op, to.op, fadeIn) : lerp(from.op, to.op, e),
            sc: 1,
          };
          shown.current.set(id, s);
          all.set(id, s.rect);
          if (b.layout.boxes.has(id)) boxes.set(id, s.rect);
          const el = cardEls.current.get(id);
          if (el) {
            el.style.transform = `translate(${s.rect.x}px, ${s.rect.y}px)`;
            el.style.opacity = s.op < 1 ? String(s.op) : "";
            el.style.zIndex = m && raw < 1 && (arriving || leaving) ? "0" : "";
          }
        }
        const dummyX = (key: string) => {
          const to = b.layout.dummies.get(key)!.x;
          const from = m?.dummyFrom.get(key) ?? to;
          const x = lerp(from, to, e);
          shownDummy.current.set(key, x);
          return x;
        };
        // The cards have stopped and only the camera still moves: the lines stay as they are.
        const routed = raw < 1 ? route(b.plan, { boxes, dummyX, ignoreRows: m?.entering }) : b.routed;
        if (raw >= 1) for (const [key, dummy] of b.layout.dummies) shownDummy.current.set(key, dummy.x);
        lastRouted.current = routed;
        writePaths(routed, all, fadeIn, fadeOut);
        if (m && raw >= 1) m.routed = true;
      }
      // Camera on the same clock.
      let cameraMoving = false;
      if (m?.view) {
        const v = m.view;
        const t = v.dur > 0 ? Math.min(1, Math.max(0, (now - v.start) / v.dur)) : 1;
        applyView(t >= 1 ? v.to : v.at(easeMove(t)), true);
        cameraMoving = t < 1;
      }
      if (m && (raw < 1 || cameraMoving)) raf.current = requestAnimationFrame(draw);
      else if (m) {
        motion.current = null;
        raf.current = 0;
        setMoving(false);
        setExitCleared(exitingRef.current);
        scheduleSettle();
      }
    },
    // eslint-disable-next-line react-hooks/exhaustive-deps
    [],
  );

  function writePaths(routed: Routed, all: Map<string, Rect>, e: number, gone = e) {
    const els = pathEls.current;
    const b = builtRef.current;
    const r = b.layout.metrics.radius;
    const { fresh, ghosts } = ghostsRef.current;
    const busD = new Map<string, string>();
    const busF = new Map<string, string>();
    for (const pe of b.plan.edges.values()) {
      const re = routed.edges.get(pe.key);
      if (!re) continue;
      const d = roundedPath(re.points, r);
      const isFresh = fresh.has(pe.key);
      if (pe.bus) {
        const map = isFresh ? busF : busD;
        map.set(pe.from, (map.get(pe.from) ?? "") + d);
      }
      set(els, `edge:${pe.key}`, d, isFresh ? e : 1);
      set(els, `case:${pe.key}`, d, isFresh ? e : 1);
      set(els, `ov:${pe.key}`, d);
      set(els, `lit:${pe.key}`, d);
      set(els, `litcase:${pe.key}`, d);
      set(els, `plit:${pe.key}`, d);
      set(els, `plitcase:${pe.key}`, d);
      set(els, `mask:${pe.key}`, d);
      set(els, `sel:${pe.key}`, d);
      set(els, `hit:${pe.key}`, roundedPath(re.own, r));
      if (pe.arrow) {
        const head = pe.bus ? routed.buses.get(pe.from)?.head : routed.heads.get(pe.key);
        if (head) {
          const hd = polygonPath(head);
          set(els, `ahead:${pe.key}`, hd, isFresh ? e : 1);
          set(els, `lithead:${pe.key}`, hd);
          set(els, `plithead:${pe.key}`, hd);
          set(els, `selhead:${pe.key}`, hd);
          set(els, `ovhead:${pe.key}`, hd);
        }
      }
      const j = re.junction;
      const rr = compact ? 2.5 : 3.25;
      set(els, `ring:${pe.key}`, `M${(j.x - rr).toFixed(1)},${j.y.toFixed(1)}a${rr},${rr} 0 1,0 ${2 * rr},0a${rr},${rr} 0 1,0 ${-2 * rr},0`, isFresh ? e : 1);
    }
    for (const [parent, rb] of routed.buses) {
      const stem = roundedPath(rb.stem, r);
      set(els, `bus:${parent}`, (busD.get(parent) ?? "") + stem);
      set(els, `buscase:${parent}`, (busD.get(parent) ?? "") + stem);
      set(els, `busf:${parent}`, busF.get(parent) ?? "", e);
      set(els, `head:${parent}`, polygonPath(rb.head), busD.has(parent) ? 1 : e);
      set(els, `hitstem:${parent}`, stem);
      set(els, `ovstem:${parent}`, stem);
    }
    for (const g of ghosts) {
      const c = all.get(g.to);
      const p = all.get(g.from);
      const el = els.get(`ghost:${g.key}`);
      if (!el) continue;
      if (!c || !p) {
        el.setAttribute("d", "");
        continue;
      }
      const cx = c.x + c.w / 2;
      const px = p.x + p.w / 2;
      const mid = (c.y + p.y + p.h) / 2;
      const pts: Pt[] = [
        { x: cx, y: c.y },
        { x: cx, y: mid },
        { x: px, y: mid },
        { x: px, y: p.y + p.h },
      ];
      el.setAttribute("d", roundedPath(pts, r));
      el.style.opacity = String(1 - gone);
    }
  }

  function set(els: Map<string, SVGPathElement>, key: string, d: string, opacity?: number) {
    const el = els.get(key);
    if (!el) return;
    if (el.getAttribute("d") !== d) el.setAttribute("d", d);
    if (opacity !== undefined) el.style.opacity = opacity < 1 ? String(Math.max(0, opacity)) : "";
  }

  const viewport = (): Viewport => ({ width: sizeRef.current.width, height: sizeRef.current.height, insets: insetsRef.current });

  /** A camera leg along the smooth-zoom path (van Wijk and Nuij), eased in and out. */
  const leg = (from: View, to: View, start: number, dur: number, linear = false): CameraLeg => {
    // A straight pan (holding a card still while the layout moves under it) follows the cards' own curve exactly.
    if (linear) return { from, to, start, dur, at: (t) => ({ x: lerp(from.x, to.x, t), y: lerp(from.y, to.y, t), k: lerp(from.k, to.k, t) }) };
    const path = zoomPath(from, to, viewport());
    return { from, to, start, dur, at: path.at };
  };
  /** The time a move along that path takes, by its length. */
  const travelFor = (from: View, to: View) => travelMs(zoomPath(from, to, viewport()).length);

  /** Where the camera is heading (or is). Reveals are judged against this, so they never fight a move in flight. */
  const targetView = (): View => cameraOnly.current?.to ?? motion.current?.view?.to ?? viewRef.current;

  /** Move the camera on the shared clock: with a card motion that starts now, else on its own leg of the same curve. */
  const moveCamera = useCallback(
    (to: View, animate = true, dur = MOVE_MS) => {
      const m = motion.current;
      if (!animate || reducedRef.current) {
        if (m) m.view = undefined;
        cameraOnly.current = null;
        applyView(to);
        scheduleSettle();
        return;
      }
      const now = performance.now();
      if (m && m.dur > 0 && now - m.start < 34) {
        m.view = leg(viewRef.current, to, m.start, m.dur);
        cameraOnly.current = null;
        return;
      }
      if (m) m.view = undefined;
      cameraOnly.current = leg(viewRef.current, to, now, dur);
      if (!cameraRaf.current) cameraRaf.current = requestAnimationFrame(cameraTick);
    },
    // eslint-disable-next-line react-hooks/exhaustive-deps
    [applyView],
  );
  const cameraOnly = useRef<CameraLeg | null>(null);
  const cameraRaf = useRef(0);
  const cameraTick = (now: number) => {
    const c = cameraOnly.current;
    if (!c) {
      cameraRaf.current = 0;
      return;
    }
    const raw = Math.min(1, (now - c.start) / c.dur);
    applyView(raw >= 1 ? c.to : c.at(easeMove(raw)), true);
    if (raw < 1) cameraRaf.current = requestAnimationFrame(cameraTick);
    else {
      cameraOnly.current = null;
      cameraRaf.current = 0;
      scheduleSettle();
    }
  };

  // ---- Settling ---------------------------------------------------------------------
  // Once nothing moves, the request (selection, trace, step) must be met — under
  // reduced motion and after a sheet changes the insets too — and the page hears
  // about the scene it can remember.

  const restoreRef = useRef<MapScene | null>(null);
  const framedRef = useRef(false);
  const enteringRef = useRef(false);
  const userMovedSinceAsk = useRef(false);
  const settleTimer = useRef(0);
  const lastSettled = useRef("");
  const askViewRef = useRef<() => View | null>(() => null);
  const getSceneRef = useRef<() => MapScene>(() => ({ camera: { ...viewRef.current }, expanded: [], mode: "steps" }));
  const scheduleSettle = useCallback(() => {
    window.clearTimeout(settleTimer.current);
    settleTimer.current = window.setTimeout(() => {
      if (motion.current || cameraOnly.current || builtRef.current.provisional || !readyRef.current) return;
      refreshChips();
      if (restoreRef.current) restoreRef.current = null;
      else if (!userMovedSinceAsk.current) {
        const v = askViewRef.current();
        if (v) {
          moveCamera(v, true, CAMERA_MS);
          return;
        }
      }
      // A lens, a sheet or a smaller window can leave the camera past the new edge of the drawing.
      if (!compactRef.current && !focusHeld.current && boundsRef.current) {
        const cur = viewRef.current;
        const c = clampView(cur, boundsRef.current, viewport());
        if (Math.abs(c.x - cur.x) > 1 || Math.abs(c.y - cur.y) > 1) {
          moveCamera(c, true, CAMERA_MS);
          return;
        }
      }
      const scene = getSceneRef.current();
      // Keyed by the entry too: the same scene still has to be written into a new history entry.
      const key = `${window.location.href}|${JSON.stringify(scene)}`;
      if (key === lastSettled.current) return;
      lastSettled.current = key;
      onSettledRef.current?.(scene);
    }, 40);
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, []);
  useEffect(() => () => window.clearTimeout(settleTimer.current), []);

  // Start a motion whenever the layout changes.
  const pendingCamera = useRef<null | ((l: Layout) => View | null)>(null);
  /** The card held still through the move: the one a whole-branch change keeps on screen. */
  const anchorLid = useRef<string | null>(null);
  /** The drawing's extent: panning stops before it leaves the canvas. */
  const boundsRef = useRef<Bounds | null>(null);
  /** The pending camera is a focus on a passage's records (it takes the distance-scaled duration). */
  const pendingFocus = useRef(false);
  useLayoutEffect(() => {
    const now = performance.now();
    const prev = committed.current;
    const sameScene = !!prev && committedGoal.current === `${goal}|${compact}`;
    const from = new Map<string, CardState>();
    const to = new Map<string, CardState>();
    const entering = new Set<string>();
    for (const [id, rect] of layout.boxes) {
      to.set(id, { rect, op: 1, sc: 1 });
      const cur = sameScene ? shown.current.get(id) : undefined;
      if (cur) {
        from.set(id, cur);
        if (motion.current?.entering.has(id) && cur.op < 1) entering.add(id);
      } else if (sameScene) {
        // New cards arrive at their final places, fading in once the others have made room.
        entering.add(id);
        from.set(id, { rect, op: 0, sc: 1 });
      } else from.set(id, { rect, op: 1, sc: 1 });
    }
    for (const id of exiting) {
      const cur = shown.current.get(id);
      if (!cur) continue;
      // Leaving cards fade where they are (EXIT_MS), before the others move across their place.
      from.set(id, cur);
      to.set(id, { rect: cur.rect, op: 0, sc: 1 });
    }
    for (const id of [...shown.current.keys()]) if (!to.has(id)) shown.current.delete(id);
    const dummyFrom = new Map<string, number>();
    for (const [key, d] of layout.dummies) {
      const known = sameScene ? shownDummy.current.get(key) : undefined;
      if (known !== undefined) dummyFrom.set(key, known);
      else {
        // Between where its two ends start.
        const pe = built.plan.edges.get(d.edge)!;
        const a = from.get(pe.from)?.rect;
        const c = from.get(pe.to)?.rect;
        if (a && c) {
          const t = (d.rank - pe.rankFrom) / (pe.rankTo - pe.rankFrom);
          dummyFrom.set(key, lerp(a.x + a.w / 2, c.x + c.w / 2, t));
        }
      }
    }
    for (const key of [...shownDummy.current.keys()]) if (!layout.dummies.has(key)) shownDummy.current.delete(key);
    // Until the first framing (and during the entrance) the layout settles in place: nothing slides into view.
    const animate = sameScene && !reducedRef.current && !restoreRef.current && framedRef.current && !enteringRef.current;
    const before = motion.current;
    cancelAnimationFrame(raf.current);
    // The camera's target comes from the final layout: a focus waits out a provisional pass (sizes still guessed).
    let camera: View | null = null;
    const focusing = pendingFocus.current;
    if (pendingCamera.current && ready && !restoreRef.current && !(focusing && built.provisional)) {
      camera = pendingCamera.current(layout);
      if (!built.provisional) {
        pendingCamera.current = null;
        pendingFocus.current = false;
      }
    }
    // Following the text, cards, lines and camera share one duration that grows with the camera's travel.
    const dur = !animate ? 0 : focusing && camera ? travelFor(viewRef.current, camera) : MOVE_MS;
    motion.current = { start: now, dur, from, to, dummyFrom, entering };
    // A whole-branch change: the anchored card stays where it is on screen, the camera taking up its shift.
    let hold = false;
    const anchor = anchorLid.current;
    anchorLid.current = null;
    if (!camera && anchor && ready && framedRef.current) {
      const was = shown.current.get(anchor)?.rect;
      const will = layout.boxes.get(anchor);
      if (was && will && (Math.abs(will.x - was.x) > 0.5 || Math.abs(will.y - was.y) > 0.5)) {
        const v = viewRef.current;
        camera = { k: v.k, x: v.x - (will.x - was.x) * v.k, y: v.y - (will.y - was.y) * v.k };
        hold = true;
      }
    }
    if (camera) {
      // One camera move at a time: this one starts from wherever the last one had got to.
      cameraOnly.current = null;
      motion.current.view = animate ? leg(viewRef.current, camera, now, dur, hold) : leg(camera, camera, now, 0);
    }
    // A camera move still in flight keeps its own clock across a relayout (a card measured late, say).
    else if (before?.view && now - before.view.start < before.view.dur) motion.current.view = before.view;
    if (animate || motion.current.view) setMoving(true);
    draw(now);
    renderedRef.current = new Set([...layout.boxes.keys(), ...exiting]);
    if (!built.provisional) {
      committed.current = built;
      committedGoal.current = `${goal}|${compact}`;
      pinRef.current = null;
      keepOrder.current = false;
      orderHome.current = null;
      lastWithin.current = within;
      if (!dense) lastSteps.current = layout;
      boundsRef.current = built.paintedBounds;
    }
    // A remembered scene: put the anchor card back exactly where it was.
    const restore = restoreRef.current;
    if (restore) applyView(restoredView(restore, built));
    refreshChips();
    if (!animate) scheduleSettle();
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [built]);

  useEffect(
    () => () => {
      // Reset as well as cancel: a remount (StrictMode) must be able to schedule again.
      cancelAnimationFrame(raf.current);
      cancelAnimationFrame(cameraRaf.current);
      cancelAnimationFrame(chipsRaf.current);
      raf.current = 0;
      cameraRaf.current = 0;
      chipsRaf.current = 0;
      cameraOnly.current = null;
    },
    [],
  );

  // Measure every card when the cards change; after that the observer below reports changes.
  // The dense layout's tiles have fixed sizes.
  useLayoutEffect(() => {
    if (dense) return;
    const next = new Map(heights);
    let changed = false;
    for (const id of layout.boxes.keys()) {
      const el = cardEls.current.get(id);
      if (!el) continue;
      const h = Math.ceil(el.offsetHeight);
      if (h > 0 && Math.abs((next.get(id) ?? -99) - h) > 1) {
        next.set(id, h);
        changed = true;
      }
    }
    if (changed) setHeights(next);
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [layout, dense]);
  useLayoutEffect(() => {
    if (dense) return;
    const observer = new ResizeObserver((entries) => {
      let changed = false;
      const updates = new Map<string, number>();
      for (const entry of entries) {
        const id = (entry.target as HTMLElement).dataset.card;
        if (!id) continue;
        const h = Math.ceil((entry.target as HTMLElement).offsetHeight);
        if (h > 0) updates.set(id, h);
      }
      setHeights((prev) => {
        const next = new Map(prev);
        for (const [id, h] of updates)
          if (Math.abs((prev.get(id) ?? -99) - h) > 1) {
            next.set(id, h);
            changed = true;
          }
        return changed ? next : prev;
      });
    });
    for (const el of cardEls.current.values()) observer.observe(el);
    return () => observer.disconnect();
  }, [layout, dense]);

  // ---- Camera -----------------------------------------------------------------------

  /** The card that stands for a record: the record itself, else its occurrence nearest the view. */
  const pick = (l: Layout, id: string): string | null => {
    if (l.boxes.has(id)) return id;
    const lids = lidsOf(l, id);
    if (lids.length <= 1) return lids[0] ?? null;
    const v = targetView();
    const vp = viewport();
    const cx = (vp.width / 2 - v.x) / v.k;
    const cy = (vp.height / 2 - v.y) / v.k;
    let best = lids[0];
    let d0 = Infinity;
    for (const lid of lids) {
      const r = l.boxes.get(lid)!;
      const d = Math.hypot(r.x + r.w / 2 - cx, r.y + r.h / 2 - cy);
      if (d < d0) [d0, best] = [d, lid];
    }
    return best;
  };
  const hasRec = (l: Layout, id: string) => l.boxes.has(id) || lidsOf(l, id).length > 0;

  const boundsOf = useCallback((l: Layout, ids: Iterable<string>, pad = 36): Bounds | null => {
    const b = { x0: Infinity, y0: Infinity, x1: -Infinity, y1: -Infinity };
    for (const id of ids) {
      const lid = pick(l, id);
      const box = lid ? l.boxes.get(lid) : undefined;
      if (!box) continue;
      b.x0 = Math.min(b.x0, box.x - pad);
      b.x1 = Math.max(b.x1, box.x + box.w + pad);
      b.y0 = Math.min(b.y0, box.y - pad);
      b.y1 = Math.max(b.y1, box.y + box.h + pad);
    }
    return Number.isFinite(b.x0) ? b : null;
  }, []);
  const boxOf = (l: Layout, id: string, pad = 0): Bounds | null => boundsOf(l, [id], pad);

  const floor = compact ? COMPACT_FLOOR : STEPS_FLOOR;
  /** A fitted drawing gets room for strokes, arrowheads and card outlines in screen pixels. */
  const drawingView = useCallback((b: Built): View => {
    const vp = viewport();
    const { top, right, bottom, left } = vp.insets;
    const pad = denseRef.current ? 4 : 12;
    return fitBounds(b.paintedBounds, { ...vp, insets: { top: top + pad, right: right + pad, bottom: bottom + pad, left: left + pad } }, { min: 0, max: 1.15 });
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, []);
  const minK = Math.min(props.minScale ?? (dense ? DENSE_ZOOM_FLOOR : floorK(dense, compact)), drawingView(built).k);
  minKRef.current = minK;

  /** Reading scale for a box: k = 1, or down to the floor if that fits the box across; never lower. */
  const readingK = (b: Bounds, max = STEPS_K) => {
    const vp = viewport();
    const availW = vp.width - vp.insets.left - vp.insets.right;
    const k = availW / Math.max(1, b.x1 - b.x0);
    return k >= max ? max : k >= floor ? k : max;
  };

  /** Steps: the goal and its direct inputs at reading size, top-aligned; what does not fit is counted by the edge chips. */
  const startView = useCallback(
    (l: Layout): View | null => {
      const vp = viewport();
      if (compact && echo?.size) {
        const b = boundsOf(l, [...echo].filter((id) => hasRec(l, id)), 24);
        if (b) return fitBounds(b, vp, { min: COMPACT_FLOOR, max: 1 });
      }
      const ids = [goal, ...builtRef.current.skeleton.filter((e) => e.from === goal).map((e) => e.to)];
      const b = boundsOf(l, ids, compact ? 24 : 14);
      if (!b) return null;
      if (compact) return fitBounds(b, vp, { max: 1, min: COMPACT_FLOOR, top: true });
      // The plate and its whole first row inside the visible canvas: k = 1 if that fits,
      // else the largest k down to the floor that fits, else the floor with the plate on top.
      const availW = vp.width - vp.insets.left - vp.insets.right;
      const availH = vp.height - vp.insets.top - vp.insets.bottom;
      const fit = Math.min(availW / Math.max(1, b.x1 - b.x0), availH / Math.max(1, b.y1 - b.y0));
      const k = fit >= STEPS_K ? STEPS_K : Math.max(floor, fit);
      return frameBox(b, vp, { min: k, max: k, anchor: boxOf(l, goal), top: true });
    },
    // eslint-disable-next-line react-hooks/exhaustive-deps
    [graph, goal, within, compact, echo, boundsOf, floor],
  );

  /** Steps around one record: it and its drawn inputs at reading size, the record itself kept in view. */
  const aroundView = useCallback(
    (l: Layout, id: string): View | null => {
      const lid = pick(l, id);
      if (!lid) return null;
      const inputs = builtRef.current.skeleton.filter((e) => e.from === lid).map((e) => e.to);
      const b = boundsOf(l, [lid, ...inputs], 32);
      if (!b) return null;
      const k = readingK(b);
      return frameBox(b, viewport(), { min: k, max: k, anchor: boxOf(l, lid, 24), top: true });
    },
    // eslint-disable-next-line react-hooks/exhaustive-deps
    [boundsOf, floor],
  );

  /** Ask for a camera move computed on the next settled layout (or now, if nothing is pending). */
  const askCamera = useCallback(
    (fn: (l: Layout) => View | null, waitForLayout: boolean) => {
      if (waitForLayout) {
        pendingCamera.current = fn;
        return;
      }
      const v = fn(builtRef.current.layout);
      if (v) moveCamera(v);
    },
    [moveCamera],
  );

  /** The smallest move that brings `ids` into view; never below the reading floor in Steps. */
  const revealFn = useCallback(
    (ids: Iterable<string>, anchor?: string | null, pad = 28) =>
      (l: Layout) => {
        const b = boundsOf(l, ids, pad);
        if (!b) return null;
        const cur = targetView();
        const a = anchor ? boxOf(l, anchor, pad) : null;
        if (modeRef.current === "overview") return revealBox(b, viewport(), cur, cur.k, a);
        // Steps never chooses a scale below the reading floor; what does not fit is counted by the edge chips.
        if (cur.k < floor - 1e-3) return frameBox(b, viewport(), { min: floor, max: floor, anchor: a, top: true });
        return revealBox(b, viewport(), cur, floor, a);
      },
    // eslint-disable-next-line react-hooks/exhaustive-deps
    [boundsOf, floor],
  );

  /**
   * A selection: the card and its direct neighbours in view by the smallest pan, at the
   * current scale. When they do not all fit, its inputs; when those do not, the card alone.
   * The scale never changes, so a selection never zooms out to fit anything. A walk with
   * the arrow keys keeps only the card in view.
   */
  const walkLid = useRef<string | null>(null);
  const walkOnly = useRef(false);
  const calmView = (l: Layout, id: string): View | null => {
    const lid = walkLid.current && recordOf(walkLid.current) === id && l.boxes.has(walkLid.current) ? walkLid.current : pick(l, id);
    if (!lid) return null;
    const skeleton = builtRef.current.skeleton;
    const cur = targetView();
    const vp = viewport();
    const availW = vp.width - vp.insets.left - vp.insets.right;
    const availH = vp.height - vp.insets.top - vp.insets.bottom;
    const fits = (b: Bounds) => (b.x1 - b.x0) * cur.k <= availW && (b.y1 - b.y0) * cur.k <= availH;
    const inputs = skeleton.filter((e) => e.from === lid).map((e) => e.to);
    const users = skeleton.filter((e) => e.to === lid && e.from !== goalRef.current).map((e) => e.from);
    const tiers = walkOnly.current ? [[lid]] : [[lid, ...inputs, ...users], [lid, ...inputs], [lid]];
    for (const ids of tiers) {
      const b = boundsOf(l, ids, 16);
      if (b && (fits(b) || ids.length === 1)) return ensureVisible(b, vp, cur, cur.k);
    }
    return null;
  };

  /**
   * Following a passage: every one of its drawn records, centred in the visible
   * canvas with a margin, at the largest scale up to 1 that fits them, down to
   * the camera's floor (below 0.8 cards read as titles). The cards that use them join
   * the frame only when they still fit at that scale. Only a set that cannot
   * fit even at the floor is centred there, with the edge chips counting the rest.
   */
  const focusReq = useRef<string[] | null>(null);
  /** The camera is the focus's until the reader moves it: resizes and inspectors re-centre it. */
  const focusHeld = useRef(false);
  const focusFrame = useCallback(
    (ids: readonly string[]) =>
      (l: Layout): View | null => {
        const skeleton = builtRef.current.skeleton;
        const pad = 28;
        const grow = (r: Rect): Bounds => ({ x0: r.x - pad, y0: r.y - pad, x1: r.x + r.w + pad, y1: r.y + r.h + pad });
        const lit: { lid: string; box: Bounds }[] = [];
        const tags: string[] = [];
        for (const id of ids) {
          if (graph.nodes.get(id)?.kind === "assumption") tags.push(id);
          else {
            const lid = pick(l, id);
            if (lid) lit.push({ lid, box: grow(l.boxes.get(lid)!) });
          }
        }
        // An assumption is drawn as tags on the records that assume it (every tag lights):
        // the holder nearest the other lit cards stands for it, else the highest one.
        const centre = lit.length
          ? { x: lit.reduce((a, c) => a + (c.box.x0 + c.box.x1) / 2, 0) / lit.length, y: lit.reduce((a, c) => a + (c.box.y0 + c.box.y1) / 2, 0) / lit.length }
          : null;
        for (const id of tags) {
          const holders = [...l.boxes.keys()].filter((lid) => usesOf(graph, recordOf(lid), within).some((e) => e.kind === "assumes" && e.to === id));
          if (!holders.length) continue;
          const score = (lid: string) => {
            const r = l.boxes.get(lid)!;
            return centre ? Math.hypot(r.x + r.w / 2 - centre.x, r.y + r.h / 2 - centre.y) : r.y * 10 + r.x;
          };
          holders.sort((a, b) => score(a) - score(b));
          if (!lit.some((c) => c.lid === holders[0])) lit.push({ lid: holders[0], box: grow(l.boxes.get(holders[0])!) });
        }
        if (!lit.length) return null;
        const union = (list: Bounds[]): Bounds => ({
          x0: Math.min(...list.map((b) => b.x0)),
          y0: Math.min(...list.map((b) => b.y0)),
          x1: Math.max(...list.map((b) => b.x1)),
          y1: Math.max(...list.map((b) => b.y1)),
        });
        const vp = viewport();
        const availW = Math.max(60, vp.width - vp.insets.left - vp.insets.right);
        const availH = Math.max(60, vp.height - vp.insets.top - vp.insets.bottom);
        const fitOf = (b: Bounds) => Math.min(availW / Math.max(1, b.x1 - b.x0), availH / Math.max(1, b.y1 - b.y0));
        const core = union(lit.map((c) => c.box));
        const k = Math.max(floorK(denseRef.current, compact), Math.min(STEPS_K, fitOf(core)));
        // The cards that use them, if they still fit at that scale (of the goal's tall plate, only its foot).
        const ids0 = new Set(lit.map((c) => c.lid));
        const users: Bounds[] = [];
        for (const e of skeleton) {
          if (!ids0.has(e.to) || ids0.has(e.from)) continue;
          const c = l.boxes.get(e.from);
          if (!c) continue;
          const t = l.boxes.get(e.to)!;
          users.push(e.from === goal ? { x0: Math.max(c.x, t.x - 60), x1: Math.min(c.x + c.w, t.x + t.w + 60), y0: c.y + c.h - 72, y1: c.y + c.h + pad } : grow(c));
        }
        const withUsers = users.length ? union([core, ...users]) : core;
        const box = users.length && fitOf(withUsers) >= k - 1e-6 ? withUsers : core;
        // Centred in the visible canvas (fitBounds centres whatever fits; at the floor, the box's centre).
        const x = vp.insets.left + availW / 2 - ((box.x0 + box.x1) / 2) * k;
        const y = vp.insets.top + availH / 2 - ((box.y0 + box.y1) / 2) * k;
        return { x, y, k };
      },
    // eslint-disable-next-line react-hooks/exhaustive-deps
    [graph, goal, within],
  );

  // ---- Scenes -----------------------------------------------------------------------

  const expandedRef = useRef(expandedState);
  expandedRef.current = expandedState;
  const selectedRef = useRef(selected);
  selectedRef.current = selected;

  /** The camera is remembered relative to the goal's plate, which a rebuilt layout keeps as its origin. */
  const getScene = useCallback((): MapScene => {
    const v = viewRef.current;
    const l = builtRef.current.layout;
    const root = l.boxes.get(goal);
    const camera = root ? { x: v.x + root.x * v.k, y: v.y + root.y * v.k, k: v.k } : { ...v };
    // The anchor: the selection if drawn, else the card nearest the middle of the view.
    let anchorId = selectedRef.current ? pick(l, selectedRef.current) : null;
    if (!anchorId) {
      const vp = viewport();
      const mx = (vp.width / 2 - v.x) / v.k;
      const my = (vp.height / 2 - v.y) / v.k;
      let best = Infinity;
      for (const [id, r] of l.boxes) {
        const d = Math.hypot(r.x + r.w / 2 - mx, r.y + r.h / 2 - my);
        if (d < best) [best, anchorId] = [d, id];
      }
    }
    const a = anchorId ? l.boxes.get(anchorId)! : null;
    return {
      camera,
      expanded: [...expandedRef.current].sort(),
      mode: modeRef.current,
      ...(fitActive.current ? { fitted: true } : {}),
      ...(a && anchorId ? { anchor: { id: anchorId, x: a.x * v.k + v.x, y: a.y * v.k + v.y } } : {}),
    };
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [goal]);
  getSceneRef.current = getScene;

  function restoredView(scene: MapScene, b: Built): View {
    if (scene.fitted) return drawingView(b);
    const l = b.layout;
    const k = scene.camera.k;
    const aid = scene.anchor ? (l.boxes.has(scene.anchor.id) ? scene.anchor.id : pick(l, recordOf(scene.anchor.id))) : null;
    const a = aid ? l.boxes.get(aid) : undefined;
    if (a && scene.anchor) return { k, x: scene.anchor.x - a.x * k, y: scene.anchor.y - a.y * k };
    const root = l.boxes.get(goal);
    return root ? { k, x: scene.camera.x - root.x * k, y: scene.camera.y - root.y * k } : { ...scene.camera };
  }

  // ---- Handle -----------------------------------------------------------------------

  const fittedGoal = useRef<string | null>(null);
  const userMoved = useRef(false);
  const skipModeFrame = useRef(false);
  const lastAsk = useRef("");
  const lastRequest = useRef("");
  const requestOf = () => `${selected ?? ""}|${trace ?? ""}|${selectedEdge ?? ""}|${mode}`;
  const askKeyOf = () => `${requestOf()}|${insets.right}|${insets.bottom}|${paneW}`;

  const doRevealIds = useCallback(
    (ids: readonly string[]) => {
      const list = ids.filter((id) => goalReach.has(id));
      if (!list.length) return;
      pinRef.current = null;
      fitActive.current = false;
      userMovedSinceAsk.current = true;
      const frame = revealFn(list, list[0]);
      if (list.every((id) => hasRec(builtRef.current.layout, id))) {
        const v = frame(builtRef.current.layout);
        if (v) moveCamera(v);
        return;
      }
      pendingCamera.current = frame;
      if (derived) {
        setFlips((prev) => {
          const next = new Set(prev.echo === echo ? prev.ids : []);
          for (const id of list) for (const p of pathFromGoal(graph, goal, id, within)?.slice(1, -1) ?? []) if (!expanded.has(p)) next.add(p);
          return { echo, ids: next };
        });
      } else
        setExpanded((prev) => {
          const next = new Set(prev);
          return expandTo(graph, goal, list, next, within) ? next : prev;
        });
    },
    [goalReach, revealFn, moveCamera, derived, echo, graph, goal, within, expanded],
  );

  /** A focus move on its own: along the smooth-zoom path, timed by its length; nothing when already there. */
  const focusCamera = (v: View | null) => {
    if (!v) return;
    const cur = targetView();
    if (Math.abs(v.k - cur.k) < 0.002 && Math.abs(v.x - cur.x) < 1.5 && Math.abs(v.y - cur.y) < 1.5) return;
    moveCamera(v, true, travelFor(viewRef.current, v));
  };

  const doFocusIds = useCallback(
    (ids: readonly string[], options: { exclusive?: boolean } = {}): boolean => {
      const list = ids.filter((id) => goalReach.has(id));
      if (!list.length) return false;
      if (derived) {
        doRevealIds(list);
        return true;
      }
      focusReq.current = list;
      fitActive.current = false;
      focusHeld.current = true;
      pinRef.current = null;
      userMoved.current = true;
      userMovedSinceAsk.current = true;
      const frame = focusFrame(list);
      const cur = expandedRef.current;
      const needed = neededExpansion(graph, goal, list, within);
      const next = options.exclusive ? needed : new Set([...cur, ...needed]);
      const same = next.size === cur.size && [...next].every((id) => cur.has(id));
      if (same && framedRef.current && !builtRef.current.provisional) {
        pendingCamera.current = null;
        pendingFocus.current = false;
        focusCamera(frame(builtRef.current.layout));
        return true;
      }
      // Framed from the layout that draws them: cards, lines and camera move as one.
      pendingCamera.current = frame;
      pendingFocus.current = true;
      if (!same) setExpanded(next);
      return true;
    },
    // eslint-disable-next-line react-hooks/exhaustive-deps
    [goalReach, derived, focusFrame, graph, goal, within, moveCamera],
  );

  const fitDrawing = (animate = true) => {
    fitActive.current = true;
    focusHeld.current = false;
    userMovedSinceAsk.current = true;
    pendingCamera.current = null;
    moveCamera(drawingView(builtRef.current), animate, CAMERA_MS);
  };

  useImperativeHandle(
    ref,
    () => ({
      fitAll: (animate = true) => {
        const l = builtRef.current.layout;
        if (mode === "overview" || compact) {
          fitDrawing(animate);
          return;
        }
        // Steps: the drawn branch at reading size, anchored on the selection (else the goal).
        const b = layoutBounds(l);
        const box = { x0: b.x0 - 32, y0: b.y0 - 32, x1: b.x1 + 32, y1: b.y1 + 32 };
        const k = readingK(box);
        const anchor = (selected && pick(l, selected)) || goal;
        moveCamera(frameBox(box, viewport(), { min: k, max: k, anchor: boxOf(l, anchor, 24), top: true }), animate);
      },
      fit: fitDrawing,
      panBy: (dx, dy) => {
        const v = targetView();
        const b = boundsRef.current;
        fitActive.current = false;
        const next = { k: v.k, x: v.x + dx, y: v.y + dy };
        userMovedSinceAsk.current = true;
        focusHeld.current = false;
        onUserMoveRef.current?.();
        moveCamera(b ? clampView(next, b, viewport()) : next, true, CAMERA_MS);
      },
      fitNodes: (ids, animate = true, dur) => {
        fitActive.current = false;
        const list = [...ids];
        const fn = (l: Layout) => {
          const b = boundsOf(l, list, compact ? 24 : 40);
          return b ? fitBounds(b, viewport(), { max: 1, min: compact ? COMPACT_FLOOR : floor }) : null;
        };
        if (list.every((id) => hasRec(builtRef.current.layout, id))) {
          const v = fn(builtRef.current.layout);
          if (v) moveCamera(v, animate, dur);
        } else pendingCamera.current = fn;
      },
      zoomBy: (factor) => {
        const v = viewRef.current;
        const vp = viewport();
        const px = vp.insets.left + (vp.width - vp.insets.left - vp.insets.right) / 2;
        const py = vp.insets.top + (vp.height - vp.insets.top - vp.insets.bottom) / 2;
        const k = Math.max(minKRef.current, Math.min(MAX_K, v.k * factor));
        fitActive.current = false;
        userMovedSinceAsk.current = true;
        const next = { k, x: px - ((px - v.x) / v.k) * k, y: py - ((py - v.y) / v.k) * k };
        moveCamera(boundsRef.current ? clampView(next, boundsRef.current, vp) : next, true, CAMERA_MS);
      },
      focusNode: (id) => {
        const lid = pick(builtRef.current.layout, id);
        if (lid) cardEls.current.get(lid)?.querySelector<HTMLElement>(".card__open")?.focus({ preventScroll: true });
      },
      expandAll: () => {
        const lid = (selected && pick(builtRef.current.layout, selected)) || goal;
        allHome.current = { expanded: new Set(expandedRef.current), layout: committed.current?.layout ?? null, view: targetView() };
        keepOrder.current = true;
        pinRef.current = lid;
        anchorLid.current = lid;
        userMovedSinceAsk.current = true;
        if (derived) setFlips({ echo, ids: new Set([...allOpen].filter((id) => !expanded.has(id))) });
        else setExpanded(new Set(allOpen));
      },
      collapseAll: () => {
        const home = allHome.current;
        allHome.current = null;
        pinRef.current = null;
        keepOrder.current = true;
        userMovedSinceAsk.current = true;
        if (home) {
          orderHome.current = home.layout;
          pendingCamera.current = () => home.view;
        } else pendingCamera.current = startView;
        if (derived) return setFlips({ echo, ids: new Set() });
        const next = new Set(home?.expanded);
        if (selected) expandTo(graph, goal, [selected], next, within);
        setExpanded(next);
      },
      getScene,
      restoreScene: (scene) => {
        restoreRef.current = scene;
        fitActive.current = !!scene.fitted;
        fittedGoal.current = goal;
        userMoved.current = true;
        userMovedSinceAsk.current = true;
        pendingCamera.current = null;
        cameraOnly.current = null;
        if (motion.current) motion.current.view = undefined;
        lastAsk.current = askKeyOf();
        lastRequest.current = requestOf();
        if (scene.mode !== modeRef.current) skipModeFrame.current = true;
        if (!controlled && !compact) setModeState(scene.mode);
        if (!derived) {
          const next = new Set(scene.expanded.filter((id) => graph.nodes.has(id)));
          setExpanded((prev) => (prev.size === next.size && [...next].every((id) => prev.has(id)) ? prev : next));
        }
        applyView(restoredView(scene, builtRef.current));
        scheduleSettle();
      },
      revealIds: doRevealIds,
      focusIds: doFocusIds,
      focusCard: (id) => {
        const lid = pick(builtRef.current.layout, id);
        const el = lid ? cardEls.current.get(lid)?.querySelector<HTMLElement>(".card__open") : null;
        if (!el || !lid) return false;
        setFocusId(lid);
        el.focus({ preventScroll: true });
        const v = revealFn([lid])(builtRef.current.layout);
        if (v) {
          fitActive.current = false;
          moveCamera(v, true, CAMERA_MS);
        }
        return true;
      },
      walk: (key) => {
        const l = builtRef.current.layout;
        if (!selected) return goal;
        const from = walkLid.current && recordOf(walkLid.current) === selected && l.boxes.has(walkLid.current) ? walkLid.current : (pick(l, selected) ?? tagHolders.get(selected)?.[0]);
        if (!from) return null;
        const next = walkTo(from, key);
        if (next) {
          walkLid.current = next;
          walkOnly.current = true;
          setFocusId(next);
          return recordOf(next);
        }
        return key === "ArrowDown" ? openFirstInput(recordOf(from), from) : null;
      },
      toggleInputs: (id) => {
        if (!denseRef.current) toggle(id, pick(builtRef.current.layout, id) ?? id);
      },
      openBelow: (id) => {
        const lid = pick(builtRef.current.layout, id) ?? id;
        pinRef.current = lid;
        anchorLid.current = lid;
        userMoved.current = true;
        userMovedSinceAsk.current = true;
        setExpanded((prev) => openBelow(graph, id, prev, within));
      },
    }),
    // eslint-disable-next-line react-hooks/exhaustive-deps
    [boundsOf, moveCamera, goalReach, goal, graph, within, derived, echo, expanded, startView, compact, mode, selected, getScene, doRevealIds, doFocusIds, revealFn, controlled, requestMode, drawingView, floor, allOpen, tagHolders, built],
  );

  // ---- Camera input -----------------------------------------------------------------

  useLayoutEffect(() => {
    const wrap = wrapRef.current!;
    const world = worldRef.current!;
    const behaviour = d3zoom<HTMLDivElement, unknown>()
      .scaleExtent([minKRef.current, MAX_K])
      // A press that moves less than this is still a click: it opens what it is on.
      .clickDistance(5)
      // The drawing cannot leave the canvas (clampView), by a drag or a zoom about the pointer.
      .constrain((t: ZoomTransform) => {
        const b = boundsRef.current;
        if (!b) return t;
        const c = clampView(t, b, viewport());
        return c.x === t.x && c.y === t.y ? t : t.translate((c.x - t.x) / t.k, (c.y - t.y) / t.k);
      })
      .filter((event: Event) => {
        if (event.type === "dblclick" || event.type === "wheel") return false;
        // A drag pans from anywhere, cards and their controls included; only the canvas's own controls keep the pointer.
        if ((event.target as Element).closest?.(".tree__ui")) return false;
        return !(event as MouseEvent).button && !(event as MouseEvent).ctrlKey;
      })
      .on("zoom", (event: { transform: ZoomTransform; sourceEvent?: Event | null }) => {
        if (event.sourceEvent) {
          fitActive.current = false;
          userMoved.current = true;
          userMovedSinceAsk.current = true;
          focusHeld.current = false;
          onUserMoveRef.current?.();
          if (motion.current) motion.current.view = undefined;
          cameraOnly.current = null;
          pendingCamera.current = null;
        }
        const t = event.transform;
        const scaleChanged = t.k !== viewRef.current.k;
        viewRef.current = { x: t.x, y: t.y, k: t.k };
        world.style.transform = `translate(${t.x}px, ${t.y}px) scale(${t.k})`;
        if (cardTipRef.current) setCardTip(null);
        // While the camera travels on its own, the representation is the one it lands in: a move
        // that passes through tile scale never flips cards to tiles and back (two images crossfading).
        const now = performance.now();
        const flight = cameraOnly.current ?? motion.current?.view;
        const r = repFor(flight && now < flight.start + flight.dur ? flight.to.k : t.k, denseRef.current);
        const representationChanged = r !== repRef.current;
        if (representationChanged) {
          repRef.current = r;
          wrap.dataset.rep = r;
        }
        // Panning changes no card's available title space. Refitting every
        // title is needed only for a scale change (or a new representation).
        refitOnFrame.current ||= scaleChanged || representationChanged;
        refreshChips();
      })
      .on("end", (event: { sourceEvent?: Event | null }) => {
        if (event.sourceEvent) scheduleSettle();
      });
    zoomRef.current = behaviour;
    const s = select(wrap);
    s.call(behaviour);
    wrap.dataset.rep = repRef.current;
    wrap.style.setProperty("--k", String(viewRef.current.k));
    paintedScale.current = viewRef.current.k;
    let wheelEnd = 0;
    const onWheel = (event: WheelEvent) => {
      if ((event.target as Element).closest?.(".tree__ui")) return;
      event.preventDefault();
      fitActive.current = false;
      userMoved.current = true;
      // The drawing moves under the pointer: what was named is no longer what it rests on.
      const caption = captionRefRef.current?.current;
      if (caption) caption.hidden = true;
      const gesture = graphWheel(event, wrap);
      if ("zoom" in gesture) {
        const rect = wrap.getBoundingClientRect();
        const point: [number, number] = [event.clientX - rect.left, event.clientY - rect.top];
        s.call(behaviour.scaleBy, gesture.zoom, point);
      } else s.call(behaviour.translateBy, gesture.panX / viewRef.current.k, 0);
      userMoved.current = true;
      userMovedSinceAsk.current = true;
      pendingCamera.current = null;
      cameraOnly.current = null;
      focusHeld.current = false;
      onUserMoveRef.current?.();
      window.clearTimeout(wheelEnd);
      wheelEnd = window.setTimeout(scheduleSettle, 160);
    };
    wrap.addEventListener("wheel", onWheel, { passive: false });
    const applySize = (width: number, height: number) => {
      sizeRef.current = { width, height };
      setPaneW(Math.round(width));
      setPaneH(Math.round(height));
      if (width > 10 && height > 10) setReady(true);
      refreshChips();
    };
    const observer = new ResizeObserver(([entry]) => {
      const { width, height } = entry.contentRect;
      applySize(width, height);
    });
    observer.observe(wrap);
    return () => {
      observer.disconnect();
      wrap.removeEventListener("wheel", onWheel);
      window.clearTimeout(wheelEnd);
      s.on(".zoom", null);
    };
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, []);

  // Overview and Steps have their own floors, and Overview draws tiles at every scale.
  useLayoutEffect(() => {
    const wrap = wrapRef.current!;
    zoomRef.current?.scaleExtent([minK, MAX_K]);
    const r = repFor(viewRef.current.k, dense);
    repRef.current = r;
    wrap.dataset.rep = r;
    lastLineInputs.current = null;
    fitOf.current.clear();
    measured.current.clear();
    applyLines();
  }, [dense, minK, applyLines]);

  // A change of lens animates in place: Overview refits, Steps keeps its camera.
  const lensSeen = useRef(within);
  useEffect(() => {
    if (lensSeen.current === within) return;
    lensSeen.current = within;
    if (!dense) return;
    userMovedSinceAsk.current = false;
    fitActive.current = true;
    pendingCamera.current = () => drawingView(builtRef.current);
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [within]);

  // First frame and goal changes: the plate and its first row, framed once the plate's
  // statement has rendered (or after 1.2 s), so the camera does not jump as the theorem
  // is typeset. Later size changes re-frame only until the reader pans, zooms, unfolds or selects.
  const rootH = layout.boxes.get(goal)?.h ?? 0;
  const firstRowKey = useMemo(() => {
    const ids = built.skeleton.filter((e) => e.from === goal).map((e) => e.to);
    let bottom = 0;
    for (const id of ids) {
      const r = layout.boxes.get(id);
      if (r) bottom = Math.max(bottom, Math.round(r.y + r.h));
    }
    return `${ids.length}|${bottom}`;
  }, [built, layout, goal]);
  const [framed, setFramed] = useState(false);
  framedRef.current = framed || compact;
  const [holdOver, setHoldOver] = useState(false);
  useEffect(() => {
    const t = window.setTimeout(() => setHoldOver(true), 1200);
    return () => window.clearTimeout(t);
  }, []);
  const statementIn = () => !!cardEls.current.get(goal)?.querySelector(".plate__statement, .plate__recorded");
  if (selected && !compact) userMoved.current = true;
  useEffect(() => {
    if (!ready || restoreRef.current) {
      if (restoreRef.current && !framed) setFramed(true);
      return;
    }
    if (fittedGoal.current !== goal) {
      const first = fittedGoal.current === null;
      const wait = first && !compact && !selected && mode === "steps" && !holdOver && (built.provisional || !statementIn());
      if (wait) return;
      // A requested focus is framed once the layout that draws it has its sizes.
      if (focusReq.current && built.provisional && !holdOver) return;
      fittedGoal.current = goal;
      if (!selected && !focusReq.current) userMoved.current = false;
      fitActive.current = mode === "overview" && !focusReq.current;
      const v = focusReq.current ? focusFrame(focusReq.current)(layout) : fitActive.current ? drawingView(built) : startView(layout);
      if (v) moveCamera(v, !first);
      setFramed(true);
    } else if (!fitActive.current && !userMoved.current && !focusReq.current && !selected && !moving && mode === "steps" && !(compact && echo?.size) && !built.provisional) {
      const v = startView(layout);
      if (v) moveCamera(v, false);
    }
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [ready, goal, rootH, rootW, paneH, insets.bottom, insets.top, firstRowKey, holdOver, built.provisional]);

  useLayoutEffect(() => {
    if (!ready || !framed || !fitActive.current || built.provisional || pendingCamera.current) return;
    const fit = drawingView(built);
    const target = targetView();
    if (Math.abs(fit.x - target.x) > 0.5 || Math.abs(fit.y - target.y) > 0.5 || Math.abs(fit.k - target.k) > 0.001) {
      moveCamera(fit, false);
    }
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [ready, framed, built, paneW, paneH, insets]);

  // A held focus re-centres when the canvas is resized or an inspector opens or closes over it.
  useEffect(() => {
    if (!focusHeld.current || !focusReq.current || !framedRef.current || pendingCamera.current || builtRef.current.provisional) return;
    focusCamera(focusFrame(focusReq.current)(builtRef.current.layout));
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [paneW, paneH, insets.top, insets.right, insets.bottom, insets.left]);

  // The entrance: first visit per session, never under reduced motion, never moving the camera.
  const [entering, setEntering] = useState(false);
  enteringRef.current = entering;
  const enteredRef = useRef(false);
  useEffect(() => {
    if (!framed || enteredRef.current) return;
    enteredRef.current = true;
    if (!intro || reduced || compact || selected) return;
    setEntering(true);
    const t = window.setTimeout(() => setEntering(false), 900);
    return () => window.clearTimeout(t);
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [framed]);
  // Acting during the entrance jumps to its end.
  useEffect(() => {
    if (!entering) return;
    const wrap = wrapRef.current!;
    const stop = () => setEntering(false);
    wrap.addEventListener("pointerdown", stop, true);
    wrap.addEventListener("wheel", stop, true);
    window.addEventListener("keydown", stop, true);
    return () => {
      wrap.removeEventListener("pointerdown", stop, true);
      wrap.removeEventListener("wheel", stop, true);
      window.removeEventListener("keydown", stop, true);
    };
  }, [entering]);

  // A change of mode frames for the new task.
  const lastMode = useRef(mode);
  useEffect(() => {
    if (lastMode.current === mode) return;
    lastMode.current = mode;
    if (skipModeFrame.current) {
      skipModeFrame.current = false;
      return;
    }
    if (!ready || restoreRef.current) return;
    userMovedSinceAsk.current = false;
    if (mode === "overview") fitDrawing();
    else {
      fitActive.current = false;
      const v = selected && hasRec(layout, selected) ? aroundView(layout, selected) : startView(layout);
      if (v) moveCamera(v);
    }
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [mode]);

  // In the side pane, a new passage frames its lit cards.
  const echoKey = echo ? [...echo].sort().join("|") : "";
  const lastEcho = useRef<string | null>(null);
  useLayoutEffect(() => {
    if (!compact || !ready || !echo?.size) return;
    if (lastEcho.current === echoKey) return;
    if (![...echo].some((id) => hasRec(layout, id))) return;
    lastEcho.current = echoKey;
    const frame = (l: Layout) => {
      const b = boundsOf(l, [...echo].filter((id) => hasRec(l, id)), 24);
      return b ? fitBounds(b, viewport(), { min: COMPACT_FLOOR, max: 1 }) : null;
    };
    if (built.provisional) {
      pendingCamera.current = frame;
      return;
    }
    const v = frame(layout);
    if (v) moveCamera(v);
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [compact, ready, echoKey, layout]);

  // Keep what was asked for on screen: never recentre what is already visible.
  const askedIds = (): { ids: string[]; anchor: string | null } => {
    const l = builtRef.current.layout;
    if (edgeObj) {
      const ends = [edgeObj.from, edgeObj.to].filter((id) => hasRec(l, id));
      return { ids: ends, anchor: ends.includes(edgeObj.to) ? edgeObj.to : edgeObj.from };
    }
    if (traced && selected) return { ids: [...traced].filter((id) => hasRec(l, id)), anchor: hasRec(l, selected) ? selected : null };
    // An assumption is drawn as tags on the records that assume it: frame those.
    if (selected && !hasRec(l, selected) && tagHolders.has(selected)) return { ids: tagHolders.get(selected)!, anchor: tagHolders.get(selected)![0] };
    return { ids: selected ? [selected] : [], anchor: selected ?? null };
  };
  askViewRef.current = () => {
    const { ids, anchor } = askedIds();
    const l = builtRef.current.layout;
    if (!ids.length || !ids.every((id) => hasRec(l, id))) return null;
    if (selected && !edgeObj && !traced && hasRec(l, selected)) return calmView(l, selected);
    // Of a trace, the selection itself must be in view; the rest as far as the floor allows.
    const v = revealFn(ids, anchor)(l);
    if (!v) return null;
    return v;
  };
  useEffect(() => {
    if (!ready) return;
    const key = askKeyOf();
    if (key === lastAsk.current) return;
    const request = requestOf();
    // Measuring the canvas again must not bring back a selection the reader panned away from.
    if (restoreRef.current || (userMovedSinceAsk.current && request === lastRequest.current)) {
      lastAsk.current = key;
      lastRequest.current = request;
      return;
    }
    const { ids } = askedIds();
    if (!ids.length) {
      lastAsk.current = key;
      lastRequest.current = request;
      return;
    }
    if (!ids.every((id) => hasRec(layout, id)) || built.provisional) return;
    lastAsk.current = key;
    lastRequest.current = request;
    userMovedSinceAsk.current = false;
    const v = askViewRef.current();
    walkOnly.current = false;
    if (v) {
      fitActive.current = false;
      moveCamera(v, true, CAMERA_MS);
    } else scheduleSettle();
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [ready, selected, trace, traced, selectedEdge, edgeObj, layout, built.provisional, insets.right, insets.bottom, mode, paneW]);

  // A new history entry (a selection, a step, a trace) hears about the scene it shows, even when nothing moved.
  useEffect(() => {
    if (ready) scheduleSettle();
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [selected, selectedEdge, trace, mode, expandedState]);

  // ---- Interaction ------------------------------------------------------------------

  const toggle = useCallback(
    (id: string, lid: string = id) => {
      if (id === goal || inputsOf(id).length === 0) return;
      userMoved.current = true;
      focusHeld.current = false;
      onUserMoveRef.current?.();
      pinRef.current = lid;
      const opening = !expanded.has(id);
      if (opening) {
        askCamera((l) => {
          const fresh = [...l.boxes.keys()].filter((x) => !committed.current?.layout.boxes.has(x));
          const at = l.boxes.has(lid) ? lid : id;
          return revealFn([at, ...fresh], at)(l);
        }, true);
      } else pendingCamera.current = null;
      if (derived) {
        setFlips((prev) => {
          const ids = new Set(prev.echo === echo ? prev.ids : []);
          ids.has(id) ? ids.delete(id) : ids.add(id);
          return { echo, ids };
        });
        return;
      }
      setExpanded((prev) => {
        const next = new Set(prev);
        if (next.has(id)) next.delete(id);
        else next.add(id);
        return next;
      });
    },
    [goal, graph, within, expanded, derived, echo, askCamera, revealFn],
  );

  const walkTo = (from: string, key: WalkKey) => walkStep({ boxes: layout.boxes, rank: layout.rank, edges: built.skeleton }, from, key);

  /** Down from a folded result: open it, and go to its first input. */
  const openFirstInput = (id: string, lid: string): string | null => {
    const first = inputsOf(id)[0]?.to;
    if (!first) return null;
    if (!expanded.has(id)) toggle(id, lid);
    walkOnly.current = true;
    return first;
  };

  const onCardKey = (lid: string, event: React.KeyboardEvent) => {
    const id = recordOf(lid);
    const onOpen = (event.target as Element).classList?.contains("card__open");
    if (!onOpen) return;
    if (event.key.startsWith("Arrow")) {
      event.preventDefault();
      const next = walkTo(lid, event.key as WalkKey);
      if (!next) return;
      setFocusId(next);
      requestAnimationFrame(() => cardEls.current.get(next)?.querySelector<HTMLElement>(".card__open")?.focus({ preventScroll: true }));
      if (selected) {
        walkLid.current = next;
        walkOnly.current = true;
        (props.onWalk ?? onSelect)(recordOf(next));
      } else {
        const v = revealFn([next], next)(layout);
        if (v) moveCamera(v, true, CAMERA_MS);
      }
    } else if (event.key === " " || (event.key === "Enter" && id === selected)) {
      // Space, or Enter on the selected card, opens the inputs; Enter on another card selects it.
      event.preventDefault();
      event.stopPropagation();
      toggle(id, lid);
    } else if (event.key.toLowerCase() === "t" && !event.metaKey && !event.ctrlKey && !event.altKey) {
      event.preventDefault();
      onTrace(id);
    }
  };

  /** Show all branches remembers what it replaced; Collapse puts it back, order and camera included. */
  const allHome = useRef<{ expanded: Set<string>; layout: Layout | null; view: View } | null>(null);
  // Another goal starts afresh: there is nothing to put back.
  useEffect(() => {
    allHome.current = null;
  }, [goal]);

  /** One quiet line in the strip under the canvas: it covers nothing and goes when the pointer does. */
  const showCaption = (text: string) => {
    const el = props.captionRef?.current;
    if (!el) return;
    el.textContent = text;
    el.hidden = !text;
  };
  /** Under the pointer or keyboard focus, a tile says its full title and what the Lean holds of it. */
  const captionTile = (lid: string | null) => {
    if (!lid || repRef.current !== "compact") return showCaption("");
    const el = cardEls.current.get(lid);
    const id = recordOf(lid);
    const node = fullGraph.nodes.get(id);
    const mark = node && props.statusOf?.(id, node);
    showCaption([el?.dataset.full, node?.leanNote, mark && markWords(mark)].filter(Boolean).join(". "));
  };
  const setHovered = (lid: string | null) => {
    setHover(lid);
    captionTile(lid);
    onHover?.(lid ? recordOf(lid) : null);
  };
  const hoverRec = hover ? recordOf(hover) : null;

  // A line under the pointer lights, and the caption names it. Nothing opens over the map.
  const nameOf = (id: string) => tileTitle(id, fullGraph.nodes.get(id)?.label ?? id);
  const enterEdge = (key: string) => {
    setHoverEdge(key);
    if (key.startsWith("bus:")) {
      const parent = key.slice(4);
      const n = built.skeleton.filter((e) => e.from === parent && e.kind === "supports").length;
      showCaption(`${nameOf(recordOf(parent))} uses ${n === 1 ? "one step" : `${n} steps`} directly`);
      return;
    }
    const e = edgeByKey.get(edgeKeyOf(key));
    // A line that closes up a lens is no recorded relation, so there is nothing to name.
    showCaption(e ? (e.note ?? relationPhrase(e.kind, nameOf(e.from), nameOf(e.to))) : "");
  };
  const leaveEdge = () => {
    setHoverEdge(null);
    showCaption("");
  };
  // Premise tags: pointing at one names the relation and tints every tag of the same assumption.
  const [hoverTag, setHoverTag] = useState<string | null>(null);
  const enterTag = (e: ArgEdge) => {
    setHoverTag(e.to);
    showCaption(relationPhrase(e.kind, nameOf(e.from), nameOf(e.to)));
  };
  const leaveTag = () => {
    setHoverTag(null);
    showCaption("");
  };
  const tagClass = (e: ThroughEdge) => {
    const parts = ["tag"];
    if (hoverTag === e.to) parts.push("is-hover");
    if (selected === e.to || selectedEdge === e.key) parts.push("is-selected");
    if ((litOn && traced?.has(e.from) && traced.has(e.to)) || (litIds?.has(e.from) && litIds.has(e.to))) parts.push("is-lit");
    // A passage's assumption is drawn only as these tags: they carry its outline.
    if (litIds?.has(e.to)) parts.push("is-passage");
    return parts.join(" ");
  };

  // ---- Light ------------------------------------------------------------------------

  const edgeByKey = useMemo(() => new Map(fullGraph.edges.map((e) => [e.key, e])), [fullGraph]);

  const hoverTouch = useMemo(() => {
    if (!hoverEdge) return null;
    if (hoverEdge.startsWith("bus:")) {
      const parent = hoverEdge.slice(4);
      const ids = new Set([parent]);
      const keys = new Set<string>();
      for (const e of built.skeleton)
        if (e.from === parent && e.kind === "supports") {
          ids.add(e.to);
          keys.add(e.key);
        }
      return { ids, keys };
    }
    const e = built.skeleton.find((x) => x.key === hoverEdge);
    return e ? { ids: new Set([e.from, e.to]), keys: new Set([e.key]) } : null;
  }, [hoverEdge, built, edgeByKey]);

  const near = useMemo(() => {
    const id = selected;
    if (!id || !hasRec(layout, id)) return null;
    const mine = new Set(lidsOf(layout, id));
    const set = new Set(mine);
    for (const e of built.skeleton) {
      if (mine.has(e.from)) set.add(e.to);
      if (mine.has(e.to)) set.add(e.from);
    }
    return set;
  }, [selected, built, layout]);

  const litKeys = useMemo(() => {
    if (!traced) return new Set<string>();
    return new Set(built.skeleton.filter((e) => traced.has(recordOf(e.from)) && traced.has(recordOf(e.to))).map((e) => e.key));
  }, [traced, built]);

  /** The selection's inputs and one route up to the goal: the records and lines that light with it. */
  const selectionRoute = useMemo(() => {
    const ids = new Set<string>();
    const keys = new Set<string>();
    if (!selected || traced || edgeObj) return { ids, keys };
    const mine = lidsOf(layout, selected);
    const start = walkLid.current && mine.includes(walkLid.current) ? [walkLid.current] : mine;
    for (const e of built.skeleton)
      if (mine.includes(e.from)) {
        ids.add(e.to);
        keys.add(e.key);
      }
    // Breadth first over the drawn lines, so every step of the route is a line on the map.
    const via = new Map<string, EngineEdge | null>(start.map((lid) => [lid, null]));
    const queue = [...start];
    while (queue.length && !via.has(goal)) {
      const at = queue.shift()!;
      for (const e of built.skeleton)
        if (e.to === at && !via.has(e.from)) {
          via.set(e.from, e);
          queue.push(e.from);
        }
    }
    for (let e = via.get(goal); e; e = via.get(e.to)) {
      ids.add(e.from);
      keys.add(e.key);
    }
    return { ids, keys };
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [selected, traced, edgeObj, layout, built, goal]);

  /** Lines between two records of the passage being read, and the selection's own. */
  const passageKeys = useMemo(() => {
    const keys = new Set(selectionRoute.keys);
    if (litIds) for (const e of built.skeleton) if (litIds.has(recordOf(e.from)) && litIds.has(recordOf(e.to))) keys.add(e.key);
    return keys;
  }, [litIds, built, selectionRoute]);

  const drawTiming = useMemo(() => {
    if (!litKeys.size || !selected || !trace) return new Map<string, { delay: number; dur: number; from: "start" | "end" }>();
    return traceTiming(
      built.skeleton.filter((e) => litKeys.has(e.key)),
      layout.rank,
      pick(layout, selected) ?? selected,
      trace,
    );
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [litKeys, trace, selected]);

  const traceKey = `${selected ?? ""}|${trace ?? ""}|${goal}`;
  // The route lights once the cards the trace unfolds have settled: one action, then the next.
  const [litShown, setLitShown] = useState<string | null>(null);
  const traceReady = !!traced && [...traced].every((id) => hasRec(layout, id) || graph.nodes.get(id)?.kind === "assumption") && !moving && !built.provisional;
  useEffect(() => {
    if (!traced) setLitShown(null);
    else if (traceReady) setLitShown(traceKey);
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [traced, traceReady]);
  const litOn = !!traced && litShown === traceKey;

  const echoOn = compact && (echo?.size ?? 0) > 0;
  const previewOn = !!preview && preview.size > 0;
  /** Previewed records this main result's argument cannot draw (the reveal opens every other one). */
  const previewOutside = useMemo(() => (preview ? [...preview].filter((id) => fullGraph.nodes.has(id) && !goalReach.has(id)) : []), [preview, goalReach, fullGraph]);

  const cardClass = (lid: string, node: ArgNode, leaf: boolean): string => {
    const id = recordOf(lid);
    const parts = ["card", `card--${node.kind}`];
    if (lid === goal) parts.push("card--root");
    if (lid !== id) parts.push("card--clone");
    if (leaf && lid !== goal) parts.push("card--leaf");
    if (id === selected) parts.push("is-selected");
    if (id === hoverRec || hoverTouch?.ids.has(lid)) parts.push("is-hover");
    const holdsTag = (rec: string) => !!tagsOf(rec).length && (tagsOf(rec).some((e) => e.to === selected) || (!!edgeObj && edgeObj.kind === "assumes" && edgeObj.from === rec));
    if (edgeObj && (edgeObj.from === id || edgeObj.to === id)) parts.push("is-edge-end");
    if (traced && litOn) parts.push(traced.has(id) ? "is-lit" : "is-quiet");
    else if (edgeObj) parts.push(edgeObj.from === id || edgeObj.to === id ? "" : "is-quiet");
    else if (near && id !== selected) parts.push(selectionRoute.ids.has(lid) ? "is-route" : near.has(lid) ? "is-near" : "is-quiet");
    else if (selected && !near && tagHolders.has(selected)) parts.push(holdsTag(id) ? "is-near" : "is-quiet");
    if (echoOn) parts.push(echo!.has(id) ? "is-echo" : within ? "" : "is-quiet");
    if (previewOn && preview!.has(id)) parts.push("is-preview");
    if (litIds?.has(id)) parts.push("is-passage");
    if (props.coverage && id !== goal && !props.coverage.has(id)) parts.push("is-elsewhere");
    if (exitShown.has(lid)) parts.push("is-exiting");
    return parts.filter(Boolean).join(" ");
  };

  const baseDim = litOn || !!edgeObj || (echoOn && !within);
  const emphasised = useMemo(() => {
    const keys = new Set<string>();
    const touch = (id: string | null | undefined) => {
      if (!id) return;
      for (const e of built.skeleton) if (e.from === id || e.to === id) keys.add(e.key);
    };
    if (!traced && selected) for (const lid of lidsOf(layout, selected)) touch(lid);
    touch(hover);
    for (const k of passageKeys) keys.delete(k);
    hoverTouch?.keys.forEach((k) => keys.add(k));
    return keys;
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [built, selected, hover, hoverTouch, traced, passageKeys]);

  const roving = focusId && layout.boxes.has(focusId) ? focusId : (selected && pick(layout, selected)) || goal;
  const bounds = layoutBounds(layout);

  const cardIds = [...layout.boxes.keys(), ...[...exitShown].filter((id) => !layout.boxes.has(id))];

  // Relations in the drawn scope that the simplified drawing leaves out.
  const hiddenEdges = useMemo(() => [...built.implied].map((k) => edgeByKey.get(k)).filter((e): e is ArgEdge => !!e), [built.implied, edgeByKey]);

  const showChips = !compact && mode === "steps";
  const chipClick = (side: Side) => {
    const ids = chips.current.ids[side];
    if (!ids.length) return;
    fitActive.current = false;
    userMovedSinceAsk.current = true;
    focusHeld.current = false;
    onUserMoveRef.current?.();
    moveCamera(panToward(side, ids, builtRef.current.layout.boxes, viewRef.current, viewport()), true, CAMERA_MS);
  };

  const kindOf = (key: string) => built.plan.edges.get(key)?.kind ?? "supports";

  // The entrance: the first row left to right, and the band its lines draw through.
  const enterOrder = useMemo(() => {
    const ids = built.skeleton.filter((e) => e.from === goal).map((e) => e.to).filter((id) => layout.boxes.has(id));
    ids.sort((a, b) => layout.boxes.get(a)!.x - layout.boxes.get(b)!.x);
    return new Map(ids.map((id, i) => [id, i]));
  }, [built, layout, goal]);
  const enterMask = useMemo(() => {
    const root = layout.boxes.get(goal);
    if (!root || !enterOrder.size) return null;
    let bottom = root.y + root.h;
    for (const id of enterOrder.keys()) bottom = Math.max(bottom, layout.boxes.get(id)!.y);
    const b = layoutBounds(layout);
    return { x0: b.x0 - 50, x1: b.x1 + 50, y0: root.y + root.h - 2, y1: bottom + 2 };
  }, [layout, goal, enterOrder]);

  // New overlay elements need their geometry at once; titles are fitted again when the cards change.
  useLayoutEffect(() => {
    applyLines();
    if (!motion.current && lastRouted.current) {
      const all = new Map<string, Rect>();
      for (const [id, s] of shown.current) all.set(id, s.rect);
      writePaths(lastRouted.current, all, 1, 1);
    }
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [built, emphasised, passageKeys, litOn, litKeys, edgeObj, exiting, exitCleared, props.sectionOf]);

  return (
    <div
      ref={wrapRef}
      className={`tree${compact ? " tree--compact" : ""}${rootW < 700 ? " tree--narrow" : ""}${moving ? " tree--moving" : ""}${traced ? " tree--traced" : ""}${entering ? " tree--entering" : ""}${!framed && !compact ? " tree--unframed" : ""}${baseDim ? " tree--dim" : ""}${reduced ? " tree--reduced" : ""}`}
      data-mode={mode}
      data-dense={dense || undefined}
      data-lit-some={dense && litIds ? "" : undefined}
      data-world-text={props.worldText || undefined}
      style={{ ["--tree-link-end" as string]: `url(#${uid}-link-end)` }}
      onPointerLeave={() => {
        setHover(null);
        setHoverEdge(null);
        setHoverTag(null);
        setCardTip(null);
        showCaption("");
        onHover?.(null);
      }}
    >
      {cardTip && (
        <div id={`${uid}-card-tip`} role="tooltip" className="tree__card-tip" data-below={cardTip.below || undefined}
          style={{ left: cardTip.x, top: cardTip.y, width: cardTip.width, ["--card-tone" as string]: cardTip.tone }}>
          {cardTip.label && <span className="tree__card-tip-label">{cardTip.label}</span>}
          <strong>{cardTip.title}</strong>
          {cardTip.topic && <span className="tree__card-tip-topic">{cardTip.topic}</span>}
          {cardTip.names.map((name) => <code key={name}><LeanName name={name} /></code>)}
        </div>
      )}
      <div ref={worldRef} className="tree__world" style={{ width: Math.max(1, bounds.x1), height: Math.max(1, bounds.y1) }}>
        <svg className="tree__links" width={1} height={1} aria-hidden="true">
          <defs>
            <marker id={`${uid}-link-end`} markerWidth="2" markerHeight="2" refX="1" refY="1">
              <circle cx="1" cy="1" r="0.5" fill="context-stroke" />
            </marker>
          </defs>
          {entering && enterMask && (
            <defs>
              <mask id={`${uid}-enter`} maskUnits="userSpaceOnUse" x={-100000} y={-100000} width={200000} height={200000}>
                <rect x={-100000} y={-100000} width={200000} height={200000} fill="#fff" />
                {/* The first row's lines draw upward into the plate: this cover shrinks toward the row. */}
                <rect className="enter-cover" x={enterMask.x0} y={enterMask.y0} width={enterMask.x1 - enterMask.x0} height={enterMask.y1 - enterMask.y0} fill="#000" />
              </mask>
            </defs>
          )}
          <g className="links" mask={entering && enterMask ? `url(#${uid}-enter)` : undefined}>
            {[...built.plan.buses.keys()].map((parent) => (
              <g key={parent}>
                <path ref={pathRef(`buscase:${parent}`)} className="casing" />
                <path ref={pathRef(`bus:${parent}`)} className="link link--supports" />
                <path ref={pathRef(`busf:${parent}`)} className="link link--supports" />
              </g>
            ))}
            {[...built.plan.edges.values()]
              .filter((pe) => !pe.bus)
              .map((pe) => (
                <g key={pe.key}>
                  <path ref={pathRef(`case:${pe.key}`)} className="casing" />
                  <path ref={pathRef(`edge:${pe.key}`)} className={`link link--${pe.kind}${pe.unroutable ? " link--unroutable" : ""}`} data-unroutable={pe.unroutable || undefined} />
                </g>
              ))}
            {ghostsAndFresh.ghosts.map((g) => (
              <path key={g.key} ref={pathRef(`ghost:${g.key}`)} className={`link link--${g.kind} link--ghost`} />
            ))}
          </g>
          <g className="links-over">
            {[...emphasised]
              .filter((k) => built.plan.edges.has(k) && !(litOn && litKeys.has(k)))
              .map((k) => (
                <path key={k} ref={pathRef(`ov:${k}`)} className={`link link--${kindOf(k)} link--near`} />
              ))}
          </g>
          <g className="links-lit" key={traceKey}>
            {litOn && !reduced && (
              <defs>
                {[...litKeys].map((k, i) => {
                  const t = drawTiming.get(k) ?? { delay: 0, dur: 240, from: "start" as const };
                  return (
                    <mask key={k} id={`${uid}-m${i}`} maskUnits="userSpaceOnUse" x={-100000} y={-100000} width={200000} height={200000}>
                      <path
                        ref={pathRef(`mask:${k}`)}
                        pathLength={1}
                        className={`lit-mask lit-mask--${t.from}`}
                        style={{ ["--d" as string]: `${t.delay}ms`, ["--dur" as string]: `${t.dur}ms` }}
                      />
                    </mask>
                  );
                })}
              </defs>
            )}
            {[...(litOn ? litKeys : [])].map((k, i) => (
              <g key={k} mask={reduced ? undefined : `url(#${uid}-m${i})`}>
                <path ref={pathRef(`litcase:${k}`)} className="casing casing--lit" />
                <path ref={pathRef(`lit:${k}`)} className={`link link--${kindOf(k)} link--lit`} />
              </g>
            ))}
          </g>
          <g className="links-passage">
            {[...passageKeys]
              .filter((k) => built.plan.edges.has(k))
              .map((k) => (
                <g key={k}>
                  <path ref={pathRef(`plitcase:${k}`)} className="casing casing--lit" />
                  <path ref={pathRef(`plit:${k}`)} className={`link link--${kindOf(k)} link--lit`} />
                </g>
              ))}
          </g>
          {edgeObj && built.plan.edges.has(edgeObj.key) && (
            <g className="links-sel">
              <path ref={pathRef(`sel:${edgeObj.key}`)} className={`link link--${edgeObj.kind} link--lit link--selected`} />
            </g>
          )}
          <g className="hits">
            {[...built.plan.edges.values()]
              .sort((a, b) => Number(a.bus) - Number(b.bus))
              .map((pe) => (
                <path
                  key={pe.key}
                  ref={pathRef(`hit:${pe.key}`)}
                  className="hit"
                  onPointerEnter={() => enterEdge(pe.key)}
                  onPointerLeave={leaveEdge}
                  onClick={(event) => {
                    event.stopPropagation();
                    showCaption("");
                    // A line that closes up a lens is no recorded step: it opens the record that uses.
                    if (onEdgeSelect && edgeByKey.has(edgeKeyOf(pe.key))) onEdgeSelect(edgeKeyOf(pe.key));
                    else onSelect(recordOf(pe.from));
                  }}
                />
              ))}
            {[...built.plan.buses.keys()].map((parent) => (
              <path
                key={parent}
                ref={pathRef(`hitstem:${parent}`)}
                className="hit"
                onPointerEnter={() => enterEdge(`bus:${parent}`)}
                onPointerLeave={leaveEdge}
                onClick={(event) => {
                  event.stopPropagation();
                  showCaption("");
                  onSelect(recordOf(parent));
                }}
              />
            ))}
          </g>
        </svg>
        {cardIds.map((lid) => {
          const id = recordOf(lid);
          const node = graph.nodes.get(id) ?? fullGraph.nodes.get(id)!;
          const uses = inputsOf(id);
          const tags = tagsOf(id);
          const isRoot = lid === goal;
          const clone = lid !== id;
          const open = expanded.has(id);
          const leaf = uses.length === 0;
          const tab = lid === roving ? 0 : -1;
          const lean = hasLean(id, node);
          const section = lens ? props.sectionOf?.get(id) : undefined;
          // Plain words wherever they exist: a raw name shows only where nothing better does.
          const { tile, lean: tileLean, fullTitle, kicker: printed } = cardTileText(id, node);
          const kicker = dense && !isRoot ? printed : undefined;
          const usedBy = built.shared.get(id) ?? 0;
          const mark = props.statusOf?.(id, node) ?? null;
          return (
            <div
              key={lid}
              ref={cardRef(lid)}
              data-card={lid}
              data-record={id}
              data-region={node.region}
              data-slot={node.origin.slot}
              data-kind={node.kind}
              data-full={fullTitle}
              data-section={section ?? undefined}
              data-shape={mark?.shape}
              data-lean={mark && leanFill(mark) !== "none" ? leanFill(mark) : undefined}
              data-toned={dense && toneOfCard.get(lid) ? (toneOfCard.get(lid)!.own ? "" : "inherited") : undefined}
              data-topic-tone={toneNumber(toneOfCard.get(lid)?.tone)}
              className={cardClass(lid, node, leaf)}
              style={{ ["--card-tone" as string]: dense ? toneOfCard.get(lid)?.tone : undefined, width: layout.boxes.get(lid)?.w ?? shown.current.get(lid)?.rect.w ?? 176, height: dense ? layout.boxes.get(lid)?.h : undefined, ["--rank" as string]: layout.rank.get(lid) ?? 0, ["--enter-i" as string]: enterOrder.get(lid) ?? 0 }}
              role="group"
              aria-label={`${fullTitle}, ${kindName(node.kind)}${clone ? `, drawn once under each of the ${usedBy} steps that use it` : ""}${mark ? `, ${markWords(mark)}` : lean ? ", linked to Lean" : ""}`}
              onClick={(event) => {
                if ((event.target as Element).closest?.(".card__inputs, .card__usedby, .tag, a")) return;
                walkLid.current = lid;
                onSelect(id);
              }}
              onKeyDown={(event) => onCardKey(lid, event)}
              onFocus={(event) => {
                setFocusId(lid);
                // A click also focuses the card; only the keyboard's focus names it, because a pointer that left must take the name with it.
                if ((event.target as HTMLElement).matches?.(":focus-visible")) {
                  captionTile(lid);
                  showCardTip(lid, event.currentTarget);
                }
              }}
              onBlur={() => {
                showCaption("");
                setCardTip(null);
              }}
              onKeyDownCapture={(event) => { if (event.key === "Escape") setCardTip(null); }}
              onPointerEnter={(event) => {
                setHovered(lid);
                showCardTip(lid, event.currentTarget);
              }}
              onPointerLeave={() => {
                setHovered(null);
                setCardTip(null);
              }}
            >
              <div className="card__full">
                {node.kind !== "claim" && (
                  <p className="card__head">
                    <span className="caps card__kind">{kindName(node.kind)}</span>
                  </p>
                )}
                <button
                  type="button"
                  className={`card__open${isRoot ? " plate__title" : ""}`}
                  tabIndex={tab}
                  aria-pressed={id === selected}
                  aria-label={`Open ${fullTitle}`}
                  aria-describedby={cardTip?.lid === lid ? `${uid}-card-tip` : undefined}
                >
                  <span className={`card__title${tileLean ? " lean" : ""}`}>{tileLean ? <LeanName name={node.label} /> : node.kind === "declaration" ? tile : fullTitle}</span>
                  {node.status === "open" && <span className="card__status"> (unresolved)</span>}
                </button>
                {tags.length > 0 && (
                  <div className="card__tags">
                    <span className="card__tagword">Assumes</span>
                    {tags.map((e) => (
                      <button
                        key={e.key}
                        type="button"
                        className={tagClass(e)}
                        tabIndex={tab}
                        aria-label={`Explicit assumption: ${nameOf(id)} assumes ${nameOf(e.to)}. Open the step.`}
                        onClick={(event) => {
                          event.stopPropagation();
                          showCaption("");
                          if (onEdgeSelect && edgeByKey.has(e.key)) onEdgeSelect(e.key);
                          else onSelect(e.to);
                        }}
                        onPointerEnter={() => enterTag(e)}
                        onPointerLeave={leaveTag}
                        onFocus={() => enterTag(e)}
                        onBlur={leaveTag}
                      >
                        {tagTitle(tags, e, (x) => tileTitle(x, graph.nodes.get(x)?.label ?? x))}
                      </button>
                    ))}
                  </div>
                )}
                {isRoot && !compact ? (
                  rootContent && <div className="card__theorem card__body">{rootContent}</div>
                ) : (
                  <div className="card__foot">
                    {uses.length > 0 && !isRoot ? (
                      <button
                        type="button"
                        className={`card__inputs${open ? " is-open" : ""}`}
                        aria-expanded={open}
                        aria-label={`${open ? "Hide" : "Show"} the ${uses.length} recorded ${uses.length === 1 ? "input" : "inputs"} of ${nameOf(id)}`}
                        tabIndex={tab}
                        onClick={(event) => {
                          event.stopPropagation();
                          toggle(id, lid);
                        }}
                      >
                        <svg viewBox="0 0 10 10" width="10" height="10" aria-hidden="true">
                          <path d="M2.5 3.5 L5 6.2 L7.5 3.5" fill="none" stroke="currentColor" strokeWidth="1.5" strokeLinecap="round" strokeLinejoin="round" />
                        </svg>
                        {uses.length} {uses.length === 1 ? "input" : "inputs"}
                      </button>
                    ) : null}
                    {clone && (
                      <button
                        type="button"
                        className="card__usedby"
                        tabIndex={tab}
                        aria-label={`Used by ${usedBy} steps on this map. Open ${nameOf(id)}`}
                        onClick={(event) => {
                          event.stopPropagation();
                          onSelect(id);
                        }}
                      >
                        Used by {usedBy}
                      </button>
                    )}
                    {section && <span className="card__sec">{section}</span>}
                  </div>
                )}
              </div>
              <div className="card__compact" aria-hidden="true">
                {isRoot && <span className="card__cmain">{props.rootKicker ?? "Main result"}</span>}
                {kicker && <span className="card__ckick">{kicker}</span>}
                <span className={`card__ctitle${tileLean ? " lean" : ""}`}>{tileLean ? <LeanName name={tile} camel /> : isRoot ? <WholeWords text={tile} /> : tile}</span>
                {section && <span className="card__csec">{section}</span>}
                {isRoot && rootExcerpt && (
                  <div ref={statementRef} className="card__cstatement">
                    {rootExcerpt}
                  </div>
                )}
              </div>
            </div>
          );
        })}
        <svg className="tree__heads" width={1} height={1} aria-hidden="true">
          <g className="heads">
            {[...built.plan.buses.keys()].map((parent) => (
              <path key={parent} ref={pathRef(`head:${parent}`)} className="head head--supports" />
            ))}
            {[...built.plan.edges.values()]
              .filter((pe) => !pe.bus && pe.arrow)
              .map((pe) => (
                <path key={pe.key} ref={pathRef(`ahead:${pe.key}`)} className={`head head--${pe.kind}`} />
              ))}
            {[...built.plan.edges.values()]
              .filter((pe) => pe.bus && edgeByKey.get(edgeKeyOf(pe.key))?.application)
              .map((pe) => (
                <path key={pe.key} ref={pathRef(`ring:${pe.key}`)} className="ring" />
              ))}
          </g>
          <g className="heads-over">
            {[...emphasised]
              .filter((k) => built.plan.edges.get(k)?.arrow && !(litOn && litKeys.has(k)))
              .map((k) => (
                <path key={k} ref={pathRef(`ovhead:${k}`)} className={`head head--${kindOf(k)} head--near`} />
              ))}
          </g>
          <g className="heads-lit" key={traceKey}>
            {[...(litOn ? litKeys : [])]
              .filter((k) => built.plan.edges.get(k)!.arrow)
              .map((k) => {
                const t = drawTiming.get(k) ?? { delay: 0, dur: 240, from: "start" as const };
                // The head appears when its line arrives (at its consumer end).
                const at = t.from === "start" ? t.delay + t.dur - 40 : t.delay;
                return <path key={k} ref={pathRef(`lithead:${k}`)} className={`head head--${kindOf(k)} head--lit`} style={{ ["--d" as string]: `${Math.max(0, at)}ms` }} />;
              })}
          </g>
          <g className="heads-passage">
            {[...passageKeys]
              .filter((k) => built.plan.edges.get(k)?.arrow)
              .map((k) => (
                <path key={k} ref={pathRef(`plithead:${k}`)} className={`head head--${kindOf(k)} head--lit`} />
              ))}
          </g>
          {edgeObj && built.plan.edges.get(edgeObj.key)?.arrow && <path ref={pathRef(`selhead:${edgeObj.key}`)} className={`head head--${edgeObj.kind} head--lit`} />}
        </svg>
      </div>

      <MapEdgeControls
        ref={controlsRef}
        showChips={showChips}
        showNotes={!compact && (previewOutside.length > 0 || built.plan.unroutable.length > 0)}
        notesHost={props.notesHost}
        insets={insets}
        notesRef={notesRef}
        outsideCount={previewOutside.length}
        unroutableCount={built.plan.unroutable.length}
        graph={fullGraph}
        hiddenEdges={hiddenEdges}
        onChip={chipClick}
        onChoose={(key) => (onEdgeSelect ? onEdgeSelect(key) : onSelect(edgeByKey.get(key)?.from ?? null))}
      />
    </div>
  );
});

interface ChipState {
  ids: Beyond;
  at: Record<Side, number | null>;
  notes: { x: number; top: boolean } | null;
}

function emptyChips(): ChipState {
  return { ids: { left: [], right: [], up: [], down: [] }, at: { left: null, right: null, up: null, down: null }, notes: null };
}

/** Only these screen-space controls rerender when the camera changes their positions. */
const MapEdgeControls = forwardRef<{ update(chips: ChipState): void }, {
  showChips: boolean;
  showNotes: boolean;
  insets: Insets;
  notesRef: RefObject<HTMLDivElement | null>;
  outsideCount: number;
  /** Edges the layered layout could not route (the graph had a cycle), drawn dashed and straight. */
  unroutableCount: number;
  graph: ArgGraph;
  hiddenEdges: readonly ArgEdge[];
  notesHost?: HTMLElement | null;
  onChip(side: Side): void;
  onChoose(key: string): void;
}>(function MapEdgeControls({ showChips, showNotes, insets, notesRef, outsideCount, unroutableCount, graph, hiddenEdges, notesHost, onChip, onChoose }, ref) {
  const [chips, setChips] = useState(emptyChips);
  useImperativeHandle(ref, () => ({ update: setChips }), []);
  return <>
    {notesHost ? createPortal(<SimplifiedMap graph={graph} hidden={hiddenEdges} onChoose={onChoose} />, notesHost) : null}
    {showChips && SIDES.map((side) => {
      if (!chips.ids[side].length || chips.at[side] === null) return null;
      const count = uniqueCount(chips.ids[side]);
      return <button
        key={side}
        type="button"
        className={`tree__ui tree__chip tree__chip--${side}`}
        style={chipStyle(side, insets, chips.at[side]!)}
        onClick={() => onChip(side)}
        aria-label={`Show ${count} more ${count === 1 ? "step" : "steps"} ${side === "up" ? "above" : side === "down" ? "below" : `to the ${side}`}`}
      >{chipText(side, count)}</button>;
    })}
    {showNotes && <div
      ref={notesRef}
      className={`tree__ui tree__notes${chips.notes?.top ? " tree__notes--top" : ""}`}
      style={chips.notes?.top ? { left: chips.notes.x, top: insets.top } : { left: chips.notes?.x ?? insets.left, bottom: insets.bottom }}
      onClick={(event) => event.stopPropagation()}
    >
      {outsideCount > 0 && <p className="tree__note" role="status">
        {outsideCount === 1 ? "1 linked step is not in the recorded argument for this main result" : `${outsideCount} linked steps are not in the recorded argument for this main result`}
      </p>}
      {unroutableCount > 0 && <p className="tree__note tree__note--unroutable" role="status" data-unroutable-count={unroutableCount}>
        {unroutableCount === 1
          ? "1 recorded relation could not be placed between rows; it is drawn as a straight dashed line without an arrowhead"
          : `${unroutableCount} recorded relations could not be placed between rows; they are drawn as straight dashed lines without arrowheads`}
      </p>}
    </div>}
  </>;
});

const uniqueCount = (lids: readonly string[]) => new Set(lids.map(recordOf)).size;

/** A tag shows the assumption's short name (the part before a colon); the full title is its accessible name and tooltip. */
function shortTitle(label: string): string {
  return label.split(/[:;]/)[0].trim();
}

/** Short titles on one card, unless two would read the same: then the full titles (clipped by width). */
function tagTitle(tags: readonly ThroughEdge[], e: ThroughEdge, label: (id: string) => string): string {
  const short = tags.map((t) => shortTitle(label(t.to)));
  if (new Set(short).size === short.length) return shortTitle(label(e.to));
  // "Scalar-value interface: Brownian space…" twice on one card: the part after the colon tells them apart.
  const full = label(e.to);
  const rest = full.includes(":") ? full.slice(full.indexOf(":") + 1).trim() : full;
  return rest.charAt(0).toUpperCase() + rest.slice(1);
}

function chipStyle(side: Side, insets: Insets, at: number): React.CSSProperties {
  if (side === "left") return { left: Math.max(4, insets.left - 12), top: at };
  if (side === "right") return { right: Math.max(4, insets.right - 12), top: at };
  if (side === "up") return { top: Math.max(4, insets.top - 12), left: at };
  return { bottom: insets.bottom + 4, left: at };
}

/** Region membership used for colour; re-exported for the page key. */
export { goalFor } from "./treeModel";
export { pathFromGoal };
// Kept for callers that draw a single arrowhead elsewhere.
export { arrowHead };

/**
 * A Lean name breaks after its dots and underscores, and, in a compact tile (`camel`),
 * also between camel-case words (LEAN_BREAK), never mid-word; copying it stays exact.
 */
function LeanName({ name, camel = false }: { name: string; camel?: boolean }) {
  const parts = name.split(camel ? LEAN_BREAK : /(?<=[._])/);
  return (
    <>
      {parts.map((part, i) => (
        <span key={i}>
          {part}
          {i < parts.length - 1 && <wbr />}
        </span>
      ))}
    </>
  );
}

/** One canvas for measuring titles; null where there is none (tests). */
let measureCtx: CanvasRenderingContext2D | null | undefined;
function measureContext(): CanvasRenderingContext2D | null {
  if (measureCtx !== undefined) return measureCtx;
  measureCtx = null;
  if (typeof navigator !== "undefined" && /jsdom/i.test(navigator.userAgent)) return measureCtx;
  try {
    measureCtx = document.createElement("canvas").getContext("2d");
  } catch {
    measureCtx = null;
  }
  return measureCtx;
}

/** A tile title's break pieces, measured at REF_PX in the title's own font, with a small allowance for the browser's rounding. */
function measureTitle(el: HTMLElement, label: string, kind: TitleKind): MeasuredTitle {
  const ctx = measureContext();
  const cs = getComputedStyle(el);
  const lean = kind === "lean";
  const allow = 1.04;
  const width = (text: string) => {
    if (!ctx) return text.length * REF_PX * (lean ? 0.6 : 0.52);
    ctx.font = `${cs.fontStyle} ${cs.fontWeight} ${REF_PX}px ${cs.fontFamily}`;
    return ctx.measureText(text).width * allow;
  };
  const space = width(" ");
  return {
    pieces: titlePieces(label, lean, kind === "root").map((p, i) => ({ w: width(p.text), gap: i > 0 && p.space ? space : 0, text: p.text })),
    ellipsis: width("…"),
  };
}

/** What a card shows: its tile title, whether that is a Lean name, its full title, and its printed name. */
export function cardTileText(id: string, node: ArgNode): { tile: string; lean: boolean; fullTitle: string; kicker?: string } {
  const plainTitle = node.tile ?? tileTitle(id, "");
  const lean = node.kind === "declaration" && !(node.tilePlain ?? plainTitle);
  const recordTitle = graphRecordTitle(id);
  const fullTitle = recordTitle ?? (node.kind === "declaration" ? plainTitle || node.label : node.label);
  const tile = node.kind === "declaration" ? plainTitle || node.label.slice(node.label.lastIndexOf(".") + 1) : recordTitle ?? tileTitle(id, node.label);
  return { tile, lean, fullTitle, kicker: node.kind === "declaration" ? undefined : resultKicker(node.label, tile) };
}

/** Title widths measured before a card is drawn, in the overview's bold sans, for sizing tiles. */
const labelWidths = new Map<string, MeasuredTitle>();
function measureLabel(label: string, kind: TitleKind): MeasuredTitle {
  const key = `${kind}|${label}`;
  const cached = labelWidths.get(key);
  if (cached) return cached;
  const ctx = measureContext();
  const root = typeof document !== "undefined" ? getComputedStyle(document.documentElement) : null;
  const family = (kind === "lean" ? root?.getPropertyValue("--font-mono") : root?.getPropertyValue("--font-sans"))?.trim() || (kind === "lean" ? "monospace" : "sans-serif");
  const lean = kind === "lean";
  const width = (text: string) => {
    if (!ctx) return text.length * REF_PX * (lean ? 0.6 : 0.56);
    ctx.font = `normal ${lean ? 400 : 600} ${REF_PX}px ${family}`;
    return ctx.measureText(text).width * 1.04;
  };
  const space = width(" ");
  const out: MeasuredTitle = {
    pieces: titlePieces(label, lean).map((p, i) => ({ w: width(p.text), gap: i > 0 && p.space ? space : 0, text: p.text })),
    ellipsis: width("…"),
  };
  labelWidths.set(key, out);
  return out;
}

/** The plate's title breaks between words only: a hyphenated word ("zero-temperature") stays on one line. */
function WholeWords({ text }: { text: string }) {
  return (
    <>
      {text.split(/(\S+-\S+)/).map((part, i) =>
        i % 2 ? (
          <span key={i} className="card__nobreak">
            {part}
          </span>
        ) : (
          part
        ),
      )}
    </>
  );
}


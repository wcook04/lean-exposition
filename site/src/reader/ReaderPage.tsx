// The paper reader: one account at its reading measure, with the proof on the page facing
// it. Four verbs run the page (reading-model.md). Follow: the reading line picks the
// statement under it, which takes the highlighter at once, and once it has held the line
// for a moment its card lights on the graph. Point: a tied statement reacts to the pointer
// or to focus, its card lights, and a line under the graph names it. Open: a click pins it
// and its Lean rises over the graph, as one history entry whose address names the record
// and the statement. Back: the browser's own, to the same pixel.
//
// Scrolling writes attributes (statements.ts) and signals (page/signal.ts). The reader
// subscribes to the automatic pane mode, and small components read the other details.
// A chosen treatment elsewhere still opens as a visit over the paper, which stays where it was.

import site from "@instance/site";
import { startTransition, Suspense, useCallback, useEffect, useLayoutEffect, useMemo, useRef, useState, useSyncExternalStore } from "react";
import type { Alignment } from "../api/lean";
import type { Stage } from "../api/types";
import { describeError, loadPaperStructure, useEdition, useResource } from "../app/data";
import { navigate, parseRoute, routeHref, walkEntry, type Route } from "../app/router";
import { PAPER_NAMES, STAGE_ORDER } from "../app/papers";
import { prefersReducedMotion } from "../app/theme";
import { hostLean, type LeanWalk } from "../lean/walk";
import { INPUT, restoreScroll } from "../app/restore";
import { arrivedBy, entryKey, namePlace, onLeave, readEntry, writeEntry } from "../app/trail";
import { mainGoal, sectionLabel } from "../map/TheoremPlate";
import { paperAlignmentResource, shortTitle } from "../compare/useAlignment";
import { graphRecordTitle } from "../compare/useAlignment";
import { declTitle } from "../model/declTitle";
import { code, lazyCode } from "../app/code";
import { adaptedDisclosureHtml, loadDocument, useDocument, type LoadedDocument } from "./documents";
import { PaperBody, type BodyHandle, type Links } from "./page/PaperBody";
import { Inspector, type InspectorTarget } from "./page/Inspector";
import { Chooser } from "./page/Chooser";
import { Visit } from "./page/Visit";
import { Modal } from "./page/Modal";
import { OutlineColumn, PdfLink, Sections } from "./page/Outline";
import { PAPER_PDFS } from "virtual:paper-pdfs";
import { GraphBoundary } from "../map/GraphBoundary";
import type { HeldParagraph, PaneHover } from "./page/MapPane";
import { PaperSplit } from "./page/PaperSplit";
import type { PaperReferenceProps, PaperReferenceTarget } from "./page/PhraseCard";
import type { PaneMode } from "./page/ModeToggle";
import { applyTones, readTones } from "./page/panePrefs";
import { PaneClose, RightSheet } from "./page/RightSheet";
import { HeldBar } from "./page/HeldBar";
import { READER_HINT } from "./skeleton";
import { FOLLOW_HOLD, paneForStatement, pdfReadingAt, POINT_DWELL, type Followed, type Pin, type Pointed, type ReaderSignals } from "./page/rightPage";
import { Signal, useSignal } from "./page/signal";
import { Statements } from "./page/statements";
import { hasOpeningMap, inspectionTarget, linkPreview, samePreview, stepTarget, type GraphInspection, type LinkPreview, type Side, type StepFrom } from "./page/nextLink";
import { ReaderSkeleton, useFirstScreenDone } from "./skeletonView";
import { declLight } from "./page/PhraseCard";
import { isPhraseLayer, isPhraseRecord, leanTruth, PHRASE_RECORD, phraseTitle, statementFor, statementOf, stepFrom, type TieModel } from "./ties";
import {
  chainOf,
  companionAnchor,
  firstPassageFor,
  outlineOf,
  outlineTieCounts,
  partsOfLines,
  passagesBetween,
  resolveAnchor,
  resolveAt,
  resolveBeside,
  sectionNumber,
  sectionTitleIn,
  selectionSpan,
  statusWords,
  subjectPlace,
  type Destination,
  type OutlineEntry,
  type Structures,
} from "./page/model";
import {
  blockAtLine,
  existingHistoryKey,
  historyKey,
  loadPosition,
  partIdOf,
  partOfPosition,
  patchHistoryState,
  restoreKey,
  savePosition,
  scrollForPosition,
  statementLine,
  visitOrigin,
  type ReadingPosition,
  type VisitOrigin,
} from "./page/position";
import { PDF_FIT, PdfView, PdfZoom, atOnPage, loadPdfMarks, pageAtByte, pdfLocationAtByte, type PdfLocation, type PdfMarks, type PdfViewHandle, type PdfZoomState } from "./pdf/PdfView";
import "./reader-content.css";
import "./reader-page.css";
import "./phrases.css";
import { useTopicColours } from "./topicColours";
import { lineInView, ADAPTED, carryPlace, clearPlace, counterpart, editionSide, loadChanges, takePlace, type ChangeMap } from "./adapted/changes";
import "./adapted/adapted.css";
// It sets the columns the page opens in, so it cannot wait for the pane's own code.
import "./page/map-pane.css";

// The pane and the map engine arrive after the paper has painted.
const mapPane = code(() => import("./page/MapPane"));
const MapPane = lazyCode(mapPane, (m) => m.MapPane);
// Beside the paper the pane is part of the page, so its code starts with the page's.
if (window.matchMedia?.("(min-width: 1024px)").matches) mapPane.start();

type ReadRoute = Extract<Route, { view: "read" }>;
type ReferenceOrigin =
  | { format: "text"; position: ReadingPosition }
  | { format: "pdf"; position: PdfLocation; inset: number; x: number; scrolled: boolean };

type PaperReferenceTargets = NonNullable<PaperReferenceProps["referenceTargets"]>;

/** Turn a shared paper target into a reading position. An in-app choice still pins it. */
function followSharedTarget(route: ReadRoute, loaded: LoadedDocument): ReadRoute {
  const { ties, paper } = loaded;
  if (!route.node && !route.decl) return route;
  const named = statementFor(ties, route.node, route.at);
  const declaration = route.decl && ties.order.find((index) => {
    const tie = ties.index.ties[index];
    return tie.name === route.decl && (!route.declModule || tie.module === route.declModule);
  });
  if (route.decl && typeof declaration !== "number") return route;
  const tie = typeof declaration === "number" ? declaration : named;
  const block = route.node ? ties.index.canonical?.[route.node] : undefined;
  const at = tie !== null ? ties.index.ties[tie].at : route.at ?? (block ? `b${block[1]}-${block[2]}` : undefined);
  const anchor = route.anchor ?? (!at && route.node ? firstPassageFor(paper.structure, [route.node]) ?? undefined : undefined);
  return { ...route, at, anchor, node: undefined, decl: undefined, declModule: undefined };
}

export function ReaderPage({ route }: { route: ReadRoute }) {
  const loaded = useDocument(route.stage);
  // The other accounts' structures name destinations; the paper never waits for them.
  const others = useResource<Structures>("reader:structures", () =>
    Promise.all(STAGE_ORDER.map((s) => loadPaperStructure(s).then((structure) => [s, structure] as const))).then(
      (pairs) => Object.fromEntries(pairs) as Structures,
    ),
  );
  const own = loaded.status === "ready" && loaded.value.paper.stage === route.stage ? loaded.value.paper.structure : null;
  const othersValue = others.status === "ready" ? others.value : null;
  const structures = useMemo<Structures>(() => ({ ...(othersValue ?? {}), ...(own ? { [route.stage]: own } : {}) }), [othersValue, own, route.stage]);
  const account = PAPER_NAMES[route.stage].short;

  const readRoute = useMemo(() => {
    if (loaded.status !== "ready" || !own || arrivedBy() !== "load") return route;
    return followSharedTarget(route, loaded.value);
  }, [route, loaded, own]);

  useLayoutEffect(() => {
    // Use the automatic address in history too, so clicking the same passage can pin it.
    if (readRoute !== route) navigate(readRoute, { replace: true });
  }, [route, readRoute]);

  if (loaded.status === "error") {
    const { title, detail } = describeError(loaded.error);
    return (
      <div className="page-message" role="alert">
        <h1>{title}</h1>
        <p>{detail}</p>
      </div>
    );
  }
  if (loaded.status !== "ready" || !own) {
    return (
      <ReaderSkeleton words={`Loading the ${account.toLowerCase()}…`} />
    );
  }
  return <Reader key={route.stage} route={readRoute} loaded={loaded.value} structures={structures} />;
}

function useMedia(query: string): boolean {
  const [matches, setMatches] = useState(() => window.matchMedia(query).matches);
  useEffect(() => {
    const media = window.matchMedia(query);
    const update = () => setMatches(media.matches);
    update();
    media.addEventListener("change", update);
    return () => media.removeEventListener("change", update);
  }, [query]);
  return matches;
}

const MAP_PANE_KEY = "lx-reader-map";

function readMapShown(): boolean {
  try {
    return localStorage.getItem(MAP_PANE_KEY) !== "hidden";
  } catch {
    return true;
  }
}

const whenIdle = (run: () => void, timeout: number): (() => void) => {
  if (typeof window.requestIdleCallback === "function") {
    const id = window.requestIdleCallback(run, { timeout });
    return () => window.cancelIdleCallback(id);
  }
  const id = setTimeout(run, 120);
  return () => clearTimeout(id);
};

function linesOf(blocks: Element[]): { el: Element; line: number }[] {
  return blocks.flatMap((el) => {
    const line = Number((el as HTMLElement).dataset.line);
    return line ? [{ el, line }] : [];
  });
}

/** The top-level blocks of a part with their first lines; a list counts item by item. */
function partBlocks(part: HTMLElement | null | undefined): { el: Element; line: number }[] {
  const text = part?.querySelector(":scope > .part__text");
  if (!text) return [];
  const blocks = Array.from(text.children).flatMap((el) => (el.matches("ul, ol") ? Array.from(el.children) : [el]));
  return linesOf(blocks);
}

/** The blocks of a part that a slice's lines touch. `last` is the part's last line. */
function blocksOf(part: HTMLElement | null | undefined, last: number, lines: { start: number; end: number }): Element[] {
  const blocks = partBlocks(part);
  return blocks.filter((b, i) => b.line <= lines.end && (blocks[i + 1]?.line ?? last + 1) > lines.start).map((b) => b.el);
}

/** How far from the reading line a statement still counts as what is being read. */
const LINE_REACH = 0.32;
/** Further than this share of the window in one hold is flying, not reading. */
const FLYING = 0.5;
/** On an entry: it was reached by opening something here, and how many entries back that began. */
const OPENED = "opened";
interface Opened {
  steps: number;
}
/** On the entry "Go to passage" pushed: the entry before the first graph click, and its view. */
const GRAPH_RETURN = "graphReturn";
interface GraphReturn {
  key: string;
  graph?: boolean;
  lean?: boolean;
  /** The text's reading position at the first graph click, measured while it was laid out there. */
  position?: ReadingPosition | null;
  /** The window's scroll then: the last resort when the position no longer resolves. */
  y?: number;
  /** In the PDF: the reading line's page, its height there in PDF units, the line and the column's horizontal place. */
  pdf?: { page: number; y: number; inset: number; x: number; scrolled: boolean } | null;
}
const SCROLL_KEYS = new Set(["ArrowDown", "ArrowUp", "PageDown", "PageUp", " ", "Home", "End"]);

function cssPx(name: string, fallback: number): number {
  const value = parseFloat(getComputedStyle(document.documentElement).getPropertyValue(name));
  return Number.isFinite(value) ? value : fallback;
}

function readingLineFrom(top: number, height = 0): number {
  const sheet = document.querySelector(".right-sheet--phone")?.getBoundingClientRect();
  const bottom = sheet ? Math.min(window.innerHeight, sheet.top) : window.innerHeight;
  return statementLine(top, bottom, height);
}

/** The part at a viewport line, by binary search over the parts in order. */
function partAt(body: BodyHandle | null, count: number, line: number): number {
  if (!body) return 0;
  let lo = 0;
  let hi = count - 1;
  while (lo < hi) {
    const mid = (lo + hi) >> 1;
    const el = body.partElement(mid);
    const bottom = el ? el.getBoundingClientRect().bottom : line + 1;
    if (bottom <= line) lo = mid + 1;
    else hi = mid;
  }
  return lo;
}

interface PdfOrigin {
  page: number;
  at?: string;
  textAt?: string;
  pdfLocation?: PdfLocation;
  position: ReadingPosition | null;
  line: number | null;
}

interface SelectionAction {
  x: number;
  y: number;
  below: boolean;
  start: number;
  end: number;
  passages: number;
}

interface GoOptions {
  replace?: boolean;
  /** The visit origin the new entry carries; undefined carries the current one, null drops it. */
  visit?: VisitOrigin | null;
  /** A history key whose saved position the new entry opens at. */
  restore?: string;
}

function Reader({ route, loaded, structures }: { route: ReadRoute; loaded: LoadedDocument; structures: Structures }) {
  const editionData = useEdition();
  const { graph, snapshot } = editionData;
  const edition = snapshot.cache_key;
  const { doc, paper, ties } = loaded;
  useFirstScreenDone();
  useTopicColours(ties.index.topics);
  const stage = route.stage;
  const structure = paper.structure;
  const pdfOwn = PAPER_PDFS[stage] as { path: string; pages: number } | undefined;
  const pdfFile = pdfOwn ? `${import.meta.env.BASE_URL}${pdfOwn.path}` : "";
  // The authors' PDF beside the typeset text: a toggle where the build placed the phrases on it.
  const [pdfMarks, setPdfMarks] = useState<PdfMarks | null>();
  useEffect(() => {
    let live = true;
    // Only a document with the authors' PDF has its phrases placed on one.
    if (!pdfOwn) {
      setPdfMarks(null);
      return;
    }
    void loadPdfMarks(`${import.meta.env.BASE_URL}pdf-marks/${stage}.json`).then((marks) => live && setPdfMarks(marks));
    return () => {
      live = false;
    };
  }, [stage, pdfOwn]);
  // A document whose only form is the authors' PDF (a standard with no reading copy) is read in its PDF,
  // with no Text toggle; its phrases, cards and search come from the index of passages behind it.
  const pdfOnly = !!site.library?.pdfOnly?.includes(stage);
  const pdfByAt = useMemo(() => new Map(Object.values(pdfMarks?.marks ?? {}).map((mark) => [mark.at, mark])), [pdfMarks]);
  const pdfOn = (!!route.pdf || pdfOnly) && !!pdfMarks;
  const pdfPending = (!!route.pdf || pdfOnly) && !!pdfOwn && pdfMarks === undefined;
  const [pdfZoom, setPdfZoom] = useState<PdfZoomState>(PDF_FIT);
  const pdfView = useRef<PdfViewHandle>(null);
  const changePdfZoom = (zoom: PdfZoomState) => {
    if (zoom.factor === pdfZoom.factor && zoom.textFit === pdfZoom.textFit) return;
    pdfView.current?.captureZoom();
    setPdfZoom(zoom);
  };
  const setPdfTextFit = useCallback((factor: number) => {
    setPdfZoom((zoom) => zoom.textFit === undefined || zoom.factor === factor ? zoom : { ...zoom, factor });
  }, []);
  const paperReferences = useResource<PaperReferenceTargets | null>(`paper-references:${stage}`, async () => {
    const response = await fetch(`${import.meta.env.BASE_URL}paper-references/${encodeURIComponent(stage)}.json`);
    if (!response.ok) return null;
    const value = await response.json();
    return value.schema === "paper-references/1" ? value.targets : null;
  });
  const pdfDisclosure = pdfOn ? adaptedDisclosureHtml(stage) : null;
  const wide = useMedia("(min-width: 1360px)");
  const mid = useMedia("(min-width: 1024px)");
  // From 1280px the paper moves left and the argument map stands beside it, the
  // reader's remembered choice. Below 1680px the outline folds, so the graph fits its pane.
  const paneRoom = useMedia("(min-width: 1024px)");
  const outlineRoom = useMedia("(min-width: 1680px)");
  const phone = useMedia("(max-width: 700px)");
  const [mapShown, setMapShown] = useState(readMapShown);
  const paneOn = paneRoom && mapShown;
  const showMap = useCallback((shown: boolean) => {
    setMapShown(shown);
    try {
      localStorage.setItem(MAP_PANE_KEY, shown ? "shown" : "hidden");
    } catch {
      /* storage unavailable */
    }
  }, []);
  /** Below 1280px, or with the page turned off: the right page as a sheet, opened on demand. */
  const [sheetOpen, setSheetOpen] = useState(false);
  const sheetShownRef = useRef(false);
  // The first screen is the paper: the map and the alignment arrive in idle time.
  const [paneReady, setPaneReady] = useState(false);
  const [loadedAlignment, setAlignment] = useState<Alignment | null>();
  const alignment = loadedAlignment ?? null;
  useEffect(
    () =>
      whenIdle(() => {
        startTransition(() => setPaneReady(true));
        void paperAlignmentResource(route.stage).then(setAlignment);
      }, 500),
    [],
  );
  const paneHover = useRef<PaneHover | null>(null);

  // A paper whose pane opens on the whole proof map keeps it until the reader reaches its first link.
  const openingMap = useMemo(
    () => hasOpeningMap((id) => graph.nodes.has(id), mainGoal(editionData), structure.paper.passages),
    [graph, editionData, structure],
  );
  /**
   * The pane shows that map to this reader: it is on screen and the reader has not chosen Lean.
   * Others (Lean chosen, the pane hidden, no map) see the link Next lands on previewed instead.
   */
  const overviewRef = useRef(openingMap && paneOn && !route.lean);
  // Written by the scroll path and pointer; read by small leaves and by the right page.
  // At the opening the map is there from the first frame, never a local graph while the paper settles.
  const opensAtStart = !route.at && !route.node && !route.decl && !route.anchor && (route.page ?? 1) === 1;
  const paneFollow = useRef(new Signal<Followed>({ tie: null, anchor: null, part: null, atTop: overviewRef.current && opensAtStart || undefined }, sameFollow)).current;
  const lastLinked = useRef<Followed | null>(null);
  const preview = useRef(new Signal<LinkPreview | null>(null, samePreview)).current;
  /** The link to preview from the reading line now, or null where the paper previews none (set below). */
  const previewHere = useRef<() => LinkPreview | null>(() => null);
  const signals = useRef<ReaderSignals>({
    heading: new Signal<string | null>(null),
    part: new Signal(0),
    follow: new Signal<Followed>({ tie: null, anchor: null, part: null, atTop: opensAtStart || undefined }, sameFollow),
    paneFollow,
    linkPreview: preview,
    shownTie: new Signal<{ tie: number; at: string } | null>(null),
    point: new Signal<Pointed | null>(null),
    caption: new Signal<string | null>(null),
  }).current;
  const setReadingFollow = useCallback((position: Followed) => {
    const reading = position.atTop ? { ...position, tie: null, anchor: null } : position;
    if (reading.tie !== null) lastLinked.current = reading;
    signals.follow.set(reading);
    // With nothing linked at the line, a paper without an opening map shows the link Next lands on.
    // Nothing moves and no step is taken: the pane and the paper only show it.
    const ahead = reading.tie === null ? previewHere.current() : null;
    preview.set(ahead);
    if (ahead) {
      const tie = ties.index.ties[ahead.tie];
      paneFollow.set({ tie: ahead.tie, anchor: tie.anchor ?? null, part: reading.part, preview: ahead.kind });
      return;
    }
    // Before the first link the whole map stays, with its camera; after it, a gap keeps the last link read.
    paneFollow.set(reading.atTop && overviewRef.current ? reading : reading.tie === null ? lastLinked.current ?? { ...reading, atTop: undefined } : reading);
  }, [paneFollow, signals, preview, ties]);
  const paperHighlight = useRef(new Signal<{ tie: number; at: string } | null>(null)).current;
  const statements = useMemo(
    () =>
      new Statements(ties, doc.parts, (t) => {
        const id = ties.index.ties[t].record;
        const name = isPhraseLayer(ties) ? phraseTitle(ties, t) : shortTitle(id, graph.nodes.get(id)?.label ?? id);
        return `${name}, statement ${ties.place[t] + 1} of ${ties.stops.length}. Press Enter to open it.`;
      }),
    [ties, doc, graph],
  );
  useEffect(() => () => statements.dispose(), [statements]);
  // A declaration pointed at in the Lean pane lights every phrase of this paper it states.
  useEffect(() => declLight.subscribe(() => statements.lightDecl(declLight.get())), [statements]);

  useLayoutEffect(() => {
    const root = document.documentElement;
    root.classList.add("is-reading");
    return () => root.classList.remove("is-reading");
  }, []);

  const bodyRef = useRef<BodyHandle>(null);
  const paperRef = useRef<HTMLDivElement>(null);
  const stripRef = useRef<HTMLDivElement>(null);
  const showPaneRef = useRef<HTMLButtonElement>(null);
  const sectionsToggleRef = useRef<HTMLButtonElement>(null);
  const outlineRef = useRef<HTMLElement>(null);
  const outlinePosition = useRef<ReadingPosition | null>(null);
  const keyRef = useRef<string>("");
  const selfAnchor = useRef<string | undefined>(route.anchor);
  /** The `l` this page wrote itself, so the route effect does not land on it. */
  const selfAt = useRef<string | undefined | null>(null);
  const lastAnchor = useRef<string | undefined>(route.anchor);
  const lastAt = useRef<string | undefined>(route.at);
  const lastHref = useRef<string>("");
  const inspectOpener = useRef<HTMLElement | null>(null);

  const outline = useMemo(() => outlineOf(doc), [doc]);
  const countsRef = useMemo(() => outlineTieCounts(outline, structure, doc, ties), [outline, structure, doc, ties]);
  const inspectFollowing = useRef(false);
  const [notice, setNotice] = useState<string | null>(null);
  const [action, setAction] = useState<SelectionAction | null>(null);
  const [inspect, setInspect] = useState<InspectorTarget | null>(null);
  /** A paragraph the reader clicked: the pane's subject until something else is clicked or Escape. */
  const [held, setHeld] = useState<HeldParagraph | null>(null);
  const heldRef = useRef(held);
  heldRef.current = held;
  /** A record or declaration chosen in the graph: the pane's subject while the paper stays where it was. */
  const [graphPick, setGraphPick] = useState<GraphInspection | null>(null);
  const graphPickRef = useRef(graphPick);
  graphPickRef.current = graphPick;
  /** What the pane showed before each card chosen in its graph, and its name: Back steps through them to the selection. */
  const pickTrail = useRef<{ pick: GraphInspection | null; title?: string }[]>([]);
  useEffect(() => {
    if (!graphPick) pickTrail.current = [];
  }, [graphPick]);
  /** The reader's place before the first graph click, kept across any number of further clicks. */
  const graphOrigin = useRef<(GraphReturn & { held: HeldParagraph | null }) | null>(null);
  /** Return to original, under way: what to put back once Back has reached that entry. */
  const graphReturning = useRef<(GraphReturn & { held: HeldParagraph | null }) | null>(null);
  const [, setGraphReturnShown] = useState(0);
  /** On a narrow window: the inspector is closed over a selection that is still held. */
  const [sheetCollapsed, setSheetCollapsed] = useState(false);
  const [chooser, setChooser] = useState<string | null>(null);
  const [sectionsOpen, setSectionsOpen] = useState(false);
  const [outlineHidden, setOutlineHidden] = useState(false);
  /** Below 1680px the sections stand on the right page, where they cover no text. */
  const [sectionsSide, setSectionsSide] = useState(false);
  // ---- An adapted edition: the switch between the two texts and the changes layer.
  const side = editionSide(stage);
  const [changeMap, setChangeMap] = useState<ChangeMap | null>(null);
  const [carried] = useState(() => takePlace(stage));
  const editionNotice = carried?.notice ?? null;
  useEffect(() => {
    if (!side) return;
    let live = true;
    void loadChanges().then((map) => live && setChangeMap(map));
    return () => {
      live = false;
    };
  }, [side]);
  const [visit, setVisit] = useState<VisitOrigin | null>(() => visitOrigin());
  const visitRef = useRef(visit);
  visitRef.current = visit;

  /** The reading line: below the top bar and the location strip. */
  const readingTop = useCallback(() => cssPx("--reader-top", 0) + (stripRef.current?.offsetHeight ?? 0), []);

  // ---- Where the page opens ----------------------------------------------------------

  /** The statement an address names: this record's slice, or whichever statement has that slice. */
  const statementAt = useCallback(
    (node: string | undefined, at: string | undefined): number | null => {
      const exact = statementFor(ties, node, at);
      if (exact !== null || !at) return exact;
      const found = ties.index.ties.findIndex((tie) => tie.at === at);
      return found >= 0 ? found : null;
    },
    [ties],
  );

  const initial = useMemo(() => {
    keyRef.current = historyKey();
    const from = restoreKey();
    const saved = loadPosition(keyRef.current) ?? (from ? loadPosition(from) : null);
    const savedPart = saved ? partOfPosition(saved, { stage, edition, parts: doc.parts }) : null;
    const hit = route.anchor ? resolveAnchor(doc, route.anchor) : null;
    const lines = route.at ? resolveAt(doc, route.at) : null;
    const named = statementAt(route.node, route.at);
    const start = savedPart ?? (named !== null ? statements.partOf(named) : undefined) ?? (lines ? partsOfLines(doc.parts, lines)[0] : undefined) ?? hit?.part ?? 0;
    const parts = new Set<number>();
    const target = doc.parts[start];
    const largeTarget = target && target.span.end - target.span.start >= 64 * 1024;
    const linkedStart = start >= 4 && savedPart === null && (named !== null || !!lines) && largeTarget;
    // The exact target is needed for a cold landing. Nearby sections typeset as
    // they enter the viewport, using the body's existing scroll anchor.
    if (linkedStart) parts.add(start);
    else for (let i = start - 2; i <= start + 3; i++) if (i >= 0 && i < doc.parts.length) parts.add(i);
    // Reading from the opening, every part the first screen can show is typeset in the first render,
    // so none of them is filled in, and its margin drawn, after the page has painted.
    if (start < 4) for (let i = 0; i < Math.min(7, doc.parts.length); i++) parts.add(i);
    return { parts: [...parts], targetOnly: linkedStart, saved: savedPart !== null ? saved : null, slice: savedPart === null && (named !== null || !!lines) ? { tie: named } : null };
    // Computed once per mounted paper.
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, []);

  const measurePosition = useCallback((): ReadingPosition | null => {
    const body = bodyRef.current;
    if (!body) return null;
    const top = readingTop();
    const part = partAt(body, doc.parts.length, top + 1);
    const el = body.partElement(part);
    if (!el) return null;
    return { edition, stage, part, partId: partIdOf(doc.parts[part]), offset: top - el.getBoundingClientRect().top, top, block: blockAtLine(el, top) };
  }, [doc, stage, edition, readingTop]);

  /** The entry put back on its line, until the reader's own input moves on from it. */
  const heldEntry = useRef<string | null>(null);
  const saveNow = useCallback(() => {
    // Nothing has moved it since it was restored: measuring again could only add the
    // rounding of idle rendering, and each save and restore would then creep.
    if (route.pdf || heldEntry.current === entryKey()) return;
    const position = measurePosition();
    if (position) savePosition(position);
  }, [measurePosition, route.pdf]);
  useEffect(() => {
    const release = () => (heldEntry.current = null);
    for (const type of INPUT) window.addEventListener(type, release, { passive: true, capture: true });
    return () => {
      for (const type of INPUT) window.removeEventListener(type, release, { capture: true });
    };
  }, []);

  // Whatever the way of leaving: a link, Back, a reload.
  useEffect(() => onLeave(saveNow), [saveNow]);

  const restoring = useRef<(() => void) | null>(null);
  useEffect(() => () => restoring.current?.(), []);

  const restorePosition = useCallback(
    async (position: ReadingPosition, current: () => boolean = () => true) => {
      const body = bodyRef.current;
      const part = partOfPosition(position, { stage, edition, parts: doc.parts });
      if (!body || part === null) return false;
      await body.ensure([part - 1, part, part + 1]);
      const el = body.partElement(part);
      if (!el || bodyRef.current !== body || !current()) return false;
      const line = position.top ?? readingTop();
      const y = () => scrollForPosition(el, position, line);
      window.scrollTo({ top: Math.max(0, y()), behavior: "instant" as ScrollBehavior });
      body.hold(el);
      // Parts around it and their mathematics are still settling, and those above go on
      // rendering in idle time: stay on the line through them, and go back to it once
      // if late fonts reflow the text. A browser that scrolls in whole pixels would
      // otherwise lose a little at each one.
      restoring.current?.();
      heldEntry.current = entryKey();
      restoring.current = restoreScroll({ window: y }, { limit: 20000, settle: 3000, refit: true, onDone: () => body.reanchor(true) });
      return true;
    },
    [doc, stage, edition, readingTop],
  );

  const jumpTo = useCallback(
    async (anchor: string, options: { smooth?: boolean; focus?: boolean } = {}) => {
      const body = bodyRef.current;
      if (!body) return false;
      const hit = resolveAnchor(doc, anchor);
      if (!hit) {
        setNotice(`The ${PAPER_NAMES[stage].short.toLowerCase()} has no passage “${anchor}”, so the page opens at the start of the paper.`);
        return false;
      }
      setNotice(null);
      await body.ensure([hit.part - 1, hit.part, hit.part + 1]);
      if (bodyRef.current !== body) return false;
      const root = paperRef.current;
      let target = hit.id ? root?.querySelector<HTMLElement>(`#${CSS.escape(hit.id)}`) : body.partElement(hit.part);
      // A passage whose section heading closes the part before it lands with that heading in view.
      if (!hit.id && target) {
        const before = body.partElement(hit.part - 1)?.querySelector(":scope > .part__text")?.lastElementChild;
        if (before?.matches("h1,h2,h3,h4,h5,h6")) target = before as HTMLElement;
      }
      if (!target) return false;
      const distance = Math.abs(target.getBoundingClientRect().top);
      const smooth = !!options.smooth && !prefersReducedMotion() && distance < window.innerHeight * 1.5;
      target.scrollIntoView({ block: "start", behavior: smooth ? "smooth" : ("instant" as ScrollBehavior) });
      if (!smooth) body.hold(target);
      if (options.focus) {
        const isHeading = (el: Element | null) => !!el?.matches("h1,h2,h3,h4,h5,h6");
        const heading = isHeading(target) ? target : isHeading(target.nextElementSibling) ? (target.nextElementSibling as HTMLElement) : null;
        if (heading) {
          heading.setAttribute("tabindex", "-1");
          heading.focus({ preventScroll: true });
        }
      }
      // A smooth scroll can be cut short by parts rendering on the way; land exactly.
      const entry = entryKey();
      const settle = () => {
        if (!target.isConnected || entryKey() !== entry) return;
        // Edition and history controls can wrap. Leave the heading below the strip as rendered.
        const delta = target.getBoundingClientRect().top - (readingTop() + 16);
        if (Math.abs(delta) > 1) window.scrollBy({ top: delta, behavior: "instant" as ScrollBehavior });
        body.hold(target);
      };
      if (smooth) {
        let done = false;
        const finish = () => {
          if (done) return;
          done = true;
          window.removeEventListener("scrollend", finish);
          settle();
        };
        window.addEventListener("scrollend", finish, { once: true });
        window.setTimeout(finish, 900);
      } else requestAnimationFrame(settle);
      return true;
    },
    [doc, stage, readingTop],
  );

  /** The reading line, in pixels from the top of the window. */
  const readingLine = useCallback((height = 0) => readingLineFrom(readingTop(), height), [readingTop]);

  /**
   * The exact landing of an address. A statement comes to the reading line and is lit there.
   * Lines with no statement mark their blocks, amber at first and quietly while they stay
   * the target, under the strip.
   */
  const landSlice = useCallback(
    async (at: string | undefined, options: { scroll?: boolean; targetOnly?: boolean; smooth?: boolean | "always"; follow?: boolean; node?: string; isCurrent?: () => boolean } = {}) => {
      const body = bodyRef.current;
      const root = paperRef.current;
      if (!body || !root) return false;
      root.querySelectorAll("[data-slice]").forEach((el) => el.removeAttribute("data-slice"));
      const statement = statementAt(options.node, at);
      let target: Element | undefined;
      let landing: () => number;
      if (statement !== null) {
        const part = statements.partOf(statement);
        const nearby = options.targetOnly ? [part] : [part - 2, part - 1, part, part + 1, part + 2];
        await body.ensure(options.scroll === false ? [part - 1, part, part + 1] : nearby);
        if (bodyRef.current !== body || options.isCurrent?.() === false) return false;
        target = statements.first(statement) ?? undefined;
        if (!target) return false;
        if (options.scroll !== false) {
          // Lay out the landing before measuring it. Its anchor holds through formula fitting.
          body.settle(nearby);
        }
        if (options.scroll !== false || options.follow) {
          stepped.current = true;
          current.current = statement;
          currentSegment.current = ties.segmentsOf[statement][0];
          update.current();
        }
        if (options.scroll === false) return true;
        landing = () => {
          const extent = statements.extent(statement);
          return target!.getBoundingClientRect().top + window.scrollY - readingLine(extent ? extent.bottom - extent.top : target!.getBoundingClientRect().height);
        };
      } else {
        const lines = at ? resolveAt(doc, at) : null;
        const parts = lines ? partsOfLines(doc.parts, lines) : [];
        if (!lines || !parts.length) return false;
        await body.ensure(options.scroll === false ? [parts[0] - 1, ...parts, parts[parts.length - 1] + 1] : [parts[0] - 2, parts[0] - 1, ...parts, parts[parts.length - 1] + 1, parts[parts.length - 1] + 2]);
        if (bodyRef.current !== body) return false;
        const blocks = parts.flatMap((part) => blocksOf(body.partElement(part), part === parts[parts.length - 1] ? doc.parts[part].lines.end : doc.parts[part + 1]?.lines.start - 1, lines));
        if (!blocks.length) return false;
        blocks.forEach((el) => el.setAttribute("data-slice", ""));
        if (options.scroll === false) return true;
        body.settle([parts[0] - 2, parts[0] - 1, ...parts, parts[parts.length - 1] + 1, parts[parts.length - 1] + 2]);
        // An address with no statement holds the line on its own blocks: no statement near the
        // reading line stands for it, and the address stays, until the reader moves the page.
        stepped.current = true;
        current.current = null;
        currentSegment.current = null;
        statements.light("on", null);
        update.current();
        target = blocks[0];
        landing = () => target!.getBoundingClientRect().top + window.scrollY - readingTop() - 16;
      }
      setNotice(null);
      // A landing still settling when Back leaves its entry must not move the entry arrived at.
      const entry = entryKey();
      const destination = landing();
      const smooth = !!options.smooth && !prefersReducedMotion()
        && (options.smooth === "always" || Math.abs(destination - window.scrollY) < window.innerHeight * 1.5);
      window.scrollTo({ top: Math.max(0, destination), behavior: smooth ? "smooth" : ("instant" as ScrollBehavior) });
      const settle = () => {
        if (!target?.isConnected || options.isCurrent?.() === false || entryKey() !== entry) return;
        const settledTop = landing();
        if (Math.abs(settledTop - window.scrollY) > 6) window.scrollTo({ top: Math.max(0, settledTop), behavior: "instant" as ScrollBehavior });
        body.hold(target!);
        // Lazy parts, the phone sheet and late fonts can all change this geometry.
        // Reuse the saved-position restorer; any reader input stops it immediately.
        restoring.current?.();
        restoring.current = restoreScroll({ window: landing }, { limit: 20000, settle: 3000, refit: true, slack: 2, onDone: () => body.hold(target!) });
      };
      if (smooth) {
        let done = false;
        const finish = () => {
          if (done) return;
          done = true;
          window.removeEventListener("scrollend", finish);
          settle();
        };
        window.addEventListener("scrollend", finish, { once: true });
        window.setTimeout(finish, 900);
      } else requestAnimationFrame(settle);
      return true;
    },
    [doc, readingTop, readingLine, statements, statementAt, ties],
  );

  /**
   * A deliberate navigation: save the outgoing line now (not on the scroll
   * debounce), push a history entry, and carry the visit origin with it.
   */
  const go = useCallback(
    (to: Route, options: GoOptions = {}) => {
      saveNow();
      const carry = options.visit === undefined ? visitRef.current : options.visit;
      navigate(to, { replace: options.replace });
      patchHistoryState({ lxVisit: carry ?? undefined, lxRestore: options.restore });
    },
    [saveNow],
  );

  useLayoutEffect(() => {
    // The paper holds the reading position itself.
    const root = document.documentElement;
    const previousAnchor = root.style.overflowAnchor;
    root.style.overflowAnchor = "none";
    return () => { root.style.overflowAnchor = previousAnchor; };
  }, []);

  const initialLanding = useRef(false);
  useLayoutEffect(() => {
    if (pdfPending || initialLanding.current) return;
    initialLanding.current = true;
    if (pdfOn || pdfOnly) {
      if (restoreKey()) patchHistoryState({ lxRestore: undefined });
      lastHref.current = window.location.href;
      return;
    }
    const root = document.documentElement;
    // A record's address opened cold lands on its statement, with or without `l`.
    const named = statementAt(route.node, route.at);
    const at = named !== null ? ties.index.ties[named].at : route.at;
    // An address further down keeps the paper undrawn, in place, until it has landed there, so the
    // top of the paper never shows and then jumps (index.html holds it the same way for fonts).
    let landed = false;
    const land = (going: Promise<unknown>) => {
      root.classList.add("landing");
      const show = () => {
        if (landed) return;
        landed = true;
        requestAnimationFrame(() => requestAnimationFrame(() => root.classList.remove("landing")));
      };
      // Far down a long paper the parts on the way can take a while to lay out on a slow machine.
      window.setTimeout(show, 3000);
      void going.then(show, show);
    };
    if (initial.saved) {
      void restorePosition(initial.saved);
      if (at) void landSlice(at, { scroll: false, follow: !route.node && !route.decl, node: route.node });
    } else if (at) {
      land(landSlice(at, { targetOnly: initial.targetOnly, node: route.node }).then((ok) => {
        if (!ok && route.anchor) return jumpTo(route.anchor);
      }));
    } else if (route.anchor) land(jumpTo(route.anchor));
    else {
      // A record this paper discusses without an exact slice opens at its passage.
      const passage = route.node ? firstPassageFor(structure, [route.node]) : null;
      if (passage) land(jumpTo(passage));
      else window.scrollTo({ top: 0, behavior: "instant" as ScrollBehavior });
    }
    if (restoreKey()) patchHistoryState({ lxRestore: undefined });
    lastHref.current = window.location.href;
    // The only startup landing is for the format first shown.
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [pdfPending, pdfOn, pdfOnly]);

  useLayoutEffect(() => {
    if (pdfOn) restoring.current?.();
  }, [pdfOn]);

  // Every history entry gets a key and the position the reader is at. An entry
  // returned to by Back or Forward already has a key: its saved line is
  // restored, even when its #anchor is the same as the one being left.
  useEffect(() => {
    const href = window.location.href;
    if (href === lastHref.current) return;
    lastHref.current = href;
    const previousKey = keyRef.current;
    const existing = existingHistoryKey();
    const fromPop = !!existing && existing !== previousKey;
    keyRef.current = historyKey();
    setVisit(visitOrigin());
    // A graph selection belongs to the entry it was made on.
    if (keyRef.current !== previousKey) {
      setGraphPick(null);
      graphOrigin.current = null;
    }
    // Back and Forward restore an earlier subject and place; a paragraph held since then is not part of it,
    // unless Return to original is bringing back the place before a graph click, paragraph and view.
    const returning = graphReturning.current;
    graphReturning.current = null;
    const back = fromPop && returning?.key === keyRef.current ? returning : null;
    if (back) {
      setHeld(back.held?.block?.isConnected ? back.held : null);
      const mode = back.lean ? "lean" : back.graph ? "graph" : undefined;
      viewKept.current = mode;
      if (!!route.graph !== !!back.graph || !!route.lean !== !!back.lean) {
        navigate({ ...route, graph: back.graph || undefined, lean: back.lean || undefined }, { replace: true });
      }
    } else if (fromPop) setHeld(null);
    const anchorChanged = route.anchor !== lastAnchor.current;
    lastAnchor.current = route.anchor;
    const atChanged = route.at !== lastAt.current;
    lastAt.current = route.at;
    const from = restoreKey();
    // Return to original puts back the place measured at the first graph click, over whatever this entry saved since.
    const saved = back?.position ?? (fromPop ? loadPosition(keyRef.current) : from ? loadPosition(from) : null);
    if (back?.position) savePosition(back.position);
    if (from) patchHistoryState({ lxRestore: undefined });
    // A pin from a sentence, or the address keeping up with the reader: the paper stays.
    const own = selfAt.current === route.at;
    selfAt.current = null;
    // A jump puts the reader somewhere new: the line is theirs again.
    if (!own) {
      stepped.current = false;
      if (fromPop || anchorChanged || atChanged || route.node || route.decl || (route.page ?? 1) > 1) unstarted.current = false;
    }
    if (pdfPending || pdfOn || pdfOnly) {
      if (back?.pdf) restoreGraphPdf.current(back.pdf);
      return;
    }
    const paperMoves = !own && !saved && (atChanged ? !!route.at : false);
    // Back restores the saved paper position and its exact followed slice independently.
    const restoreFollow = !!saved && !!route.at && !route.node && !route.decl;
    if (atChanged || own || restoreFollow) {
      void landSlice(route.at, { scroll: paperMoves, smooth: !fromPop, follow: restoreFollow, node: route.node });
    }
    if (saved) {
      void restorePosition(saved).then((ok) => {
        if (ok || entryKey() !== keyRef.current) return;
        if (back?.y !== undefined) window.scrollTo({ top: back.y, behavior: "instant" as ScrollBehavior });
        else if (anchorChanged && route.anchor) void jumpTo(route.anchor);
      });
    } else if (paperMoves) {
      // landSlice has the page.
    } else if (anchorChanged && route.anchor && route.anchor !== selfAnchor.current) {
      void jumpTo(route.anchor, { smooth: !fromPop });
    } else {
      saveNow();
    }
    selfAnchor.current = undefined;
  }, [route, pdfPending, pdfOn, pdfOnly, jumpTo, landSlice, restorePosition, saveNow]);

  // ---- What is on the right page ------------------------------------------------------

  const phoneRef = useRef(phone);
  phoneRef.current = phone;
  const hereRef = useRef<ReadRoute>(route);
  hereRef.current = route;

  /** The address names a pin: the record, and its statement when this paper has one. */
  const pin = useMemo<Pin | null>(() => {
    if (!route.node) return null;
    const statement = statementAt(route.node, route.at);
    return { record: route.node, tie: statement !== null && ties.index.ties[statement].record === route.node ? statement : null };
  }, [route.node, route.at, statementAt, ties]);
  const [referencePin, setReferencePin] = useState<Pin | null>(null);
  const pinRef = useRef(pin);
  pinRef.current = pin;
  useEffect(() => {
    if (route.node || route.decl) setHeld(null);
  }, [route.node, route.decl]);
  /** The statement under the reading line, on the page at once. */
  const current = useRef<number | null>(null);
  const currentSegment = useRef<number | null>(null);
  /** Stepped to by keys: the line leaves it alone until the reader scrolls by hand. */
  const stepped = useRef(false);
  const stepRequest = useRef(0);
  const unstarted = useRef(!route.at && !route.node && !route.decl && !route.anchor && (route.page ?? 1) === 1);
  const scrolledPdf = useRef(false);
  const pointed = useRef<number | null>(null);
  const pointAtRef = useRef<(t: number | null, record?: string) => void>(() => undefined);
  const movedAt = useRef(0);
  const update = useRef<() => void>(() => undefined);

  useLayoutEffect(() => {
    const paint = () => {
      // Highlight only what is at the reading line, even when the pane keeps another subject.
      const followed = signals.follow.get().tie;
      paperHighlight.set(followed === null ? null : { tie: followed, at: ties.index.ties[followed].at });
      statements.light("pin", pin?.tie ?? null);
      statements.light("follow", pin ? null : followed);
    };
    paint();
    return signals.follow.subscribe(paint);
  }, [paperHighlight, pin, signals, statements, ties]);

  useEffect(() => {
    statements.light("on", pin ? null : current.current);
    update.current();
  }, [pin, statements]);

  // A statement with no Lean has nothing to open: what is known about that stands under it.
  const pinWithoutLean = !!pin && pin.tie !== null && !ties.index.ties[pin.tie].lean;
  const requestedMode = route.lean ? "lean" : route.graph ? "graph" : undefined;
  const selectedRecord = pin?.record ?? held?.records[0];
  const selectedTieIndex = pin ? pin.tie : selectedRecord ? statementFor(ties, selectedRecord) : null;
  const selectedDecl = route.decl ?? (!pin && !selectedRecord ? held?.decl : undefined);
  const selectedMode = selectedDecl
    ? "lean"
    : pin || held
      ? paneForStatement(selectedTieIndex === null ? undefined : ties.index.ties[selectedTieIndex], loadedAlignment, selectedRecord)
      : undefined;
  // A record chosen in the graph keeps the pane on the graph, focused on it.
  const fixedMode = requestedMode ?? (graphPick ? "graph" : selectedMode);
  const getMode = () => {
    if (fixedMode) return fixedMode;
    const follow = paneFollow.get();
    if (follow.atTop) return "graph";
    const read = follow.part === null ? initial.slice : follow;
    if (!read) return "lean";
    return paneForStatement(read.tie === null ? undefined : ties.index.ties[read.tie], loadedAlignment);
  };
  const mode = useSyncExternalStore(paneFollow.subscribe, getMode);
  const modeRef = useRef(mode);
  modeRef.current = mode;
  // After Back or Forward, keep an explicit tab choice. Auto follows the restored reading position.
  const viewKept = useRef(requestedMode);
  const viewEntry = useRef(keyRef.current);
  useEffect(() => {
    const key = entryKey();
    const fromPop = arrivedBy() === "pop" && key !== viewEntry.current;
    viewEntry.current = key;
    const kept = viewKept.current;
    if (fromPop && kept && requestedMode !== kept) {
      navigate({ ...hereRef.current, graph: kept === "graph" || undefined, lean: kept === "lean" || undefined }, { replace: true });
      return;
    }
    viewKept.current = requestedMode;
  }, [route, requestedMode]);

  useEffect(() => {
    if (!pin || pin.tie === null || !pinWithoutLean) return;
    const t = pin.tie;
    let off = () => undefined as void;
    let live = true;
    void bodyRef.current?.ensure([statements.partOf(t)]).then(() => {
      if (live) off = statements.noteUnder(t, leanTruth(ties, t, alignment).words);
    });
    return () => {
      live = false;
      off();
    };
  }, [pin, pinWithoutLean, statements, ties, alignment]);

  // Opened from the keyboard, focus goes into the Lean, and back to the statement when it closes.
  const openedByKey = useRef<number | null>(null);
  const focusLean = useRef(false);
  useEffect(() => {
    if (pin && focusLean.current) {
      focusLean.current = false;
      if (pinWithoutLean) return;
      let tries = 0;
      const look = () => {
        const title = document.querySelector<HTMLElement>(".lean-page__title");
        if (title) title.focus({ preventScroll: true });
        else if (++tries < 60) requestAnimationFrame(look);
      };
      look();
      return;
    }
    if (!pin && openedByKey.current !== null) {
      const t = openedByKey.current;
      openedByKey.current = null;
      requestAnimationFrame(() => {
        statements.rove(t);
        statements.first(t)?.focus({ preventScroll: true });
      });
    }
  }, [pin, pinWithoutLean, statements]);

  /** Let go here, for a step on to something else in the paper. */
  const releaseInPlace = useCallback((followingAt?: string) => {
    const here = hereRef.current;
    writeEntry(OPENED, undefined);
    if (here.node || here.at || here.decl) {
      if (followingAt) selfAt.current = followingAt;
      navigate({ ...here, node: undefined, at: followingAt, decl: undefined, declModule: undefined }, { replace: true });
    }
  }, []);

  /** What the entry about to be pushed will remember about how it was reached. */
  const nextOpened = useCallback((): Opened | undefined => {
    const here = hereRef.current;
    const prior = readEntry<Opened>(OPENED);
    if (prior) return { steps: prior.steps + 1 };
    return here.node || here.decl ? undefined : { steps: 1 };
  }, []);

  useEffect(() => {
    let frame = 0;
    let saveTimer = 0;
    let holdTimer = 0;
    let addressTimer = 0;
    let settled = "";
    /** The passage that holds the reading line, or the nearest; every statement belongs to one. */
    const passageAt = (at: number) => {
      let follow = at;
      while (follow >= 0 && doc.parts[follow]?.kind !== "passage") follow--;
      if (follow < 0) {
        follow = at;
        while (follow < doc.parts.length && doc.parts[follow]?.kind !== "passage") follow++;
      }
      return follow < doc.parts.length ? follow : -1;
    };
    const settle = (tie: number | null, part: number, atTop: boolean) => {
      const anchor = doc.parts[part]?.anchor ?? null;
      setReadingFollow({ tie, anchor, part, atTop });
      // The address keeps up with the reader once they have stopped, never as a history entry.
      window.clearTimeout(addressTimer);
      if (atTop || tie === null || pinRef.current || referenceOrigin.current) return;
      addressTimer = window.setTimeout(() => {
        const here = hereRef.current;
        const at = ties.index.ties[tie].at;
        if (referenceOrigin.current || current.current !== tie || here.at === at || here.node || here.beside || here.pdf) return;
        selfAt.current = at;
        navigate({ ...here, at }, { replace: true });
      }, 1400);
    };
    const run = () => {
      frame = 0;
      const body = bodyRef.current;
      if (!body || pdfOn || pdfOnly) return;
      const top = readingTop();
      const line = readingLineFrom(top);
      let part = partAt(body, doc.parts.length, line);
      const atLine = part;
      // Unmapped text at the reading line (a title block, a bridge paragraph):
      // follow the first mapped passage on screen instead, if there is one.
      if (doc.parts[part]?.kind !== "passage") {
        for (let i = Math.max(0, part - 1); i < doc.parts.length; i++) {
          const r = body.partElement(i)?.getBoundingClientRect();
          if (!r || r.top > window.innerHeight * 0.8) break;
          if (doc.parts[i].kind === "passage" && r.bottom > top + 40) {
            part = i;
            break;
          }
        }
      }
      signals.part.set(part);
      // Before the first link: the reading line has not reached the first linked statement's first
      // words, and no step has landed on a link. Not the window's scroll, nor what is mounted.
      const firstStop = ties.stops[0];
      const firstPart = firstStop === undefined ? Infinity : statements.partOf(firstStop);
      const firstMark = firstStop !== undefined && atLine === firstPart ? statements.first(firstStop) : null;
      const atTop = !(stepped.current && current.current !== null)
        && (atLine < firstPart || (atLine === firstPart && (!firstMark || firstMark.getBoundingClientRect().top > line)));
      if (!stepped.current) {
        // The follow radius can see the first link before the line reaches it; it is not read yet.
        const segment = atTop ? null : statements.atLine(line, (window.innerHeight - top) * LINE_REACH, atLine);
        const tie = segment === null ? null : statementOf(ties, segment);
        const extent = tie === null ? null : statements.extent(tie);
        const visible = extent && extent.bottom > top && extent.top < window.innerHeight;
        currentSegment.current = visible ? segment : null;
        current.current = visible ? tie : null;
        if (!pinRef.current) statements.light("on", current.current);
      }
      const passage = passageAt(atLine);
      const key = `${current.current}|${passage}|${atTop}`;
      if (key !== settled) {
        settled = key;
        window.clearTimeout(holdTimer);
        const held = current.current;
        // A long statement can hold the line while the page flies past: wait for the page too.
        let from = window.scrollY;
        const hold = () => {
          const moved = Math.abs(window.scrollY - from);
          from = window.scrollY;
          if (moved > window.innerHeight * FLYING) holdTimer = window.setTimeout(hold, FOLLOW_HOLD);
          else settle(held, passage, atTop);
        };
        holdTimer = window.setTimeout(hold, FOLLOW_HOLD);
      }
      let heading: string | null = null;
      for (const entry of outline) {
        if (entry.part < part) heading = entry.id;
        else if (entry.part === part) {
          const el = paperRef.current?.querySelector<HTMLElement>(`#${CSS.escape(entry.id)}`);
          if (el && el.getBoundingClientRect().top <= line + 4) heading = entry.id;
        } else break;
      }
      if (window.scrollY < 8) heading = null;
      signals.heading.set(heading);
    };
    update.current = () => {
      if (!frame) frame = requestAnimationFrame(run);
    };
    let lastY = window.scrollY;
    const onScroll = () => {
      movedAt.current = performance.now();
      // On a phone the one row of chrome goes while reading down and comes back going up.
      if (phoneRef.current) {
        const y = window.scrollY;
        if (Math.abs(y - lastY) > 12) {
          stripRef.current?.toggleAttribute("data-away", y > lastY && y > 120);
          lastY = y;
        }
      }
      // The words under the pointer have moved on.
      if (signals.caption.get()) signals.caption.set(null);
      if (pointed.current !== null) pointAtRef.current(null);
      update.current();
      window.clearTimeout(saveTimer);
      saveTimer = window.setTimeout(() => saveNow(), 200);
    };
    /** The reader's own hand on the page gives the line back to the reader. */
    const onHand = () => {
      stepped.current = false;
      unstarted.current = false;
      stepRequest.current++;
      if (hereRef.current.pdf || pdfOnly) scrolledPdf.current = true;
    };
    const onKeyScroll = (event: KeyboardEvent) => {
      if (SCROLL_KEYS.has(event.key)) onHand();
    };
    const onBar = (event: PointerEvent) => {
      if (event.target === document.documentElement) onHand();
    };
    window.addEventListener("scroll", onScroll, { passive: true });
    window.addEventListener("resize", onScroll, { passive: true });
    window.addEventListener("wheel", onHand, { passive: true });
    window.addEventListener("touchmove", onHand, { passive: true });
    window.addEventListener("keydown", onKeyScroll);
    window.addEventListener("pointerdown", onBar);
    const first = window.setTimeout(run, 60);
    return () => {
      window.removeEventListener("scroll", onScroll);
      window.removeEventListener("resize", onScroll);
      window.removeEventListener("wheel", onHand);
      window.removeEventListener("touchmove", onHand);
      window.removeEventListener("keydown", onKeyScroll);
      window.removeEventListener("pointerdown", onBar);
      cancelAnimationFrame(frame);
      window.clearTimeout(saveTimer);
      window.clearTimeout(holdTimer);
      window.clearTimeout(addressTimer);
      window.clearTimeout(first);
    };
  }, [doc, outline, ties, statements, signals, saveNow, readingTop, readingLine, pdfOn, pdfOnly, setReadingFollow]);



  // The place being left, named once for every way of leaving it.
  useEffect(
    () =>
      namePlace(() => {
        // Leaving an open step, the way back names the step in words.
        const open = hereRef.current.node;
        // A phrase that no step holds goes by its declaration's plain title.
        const phrase = open && isPhraseRecord(open) ? statementAt(open, hereRef.current.at) : null;
        if (phrase !== null) return phraseTitle(ties, phrase);
        if (open) return shortTitle(open, graph.nodes.get(open)?.label ?? open);
        const decl = hereRef.current.decl;
        if (decl) return decl.slice(decl.lastIndexOf(".") + 1);
        const chain = chainOf(outline, signals.heading.get());
        const last = chain[chain.length - 1];
        return `${PAPER_NAMES[stage].short}${last ? ` ${sectionNumber(last.title)}` : ""}`;
      }),
    [outline, signals, stage, graph, ties, statementAt],
  );

  // ---- Links -------------------------------------------------------------------------

  const here: ReadRoute = useMemo(
    () => ({ view: "read", stage, anchor: route.anchor, at: route.at, lean: route.lean, graph: route.graph, node: route.node, beside: route.beside, decl: route.decl, declModule: route.declModule }),
    [stage, route.anchor, route.at, route.lean, route.graph, route.node, route.beside, route.decl, route.declModule],
  );
  const links: Links = useMemo(
    () => ({
      node: (id) => routeHref({ ...here, node: id, beside: undefined }),
      beside: (s, anchor) => routeHref({ ...here, beside: { stage: s, anchor } }),
    }),
    [here],
  );

  /** "Short paper §4" for a passage of this account. */
  const placeLabel = useCallback(
    (anchor: string | undefined) => {
      const title = anchor ? sectionTitleIn(structure, anchor) : null;
      return `${PAPER_NAMES[stage].short}${title ? ` ${sectionNumber(title)}` : ""}`;
    },
    [structure, stage],
  );

  /** Where in the paper something is, for the pane's band: "§5.6", a heading, or the opening. */
  const placeWords = useCallback(
    (anchor: string | undefined, at?: string) => subjectPlace(structure, doc, anchor, at),
    [structure, doc],
  );

  const originHere = useCallback(
    (anchor: string | undefined): VisitOrigin => ({ key: keyRef.current, stage, anchor, label: placeLabel(anchor) }),
    [stage, placeLabel],
  );

  // ---- Inspector -----------------------------------------------------------------------

  // An open passage list keeps up with the reader: once its passage has left the
  // window it moves to the passage being read, instead of standing stale beside it.
  useEffect(() => {
    if (inspect?.kind !== "passage") return;
    return signals.follow.subscribe(() => {
      const { anchor: followAnchor } = signals.follow.get();
      if (!followAnchor || inspect.anchor === followAnchor) return;
      const part = inspect.anchor ? doc.parts.findIndex((p) => p.kind === "passage" && p.anchor === inspect.anchor) : -1;
      const box = part >= 0 ? bodyRef.current?.partElement(part)?.getBoundingClientRect() : null;
      if (box && box.bottom > readingTop() && box.top < window.innerHeight) return;
      inspectFollowing.current = true;
      setInspect({ kind: "passage", anchor: followAnchor });
    });
  }, [inspect, signals, doc, readingTop]);


  const closeInspector = useCallback(() => {
    setInspect(null);
    if (route.node) navigate({ ...here, node: undefined }, { replace: true });
    const opener = inspectOpener.current;
    if (opener?.isConnected) opener.focus({ preventScroll: true });
  }, [route.node, here]);

  /** A record chosen in a list: opened like a card. */
  const selectRecord = useCallback(
    (id: string | null) => {
      if (!id) return releaseInPlace();
      const statement = statementFor(ties, id);
      selfAt.current = statement !== null ? ties.index.ties[statement].at : undefined;
      navigate({ ...hereRef.current, node: id, at: statement !== null ? ties.index.ties[statement].at : undefined, beside: undefined });
    },
    [ties, releaseInPlace],
  );

  // ---- Pinning -------------------------------------------------------------------------

  /** A name in the Lean, or a Lean result from search: the Lean page walks there, as one history entry. */
  const openDecl = useCallback(
    (walk: LeanWalk) => {
      const opened = nextOpened();
      walkEntry(walk);
      writeEntry(OPENED, opened);
      return true;
    },
    [nextOpened],
  );
  useEffect(() => hostLean(openDecl), [openDecl]);

  /** A statement in the paper: one history entry, and the paper does not move. */
  const openStatement = useCallback(
    (t: number, want?: PaneMode, land = false) => {
      const tie = ties.index.ties[t];
      const box = land && pdfOn ? pdfByAt.get(tie.at)?.boxes[0] : undefined;
      selfAt.current = tie.at;
      const opened = nextOpened();
      const here = hereRef.current;
      // "See its Lean" explicitly chooses Lean. Other selections keep the address's view choice.
      const pane = want ? { graph: want === "graph" || undefined, lean: want === "lean" || undefined } : {};
      const pageAtPassage = box ? { page: box[0], anchor: undefined } : {};
      go({ ...here, ...pane, ...pageAtPassage, node: tie.record, at: tie.at, decl: undefined, declModule: undefined, beside: undefined });
      writeEntry(OPENED, opened);
      if (land && !pdfOn) void landSlice(tie.at, { node: tie.record, smooth: "always" });
      if (box && here.at === tie.at && here.page === box[0]) {
        const mark = paperRef.current?.querySelector<HTMLElement>(`.pdf-view [data-mark][data-at="${CSS.escape(tie.at)}"]`);
        if (mark) window.scrollBy({ top: mark.getBoundingClientRect().top - readingLine(), behavior: prefersReducedMotion() ? "instant" : "smooth" });
      }
      // A narrow window's inspector opens over the whole screen; the paper stays exactly where it is.
      setSheetCollapsed(false);
    },
    [ties, go, landSlice, nextOpened, pdfOn, pdfByAt, readingLine],
  );

  /** "See its Lean" in a reference's inset: the statement opens as if it had been clicked. */
  const openReferenceLean = useCallback(
    (record: string, at: string | undefined) => {
      const t = statementFor(ties, record, at);
      if (t !== null) openStatement(t, "lean");
    },
    [ties, openStatement],
  );

  // On desktop the inspector is a column, not a modal: take focus to its title once, explicitly.
  const inspectKey = inspect ? (inspect.kind === "passage" ? `p:${inspect.anchor}` : `s:${inspect.start}`) : "";
  useEffect(() => {
    if (inspectFollowing.current) {
      inspectFollowing.current = false;
      return;
    }
    if (!inspect || !mid || !inspectOpener.current) return;
    document.getElementById("inspector-title")?.focus({ preventScroll: true });
    // Only when another passage is opened.
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [inspectKey]);

  // ---- Visits --------------------------------------------------------------------------

  const openVisit = useCallback(
    (from: string | undefined, to: { stage: Stage; anchor: string }) => {
      void loadDocument(to.stage).catch(() => undefined);
      setChooser(null);
      go({ ...here, beside: to }, { visit: originHere(from) });
    },
    [go, here, originHere],
  );

  const closeVisit = useCallback(() => go({ ...here, beside: undefined }, { visit: null }), [go, here]);

  const returnToOrigin = useCallback(() => {
    const v = visitRef.current;
    if (!v) {
      // Entered from an address: the origin is the place the address names.
      closeVisit();
      if (route.anchor && route.beside) void jumpTo(route.anchor);
      return;
    }
    if (v.stage === stage) go({ ...here, beside: undefined }, { visit: null, restore: v.key });
    else go({ view: "read", stage: v.stage, anchor: v.anchor }, { visit: null, restore: v.key });
  }, [closeVisit, go, here, jumpTo, route.anchor, route.beside, stage]);

  const promote = useCallback(
    (s: Stage, anchor: string) => {
      const v = visitRef.current ?? originHere(route.anchor);
      if (s === stage) go({ ...here, beside: undefined, anchor }, { visit: null });
      else go({ view: "read", stage: s, anchor }, { visit: v });
    },
    [go, here, originHere, route.anchor, stage],
  );

  /**
   * The view buttons. A view change keeps the subject and adds no history entry: it replaces
   * the address's view, so Back and Escape never undo it.
   */
  const setMode = useCallback((mode: PaneMode) => {
    setInspect(null);
    setSectionsSide(false);
    const here = hereRef.current;
    viewKept.current = mode;
    if (mode === "lean" ? here.lean : here.graph) return;
    // Changing panes keeps the current slice at the reading line until the reader scrolls.
    if (here.at) selfAt.current = here.at;
    navigate({ ...here, graph: mode === "graph" || undefined, lean: mode === "lean" || undefined }, { replace: true });
  }, []);

  /** Combining the views returns to the passage's automatic view. */
  const combinePane = useCallback(() => {
    const here = hereRef.current;
    if (pdfOn && !scrolledPdf.current && here.at && pdfByAt.has(here.at)) {
      // Focus or a layout change can shift an opened PDF mark without reading input.
      const mark = paperRef.current?.querySelector(`.pdf-view [data-mark][data-at="${CSS.escape(here.at)}"]`);
      if (mark) {
        const delta = mark.getBoundingClientRect().top - readingLine() + 1;
        if (Math.abs(delta) > 2) window.scrollBy({ top: delta, behavior: "instant" as ScrollBehavior });
      }
    }
    if (!here.graph && !here.lean) return;
    viewKept.current = undefined;
    if (here.at) selfAt.current = here.at;
    navigate({ ...here, graph: undefined, lean: undefined }, { replace: true });
  }, [pdfOn, pdfByAt, readingLine]);

  const referenceLanding = useRef<HTMLElement | null>(null);
  const clearReferenceLanding = useCallback(() => {
    const block = referenceLanding.current;
    if (!block) return;
    block.removeAttribute("data-reference-landing");
    block.style.removeProperty("--reference-topic");
    referenceLanding.current = null;
  }, []);

  /**
   * Auto and Escape: let go of what was selected and follow the paper from where the
   * reader now is. The paper stays in place, and an explicit view choice stays in effect.
   */
  const closeLean = useCallback(() => {
    setGraphPick(null);
    graphOrigin.current = null;
    setHeld(null);
    setSheetCollapsed(false);
    referenceOrigin.current = null;
    referenceNavigation.current++;
    setVisitedReference(null);
    clearReferenceLanding();
    setReferencePin(null);
    releaseInPlace();
  }, [releaseInPlace, clearReferenceLanding]);

  const closeMap = useCallback(() => {
    showMap(false);
    closeLean();
    requestAnimationFrame(() => showPaneRef.current?.focus({ preventScroll: true }));
  }, [showMap, closeLean]);

  /**
   * Closing the pane on a narrow window: the inspector closes over a selection that stays, with a
   * bar at the foot to reopen it or let it go. With nothing selected there is nothing to keep.
   */
  const closeSheet = useCallback(() => {
    setSheetOpen(false);
    requestAnimationFrame(() => showPaneRef.current?.focus({ preventScroll: true }));
    const here = hereRef.current;
    if (here.node || here.decl || heldRef.current) setSheetCollapsed(true);
    else if (here.lean || here.graph) navigate({ ...here, lean: undefined, graph: undefined }, { replace: true });
  }, []);

  // Underlines carry their topics' colours unless this reader turned that off.
  useLayoutEffect(() => applyTones(readTones()), []);
  // A selection made while the pane is hidden brings the pane back beside the paper, where there is
  // room for both; the reader's stored choice to hide it is left as it is.
  const subjectKey = `${route.node ?? ""}|${route.at ?? ""}|${route.decl ?? ""}|${held ? "p" : ""}`;
  useEffect(() => {
    if (paneRoom && !mapShown && (route.node || route.decl || held)) setMapShown(true);
    // Only when the subject changes.
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [subjectKey]);

  const dismissVisit = useCallback(() => {
    patchHistoryState({ lxVisit: undefined });
    setVisit(null);
  }, []);

  // While a visit is open the paper underneath keeps its place and leaves the tab order.
  useEffect(() => {
    if (!route.beside) return;
    const root = document.documentElement;
    const previous = root.style.overflow;
    root.style.overflow = "hidden";
    return () => {
      root.style.overflow = previous;
    };
  }, [route.beside]);

  // ---- Pointing ------------------------------------------------------------------------

  const pointTimer = useRef(0);
  const leaveTimer = useRef(0);

  /** Light a statement now, and after a dwell let the right page preview it. Moving off restores. */
  const pointAt = useCallback(
    (t: number | null, record?: string) => {
      window.clearTimeout(leaveTimer.current);
      if (t === pointed.current && t !== null) return;
      window.clearTimeout(pointTimer.current);
      pointed.current = t;
      statements.light("point", t);
      if (t === null && !record) {
        leaveTimer.current = window.setTimeout(() => {
          paneHover.current?.(null);
          signals.point.set(null);
        }, 60);
        return;
      }
      const id = record ?? ties.index.ties[t!].record;
      paneHover.current?.(new Set([id]));
      pointTimer.current = window.setTimeout(() => signals.point.set({ tie: t, record: id }), POINT_DWELL);
    },
    [statements, signals, ties],
  );
  pointAtRef.current = pointAt;
  useEffect(
    () => () => {
      window.clearTimeout(pointTimer.current);
      window.clearTimeout(leaveTimer.current);
    },
    [],
  );

  const onPaperPointer = (event: React.PointerEvent) => {
    if (event.pointerType === "touch") return;
    // Words sliding under a still pointer are not the reader pointing at them.
    if (performance.now() - movedAt.current < 120) return;
    const target = event.target as Element;
    const mark = target.closest?.<HTMLElement>("[data-t]");
    if (mark) {
      signals.caption.set(null);
      pointAt(statementOf(ties, Number(mark.dataset.t)));
      return;
    }
    pointAt(null);
    const anchor = target.closest?.<HTMLElement>("[data-passage]")?.dataset.passage;
    signals.caption.set(anchor && target.closest(".part__text") ? anchor : null);
  };

  const onPaperLeave = () => {
    pointAt(null);
    signals.caption.set(null);
  };

  const onPaperFocus = (event: React.FocusEvent) => {
    const mark = (event.target as Element).closest?.<HTMLElement>("[data-t]");
    if (mark) pointAt(statementOf(ties, Number(mark.dataset.t)));
  };

  // ---- Keys ----------------------------------------------------------------------------

  const stepModel = useMemo(() => pdfOn
    ? { ...ties, stops: ties.stops.filter((t) => pdfByAt.get(ties.index.ties[t].at)?.boxes.length) }
    : ties, [pdfOn, pdfByAt, ties]);

  const referencePinRef = useRef(referencePin);
  referencePinRef.current = referencePin;
  /** Where a step from the reading line starts. */
  const stepFromHere = useCallback((): StepFrom => ({
    unstarted: unstarted.current,
    pinned: pinRef.current?.tie ?? referencePinRef.current?.tie ?? null,
    segment: currentSegment.current,
    part: signals.part.get(),
  }), [signals]);
  const stepWays = useMemo(() => ({
    stops: stepModel.stops,
    stepFrom: (segment: number, by: 1 | -1) => stepFrom(stepModel, segment, by),
    segmentOf: (t: number) => ties.segmentsOf[t][0],
    partOf: (t: number) => statements.partOf(t),
    side: (t: number): Side => {
      if (pdfOn) {
        // In the PDF the reading line's place in the text is a byte; a slice ending before it is passed.
        const end = /^b\d+-(\d+)$/.exec(ties.index.ties[t].at)?.[1];
        const byte = pdfByte.current;
        return end === undefined || byte === undefined ? undefined : Number(end) <= byte ? "above" : "below";
      }
      const extent = statements.extent(t);
      return extent ? (extent.bottom <= readingLine() ? "above" : "below") : undefined;
    },
  }), [stepModel, ties, statements, pdfOn, readingLine]);

  previewHere.current = () => {
    if (overviewRef.current || (pdfOnly && !pdfOn) || !stepModel.stops.length) return null;
    const here = hereRef.current;
    if (pinRef.current || heldRef.current || here.node || here.decl || graphPickRef.current || referenceOrigin.current) return null;
    const from = stepFromHere();
    // A link at the reading line is followed, not previewed.
    if (from.segment !== null || (signals.follow.get().part === null && !from.unstarted)) return null;
    return linkPreview(from, stepWays, (t) => ties.index.ties[t].at);
  };
  // A selection let go, a format changed: what the line previews is asked again where the reader is.
  useEffect(() => {
    setReadingFollow(signals.follow.get());
  }, [pin, held, route.decl, graphPick, pdfOn, setReadingFollow, signals]);
  useLayoutEffect(() => {
    const paint = () => statements.light("next", preview.get()?.tie ?? null);
    paint();
    return preview.subscribe(paint);
  }, [preview, statements]);

  /** Move to a tied statement in the displayed edition, using the same path for keys and buttons. */
  const step = useCallback(
    (by: 1 | -1, focusedMark?: HTMLElement) => {
      // Between statements the step starts from where the reader is, not from the paper's start.
      if (pdfOnly && !pdfOn) return;
      const here = hereRef.current;
      const manual = !!(pinRef.current || heldRef.current || here.decl);
      // The link the paper previews is the one this step lands on, whatever has come under the line since.
      const shown = manual ? null : preview.get();
      const next = shown && (by > 0 ? shown.kind === "next" : shown.kind === "last")
        ? shown.tie
        : stepTarget(by, stepFromHere(), stepWays);
      if (next == null) return;
      unstarted.current = false;
      if (graphPickRef.current) {
        setGraphPick(null);
        graphOrigin.current = null;
      }
      const tie = ties.index.ties[next];
      if (referenceOrigin.current) {
        referenceOrigin.current = null;
        referenceNavigation.current++;
        setVisitedReference(null);
        clearReferenceLanding();
        setReferencePin(null);
      }
      const request = ++stepRequest.current;
      const isCurrent = () => stepRequest.current === request;
      if (manual || pdfOn) {
        const page = pdfOn ? pdfByAt.get(tie.at)?.boxes[0]?.[0] : undefined;
        if (pdfOn) writeEntry("pdfOrigin", undefined);
        selfAt.current = tie.at;
        navigate({ ...here, node: manual ? tie.record : undefined, at: tie.at, decl: undefined, declModule: undefined, anchor: undefined, page }, { replace: true });
      }
      if (pdfOn) return;
      stepped.current = true;
      current.current = next;
      currentSegment.current = ties.segmentsOf[next][0];
      statements.light("on", next);
      // A button press picks a specific annotation. The scroll hold still
      // applies when the reader moves the paper by hand.
      if (!manual) {
        const part = statements.partOf(next);
        setReadingFollow({ tie: next, anchor: doc.parts[part]?.anchor ?? null, part });
      }
      update.current();
      void landSlice(tie.at, { node: tie.record, smooth: "always", isCurrent }).then((landed) => {
        // Keep focus on the keyboard or toolbar control the reader is using. Only move it
        // between marks when it was already on a mark, so Auto does not draw a focus ring.
        if (!landed || !isCurrent() || !focusedMark?.matches(":focus")) return;
        statements.rove(next);
        statements.first(next)?.focus({ preventScroll: true });
      });
    },
    [doc, ties, statements, setReadingFollow, landSlice, pdfOn, pdfOnly, pdfByAt, clearReferenceLanding, preview, stepFromHere, stepWays],
  );

  useEffect(() => {
    const onKey = (event: KeyboardEvent) => {
      if (event.defaultPrevented || document.querySelector("[data-modal-open]")) return;
      const target = event.target as HTMLElement | null;
      const typing = !!target?.closest?.("input, textarea, select, [contenteditable]");
      if (event.key === "Escape") {
        if (action) setAction(null);
        else if (route.beside) {
          event.preventDefault();
          closeVisit();
        } else if (graphPickRef.current) {
          // Back to what the pane showed before the graph click; the paper has not moved.
          event.preventDefault();
          setGraphPick(null);
          graphOrigin.current = null;
        } else if (inspect && (mid || paneOn)) {
          event.preventDefault();
          closeInspector();
        } else if (sectionsSide) {
          event.preventDefault();
          setSectionsSide(false);
        } else if (!paneOn && sheetShownRef.current) {
          event.preventDefault();
          closeSheet();
        } else if (hereRef.current.node || hereRef.current.decl || held) {
          event.preventDefault();
          closeLean();
        }
        return;
      }
      if (typing || event.isComposing || event.metaKey || event.ctrlKey || event.altKey || route.beside) return;
      const mark = target?.closest<HTMLElement>(".paper [data-t]");
      const focusedMark = mark && mark === target ? mark : undefined;
      if (event.key === "g") {
        event.preventDefault();
        setMode(modeRef.current === "lean" ? "graph" : "lean");
      } else if (event.key === "j" || event.key === "k") {
        event.preventDefault();
        step(event.key === "j" ? 1 : -1, focusedMark);
      } else if (!event.shiftKey && (event.key === "ArrowRight" || event.key === "ArrowLeft")) {
        if (!stepModel.stops.length || document.querySelector("dialog[open]")) return;
        event.preventDefault();
        step(event.key === "ArrowRight" ? 1 : -1, focusedMark);
      } else if (mark && (event.key === "ArrowDown" || event.key === "ArrowUp")) {
        // Vertical arrows still move between focused statements.
        event.preventDefault();
        step(event.key === "ArrowDown" ? 1 : -1, focusedMark);
      } else if (event.key === "Enter" || (event.key === " " && mark)) {
        // Enter on a control belongs to that control.
        if (target && target !== document.body && !mark) return;
        const t = mark ? statementOf(ties, Number(mark.dataset.t)) : current.current;
        if (t === null) return;
        event.preventDefault();
        openedByKey.current = t;
        focusLean.current = true;
        openStatement(t);
      }
    };
    window.addEventListener("keydown", onKey);
    return () => window.removeEventListener("keydown", onKey);
  }, [route.beside, inspect, sectionsSide, mid, action, closeVisit, closeInspector, sheetOpen, paneOn, closeSheet, closeLean, step, stepModel, openStatement, setMode, held]);

  // ---- Clicks inside the paper ---------------------------------------------------------

  const downAt = useRef<{ x: number; y: number } | null>(null);
  const pinTimer = useRef(0);

  const onPaperClick = (event: React.MouseEvent) => {
    const target = event.target as Element;
    const a = target.closest?.("a");
    if (event.button !== 0) return;
    if (target.closest?.(".ref-inset")) return;
    if (!a) {
      const pick = target.closest?.<HTMLElement>(".para-pick");
      const picked = pick ? statements.blockOf(pick) : null;
      if (picked) {
        holdParagraph(picked);
        return;
      }
      if (target.closest?.("button")) return;
      const mark = target.closest?.<HTMLElement>("[data-t]");
      // The browser counts a click soon after the last as a double click, wherever the words have
      // moved to. It only selects a word while the first click is still waiting.
      const waiting = pinTimer.current !== 0;
      window.clearTimeout(pinTimer.current);
      pinTimer.current = 0;
      if (event.detail > 1 && waiting) return;
      // A drag or a selection is reading, not asking.
      const down = downAt.current;
      // A finger's tap lands a few pixels from where it went down (the browser nudges it to a target).
      const slack = (event.nativeEvent as PointerEvent).pointerType === "touch" ? 12 : 5;
      const moved = !!down && Math.hypot(event.clientX - down.x, event.clientY - down.y) > slack;
      const selection = window.getSelection();
      if (moved || (selection && !selection.isCollapsed && selection.toString().trim())) return;
      if (!mark) return;
      const t = statementOf(ties, Number(mark.dataset.t));
      if (t === null) return;
      // The second click of a double click selects a word; wait to see that it does not come.
      if ((event.nativeEvent as PointerEvent).pointerType === "touch") openStatement(t);
      else
        pinTimer.current = window.setTimeout(() => {
          pinTimer.current = 0;
          openStatement(t);
        }, 210);
      return;
    }
    // A phrase whose words are all one link opens its Lean like any phrase; the link stays a
    // modified click away (a new tab or window).
    const linked = a.closest<HTMLElement>("[data-t]") ?? a.querySelector<HTMLElement>("[data-t]");
    if (linked && !(event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) && linked.textContent?.trim() === a.textContent?.trim()) {
      const t = statementOf(ties, Number(linked.dataset.t));
      if (t !== null && ties.index.ties[t].phrase) {
        event.preventDefault();
        openStatement(t);
        return;
      }
    }
    const href = a.getAttribute("href") ?? "";
    const from = a.closest<HTMLElement>("[data-passage]")?.dataset.passage ?? doc.parts[signals.part.get()]?.anchor;
    if (a.dataset.companion !== undefined && a.closest(".part__text")) {
      if (event.metaKey || event.ctrlKey || event.shiftKey) return; // the browser opens it in a new tab or window
      event.preventDefault();
      const target = a.dataset.companion as Stage;
      const fragment = companionAnchor(structures[target], a.dataset.fragment);
      if (event.altKey) go({ view: "read", stage: target, anchor: fragment || undefined }, { visit: originHere(from) });
      else openVisit(from, { stage: target, anchor: fragment });
      return;
    }
    if (href.startsWith("#") && href.length > 1 && !event.metaKey && !event.ctrlKey && !event.shiftKey && !event.altKey) {
      event.preventDefault();
      jumpWithHistory(decodeURIComponent(href.slice(1)), a.closest(".paper-contents") !== null);
    }
  };

  /** An explicit jump (outline, breadcrumb, in-text reference): a history stop of its own. */
  const jumpWithHistory = (id: string, focus: boolean) => {
    selfAnchor.current = id;
    go({ ...here, anchor: id, at: undefined, node: undefined, beside: undefined });
    void jumpTo(id, { smooth: true, focus });
  };

  /** A line of the paper found by search: a history stop, marked where it lands. */
  const jumpToLine = (line: number) => {
    go({ ...here, at: String(line), node: undefined, beside: undefined });
  };

  /**
   * The switch between the authors' paper and the adapted edition. It keeps the reader's place by
   * paragraph (the change map's alignment), keeps the view and the pane, and lets a selection go,
   * because its words belong to the text being left.
   */
  /**
   * Put the paragraph at a source line under the reading line: its part is rendered, the page is
   * scrolled to it, and held there while late parts and fonts settle, until the reader scrolls.
   */
  const landAtLine = useCallback(
    async (line: number) => {
      const body = bodyRef.current;
      if (!body) return;
      const part = doc.parts.findIndex((p) => !p.blank && p.lines.start <= line && p.lines.end >= line);
      if (part < 0) return;
      await body.ensure([part - 1, part, part + 1].filter((k) => k >= 0 && k < doc.parts.length));
      const find = () => {
        const blocks = Array.from(body.partElement(part)?.querySelectorAll<HTMLElement>(".part__text [data-line]") ?? []).filter(
          (el) => !el.parentElement?.closest(".part__text [data-line]"),
        );
        return blocks.filter((el) => Number(el.dataset.line) <= line).pop() ?? blocks[0] ?? null;
      };
      let touched = false;
      const touch = () => (touched = true);
      for (const type of ["wheel", "keydown", "touchstart", "pointerdown"]) window.addEventListener(type, touch, { once: true, passive: true });
      const land = () => {
        const el = find();
        if (!el || touched) return;
        // scrollIntoView lays the text out first (parts far from the window are not laid out), then
        // the reading line is made room for.
        const off = el.getBoundingClientRect().top - (readingTop() + 16);
        if (Math.abs(off) <= 4) return;
        el.scrollIntoView({ block: "start", behavior: "instant" as ScrollBehavior });
        window.scrollBy({ top: el.getBoundingClientRect().top - (readingTop() + 16), behavior: "instant" as ScrollBehavior });
        body.hold(el);
      };
      land();
      for (const ms of [120, 400, 900, 1600, 2600]) window.setTimeout(land, ms);
    },
    [doc, readingTop],
  );
  useEffect(() => {
    if (!carried) return;
    let live = true;
    // Let go of the place once this reader has held it a moment (a reader that unmounts at once leaves it for the next).
    const done = window.setTimeout(() => live && clearPlace(), 1200);
    if (!route.pdf) void landAtLine(carried.line);
    return () => {
      live = false;
      window.clearTimeout(done);
    };
    // Once, when the switch opened this text.
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, []);
  const switchEdition = (to: "authors" | "adapted", fromLine?: number) => {
    if (!ADAPTED || !changeMap || !side || to === side) return;
    const line = fromLine ?? (route.pdf ? lineInPdf() : lineInView(paperRef.current, readingTop()));
    const place = line !== null ? counterpart(changeMap, side, line) : null;
    const target = to === "adapted" ? ADAPTED.slot : ADAPTED.of;
    carryPlace({
      stage: target,
      line: place?.line ?? 1,
      notice: place && !place.exact ? (side === "adapted" ? "This paragraph has no counterpart in the authors’ paper." : "This paragraph has no counterpart in the adapted edition.") : null,
    });
    navigate({ view: "read", stage: target, lean: route.lean, graph: route.graph, pdf: route.pdf, page: undefined });
  };

  /** From the map: the paper goes to the selected statement. */
  const openFromMap = useCallback(
    (id: string) => {
      const statement = statementFor(ties, id);
      const tie = statement !== null ? ties.index.ties[statement] : null;
      const to = { ...hereRef.current, node: id, at: tie?.at, decl: undefined, declModule: undefined, beside: undefined };
      if (tie && hereRef.current.at === tie.at) void landSlice(tie.at, { smooth: true, node: id });
      const opened = nextOpened();
      go(to);
      writeEntry(OPENED, opened);
    },
    [go, ties, landSlice, nextOpened],
  );

  /** The name of what the pane shows: a card chosen in its graph, else the selected or followed statement. */
  const paneTitle = (pick: GraphInspection | null): string | undefined => {
    const recordName = (record: string) => graphRecordTitle(record) ?? shortTitle(record, graph.nodes.get(record)?.label ?? record);
    if (pick?.decl) return declTitle(alignment, pick.decl.name) ?? pick.decl.name.slice(pick.decl.name.lastIndexOf(".") + 1);
    if (pick?.record) return recordName(pick.record);
    const t = pinRef.current?.tie ?? signals.shownTie.get()?.tie ?? null;
    if (t === null || !ties.index.ties[t]) return undefined;
    const record = ties.index.ties[t].record;
    return (isPhraseLayer(ties) && phraseTitle(ties, t)) || (record ? recordName(record) : undefined);
  };
  const paneTitleRef = useRef(paneTitle);
  paneTitleRef.current = paneTitle;

  /**
   * A card or name chosen among a selection's neighbours in the graph (what it uses, what uses it):
   * the pane turns to it and the paper stays where it is, with no history entry. The place before
   * the first such click is kept for Return to original, through any number of further clicks.
   */
  const inspectFromGraph = useCallback(
    (id: string, decl?: { name: string; module?: string }) => {
      if (!graphPickRef.current || !graphOrigin.current) {
        const here = hereRef.current;
        // The exact place, measured now: the entry's generic saved position can drift before Return.
        graphOrigin.current = {
          key: entryKey(), graph: here.graph, lean: here.lean, held: heldRef.current,
          position: pdfOn ? null : measurePosition(), y: window.scrollY, pdf: pdfOn ? pdfPlaceAtLine() : null,
        };
      }
      // In the PDF only a statement with a mark on its pages is somewhere Go can land.
      const placed = (t: number) => !pdfOn || !!pdfByAt.get(ties.index.ties[t].at)?.boxes[0];
      let statement: number | null = null;
      if (decl) {
        // The declaration's statements, by its module when the graph names one; with no module, only when unambiguous.
        const matches = ties.stops.filter((t) => {
          const tie = ties.index.ties[t];
          const rows = [...(tie.name ? [{ name: tie.name, module: tie.module }] : []), ...(tie.rows ?? [])];
          return rows.some((row) => row.name === decl.name && (!decl.module || !row.module || row.module === decl.module));
        });
        const modules = new Set(matches.flatMap((t) => {
          const tie = ties.index.ties[t];
          return [...(tie.name === decl.name && tie.module ? [tie.module] : []), ...(tie.rows ?? []).filter((row) => row.name === decl.name && row.module).map((row) => row.module)];
        }));
        statement = !decl.module && modules.size > 1 ? null : (matches.find(placed) ?? null);
      } else {
        const named = statementFor(ties, id);
        // The record's own statement, else another of its statements the PDF marks.
        statement = named !== null && placed(named) ? named : (ties.byRecord.get(id)?.find((t) => ties.stops.includes(t) && placed(t)) ?? null);
      }
      // A passage of the typeset text is no destination in the PDF.
      const target = inspectionTarget(statement, (t) => ties.index.ties[t].at, decl || pdfOn ? null : firstPassageFor(structure, [id]));
      pickTrail.current.push({ pick: graphPickRef.current, title: paneTitleRef.current(graphPickRef.current) });
      setGraphPick(decl ? { decl, target } : { record: id, target });
      setSheetCollapsed(false);
    },
    [ties, structure, pdfOn, pdfByAt],
  );
  /** The pick's destination in the format on screen: none when the PDF cannot land on it. */
  const pickTarget = (pick: GraphInspection | null) => {
    const target = pick?.target;
    if (!target || !pdfOn) return target ?? null;
    return "at" in target && pdfByAt.get(target.at)?.boxes[0] ? target : null;
  };

  /** Back: the pane shows what it showed before the last card chosen in its graph, down to the selection itself. */
  const backFromGraph = useCallback(() => {
    const previous = pickTrail.current.pop()?.pick ?? null;
    if (!previous) graphOrigin.current = null;
    setGraphPick(previous);
    setSheetCollapsed(false);
  }, []);
  /** The name of what Back returns to, recorded when the pane left it. */
  const backTitle = graphPick ? pickTrail.current[pickTrail.current.length - 1]?.title : undefined;

  /** Go to passage: the paper follows the graph selection's mapped passage, as one history entry. */
  const goToGraphPick = () => {
    const pick = graphPickRef.current;
    const origin = graphOrigin.current;
    const target = pickTarget(pick);
    if (!target || !origin) return;
    const here = hereRef.current;
    setGraphPick(null);
    graphOrigin.current = null;
    setHeld(null);
    const clear = { node: undefined, decl: undefined, declModule: undefined, beside: undefined };
    if ("at" in target) {
      const page = pdfOn ? pdfByAt.get(target.at)?.boxes[0]?.[0] : undefined;
      go({ ...here, ...clear, anchor: undefined, at: target.at, page });
      if (!pdfOn && here.at === target.at) void landSlice(target.at, { smooth: true });
    } else {
      go({ ...here, ...clear, at: undefined, anchor: target.anchor, page: undefined });
      if (!pdfOn && here.anchor === target.anchor) void jumpTo(target.anchor, { smooth: true });
    }
    writeEntry(GRAPH_RETURN, { key: origin.key, graph: origin.graph, lean: origin.lean, position: origin.position, y: origin.y, pdf: origin.pdf } satisfies GraphReturn);
    graphReturning.current = null;
    graphHeld.current = { key: origin.key, held: origin.held };
    setGraphReturnShown((n) => n + 1);
  };
  const graphHeld = useRef<{ key: string; held: HeldParagraph | null } | null>(null);

  /** Return to original: Back to the entry before the first graph click, its place, view and paragraph. */
  const returnFromGraph = () => {
    const back = readEntry<GraphReturn>(GRAPH_RETURN);
    if (!back) return;
    const held = graphHeld.current?.key === back.key ? graphHeld.current.held : null;
    graphReturning.current = { ...back, held };
    window.history.back();
  };
  const dismissGraphReturn = () => {
    writeEntry(GRAPH_RETURN, undefined);
    setGraphReturnShown((n) => n + 1);
  };

  /** A declaration's card becomes the subject as one history entry. */
  const openDeclHere = useCallback(
    (name: string, module?: string) => {
      const opened = nextOpened();
      go({ ...hereRef.current, node: undefined, at: undefined, decl: name, declModule: module, beside: undefined });
      writeEntry(OPENED, opened);
    },
    [go, nextOpened],
  );

  /** A paragraph chosen by its control in the margin: every link in it, in the order of the text. */
  const holdParagraph = (block: HTMLElement) => {
    const anchor = block.closest<HTMLElement>("[data-passage]")?.dataset.passage ?? doc.parts[signals.part.get()]?.anchor ?? null;
    const tied = [...new Set([...(block.matches("[data-t]") ? [block] : []), ...block.querySelectorAll<HTMLElement>("[data-t]")].map((el) => statementOf(ties, Number(el.dataset.t))).filter((t): t is number => t !== null))];
    const records = [...new Set(tied.map((t) => ties.index.ties[t].record))].filter((id) => graph.nodes.has(id));
    const decl = records.length ? undefined : tied.map((t) => ties.index.ties[t].rows?.[0]?.name).find((name) => !!name);
    // One selection at a time: the paragraph takes the place of any selected words.
    if (hereRef.current.node || hereRef.current.decl) releaseInPlace();
    setHeld({ anchor, records, decl, ties: tied, block });
    setSheetCollapsed(false);
    if (!paneOn) setSheetOpen(true);
  };
  useEffect(() => statements.holdBlock(held?.block ?? null), [statements, held]);

  // ---- Selections ----------------------------------------------------------------------

  useEffect(() => {
    let pointerDown = false;
    let timer = 0;
    const evaluate = () => {
      const sel = window.getSelection();
      const root = paperRef.current;
      if (!sel || sel.isCollapsed || !sel.rangeCount || !root || !sel.toString().trim()) {
        setAction(null);
        return;
      }
      const range = sel.getRangeAt(0);
      const partOf = (node: Node) => (node instanceof Element ? node : node.parentElement)?.closest<HTMLElement>("[data-part]");
      const a = partOf(range.startContainer);
      const b = partOf(range.endContainer);
      if (!a || !b || !root.contains(a) || !root.contains(b) || (!a.querySelector(".part__text") && !a.closest(".part__text"))) {
        setAction(null);
        return;
      }
      const i = Number(a.dataset.part);
      const j = Number(b.dataset.part);
      const passages = passagesBetween(doc.parts, i, j);
      if (!passages) {
        setAction(null);
        return;
      }
      const rects = Array.from(range.getClientRects()).filter((r) => r.width > 0 && r.height > 0);
      const first = rects[0] ?? range.getBoundingClientRect();
      const below = first.top < readingTop() + 52;
      const anchorRect = below ? (rects[rects.length - 1] ?? first) : first;
      const rootRect = root.getBoundingClientRect();
      const x = Math.min(Math.max(anchorRect.left + anchorRect.width / 2 - rootRect.left, 110), rootRect.width - 110);
      const y = (below ? anchorRect.bottom + 10 : anchorRect.top - 10) - rootRect.top;
      const span = selectionSpan(doc.parts, i, j);
      setAction({ start: span.start, end: span.end, passages, x, y, below });
    };
    const onChange = () => {
      window.clearTimeout(timer);
      if (pointerDown) return;
      timer = window.setTimeout(evaluate, 160);
    };
    const onDown = (event: PointerEvent) => {
      if ((event.target as Element).closest?.(".select-action")) return;
      pointerDown = true;
    };
    const onUp = () => {
      if (!pointerDown) return;
      pointerDown = false;
      window.clearTimeout(timer);
      timer = window.setTimeout(evaluate, 60);
    };
    document.addEventListener("selectionchange", onChange);
    document.addEventListener("pointerdown", onDown);
    document.addEventListener("pointerup", onUp);
    return () => {
      document.removeEventListener("selectionchange", onChange);
      document.removeEventListener("pointerdown", onDown);
      document.removeEventListener("pointerup", onUp);
      window.clearTimeout(timer);
    };
  }, [doc, readingTop]);

  // ---- Layout --------------------------------------------------------------------------

  const names = PAPER_NAMES[stage];
  const status = statusWords(structure.state, structure.review_state);
  const pdfLabel = side === "adapted" ? ADAPTED?.pdfs[0]?.label : undefined;
  const pdf = pdfOwn ? { href: route.page ? `${pdfFile}#page=${route.page}` : pdfFile, pages: pdfOwn.pages, label: pdfLabel } : undefined;
  const pdfPage = useRef<number | null>(null);
  const pdfByte = useRef<number | undefined>(undefined);
  // The first link the PDF marks, by its place in the text and its first box.
  const firstPdfStop = pdfOn ? stepModel.stops[0] : undefined;
  const firstPdf = useMemo(() => {
    if (firstPdfStop === undefined) return null;
    const at = ties.index.ties[firstPdfStop].at;
    const start = /^b(\d+)-\d+$/.exec(at)?.[1];
    return { start: start === undefined ? undefined : Number(start), page: pdfByAt.get(at)?.boxes[0]?.[0] };
  }, [firstPdfStop, ties, pdfByAt]);
  const followPdf = useCallback((measured: string | undefined, byte?: number, page?: number) => {
    const here = hereRef.current;
    const addressed = !scrolledPdf.current && !!here.at && measured === here.at;
    // Before the first link the PDF reports the nearest mark in reach; it is not read until the line reaches it.
    const beforeFirst = !addressed && (
      byte !== undefined && firstPdf?.start !== undefined ? byte < firstPdf.start
        : page !== undefined && firstPdf?.page !== undefined ? page < firstPdf.page
          : !here.at && (here.page ?? 1) === 1);
    const at = beforeFirst ? undefined : measured;
    const tie = statementAt(undefined, at);
    // Between marks the PDF's reading line still has a place in the text, which steps start from.
    const byteAt = byte === undefined ? -1 : doc.parts.findIndex((p) => p.span.end > byte);
    const part = tie !== null ? statements.partOf(tie) : byteAt >= 0 ? byteAt : byte === undefined ? 0 : doc.parts.length - 1;
    current.current = tie;
    currentSegment.current = tie === null ? null : ties.segmentsOf[tie][0];
    signals.part.set(part);
    setReadingFollow({ tie, anchor: tie === null ? null : ties.index.ties[tie].anchor, part, atTop: beforeFirst });
  }, [doc, signals, setReadingFollow, statements, statementAt, ties, firstPdf]);
  useLayoutEffect(() => {
    if (!pdfOn) return;
    scrolledPdf.current = false;
    // Open exact statements before the PDF's smooth landing reports its reading line.
    const at = pdfReadingAt(pdfByAt, route.at, undefined, false);
    if (at) followPdf(at);
  }, [pdfOn, route.at, route.page, pdfByAt, followPdf]);
  const onPdfPosition = useCallback((page: number, at: string | undefined, byte?: number) => {
    pdfPage.current = page;
    pdfByte.current = byte;
    followPdf(pdfReadingAt(pdfByAt, hereRef.current.at, at, scrolledPdf.current), byte, page);
  }, [pdfByAt, followPdf]);
  // A PDF page can contain many paragraphs. Remember the exact text position for a
  // round trip on the same page. A new PDF selection or a different page takes precedence.
  const textReturn = useRef<ReadingPosition | null>(null);
  useLayoutEffect(() => {
    if (!pdfOn && textReturn.current) {
      const position = textReturn.current;
      textReturn.current = null;
      void restorePosition(position);
    }
  }, [pdfOn, restorePosition]);

  // When switching editions inside the PDF, the alignment gives a line in the new
  // text. Find its page in that edition, whose pagination may be quite different.
  const carriedPdfPage = useMemo(() => {
    if (!carried || !pdfMarks || !route.pdf || route.page) return null;
    return pageAtByte(pdfMarks, doc.byteOfLine(carried.line)) ?? 1;
  }, [carried, pdfMarks, route.pdf, route.page, doc]);
  useEffect(() => {
    if (!carried || !carriedPdfPage) return;
    writeEntry("pdfOrigin", { page: carriedPdfPage, at: route.at, position: null, line: carried.line } satisfies PdfOrigin);
    navigate({ ...route, page: carriedPdfPage }, { replace: true });
  }, [carried, carriedPdfPage, route]);

  // A mark near the edge of a page can put the neighboring page under the observer
  // when the PDF centers it. Only the reader's own scroll chooses a different page.
  const pageInView = () => (scrolledPdf.current ? pdfPage.current : null) ?? route.page ?? carriedPdfPage ?? 1;
  const pdfOrigin = pdfOn ? readEntry<PdfOrigin>("pdfOrigin") : null;
  const samePdfOrigin = () =>
    !scrolledPdf.current && pdfOrigin?.page === pageInView() && pdfOrigin.at === route.at ? pdfOrigin : null;
  const atInPdf = () => {
    const page = pageInView();
    if (route.at && page === route.page) return route.at;
    return pdfMarks ? atOnPage(pdfMarks, page) ?? undefined : undefined;
  };
  const lineInPdf = () => {
    const at = atInPdf();
    return samePdfOrigin()?.line ?? (scrolledPdf.current && pdfByte.current !== undefined ? doc.lineOfByte(pdfByte.current) : undefined) ?? (at ? resolveAt(doc, at)?.start : undefined) ?? null;
  };
  const showPdf = (on: boolean) => {
    if (!pdfMarks || on === pdfOn) return;
    const next = new URL(window.location.href);
    if (on) {
      const position = measurePosition();
      const line = lineInView(paperRef.current, readingTop()) ?? (position ? doc.parts[position.part]?.lines.start : undefined) ?? null;
      const source = line ?? (route.at ? resolveAt(doc, route.at)?.start : undefined);
      const pdfLocation = source === undefined ? null : pdfLocationAtByte(pdfMarks, doc.byteOfLine(source));
      const page = pdfLocation?.page ?? 1;
      const at = route.at;
      writeEntry("pdfOrigin", { page, at, textAt: route.at, pdfLocation: pdfLocation ?? undefined, position, line } satisfies PdfOrigin);
      pdfPage.current = page;
      scrolledPdf.current = false;
      // A format change keeps the current history entry, including on older paper URLs.
      next.searchParams.set("view", "pdf");
      next.searchParams.set("page", String(page));
      navigate(next.href, { replace: true });
    } else {
      const origin = samePdfOrigin();
      textReturn.current = origin?.position ?? null;
      let at = atInPdf();
      if (origin?.position) {
        at = origin.textAt;
        selfAt.current = at;
      } else {
        const line = lineInPdf();
        if (line !== null) at = String(line);
      }
      writeEntry("pdfOrigin", undefined);
      next.searchParams.delete("view");
      next.searchParams.delete("page");
      if (at) next.searchParams.set("l", at);
      else next.searchParams.delete("l");
      const nextRoute = parseRoute(next);
      // A named phrase or result can supply its position from the path itself.
      // Use the paper's address if the PDF reader has since moved elsewhere.
      const target = nextRoute.view === "read" && nextRoute.at === at
        ? next.href
        : { ...route, pdf: undefined, page: undefined, at };
      navigate(target, { replace: true });
    }
  };
  const referenceOrigin = useRef<ReferenceOrigin | null>(null);
  const referenceNavigation = useRef(0);
  const [visitedReference, setVisitedReference] = useState<PaperReferenceTarget | null>(null);
  const awayFromSelection = visitedReference !== null;
  useEffect(() => {
    referenceOrigin.current = null;
    referenceNavigation.current++;
    setVisitedReference(null);
    setReferencePin(null);
    return () => {
      referenceNavigation.current++;
      clearReferenceLanding();
    };
  }, [subjectKey, stage, pdfOn, clearReferenceLanding]);

  const scrollToReference = (target: () => number, navigation: number, done?: () => void) => {
    const from = window.scrollY;
    const started = performance.now();
    const duration = prefersReducedMotion() ? 0 : 300;
    const move = (now: number) => {
      if (referenceNavigation.current !== navigation) return;
      const progress = duration ? Math.min(1, (now - started) / duration) : 1;
      const eased = progress * progress * (3 - 2 * progress);
      window.scrollTo({ top: Math.max(0, from + (target() - from) * eased), behavior: "instant" });
      if (progress < 1) requestAnimationFrame(move);
      else done?.();
    };
    requestAnimationFrame(move);
  };

  const pdfReferencePage = (page: number) =>
    paperRef.current?.querySelector<HTMLElement>(`.pdf-view [data-page="${page}"]`) ?? null;

  const pdfReferenceScroll = (position: PdfLocation, navigation: number, after?: () => void, inset?: number) => {
    const element = pdfReferencePage(position.page);
    const paperWidth = pdfMarks?.pages[position.page - 1]?.[0];
    if (!element || !paperWidth) return;
    scrollToReference(() => element.getBoundingClientRect().top + window.scrollY
      + position.y * element.clientWidth / paperWidth - (inset ?? readingTop() + 16), navigation, after);
  };

  /** Where the PDF's reading line stands: its page, its height there in PDF units, and the column's horizontal place. */
  function pdfPlaceAtLine(): NonNullable<GraphReturn["pdf"]> | null {
    const line = readingTop() + 16;
    const pages = Array.from(paperRef.current?.querySelectorAll<HTMLElement>(".pdf-view [data-page]") ?? []);
    const element = pages.find((page) => page.getBoundingClientRect().bottom >= line) ?? pages.at(-1);
    const page = Number(element?.dataset.page);
    const width = pdfMarks?.pages[page - 1]?.[0];
    const view = element?.closest<HTMLElement>(".pdf-view");
    if (!element || !width || !view) return null;
    // The origin can be in the margin above page one or between pages.
    const y = (line - element.getBoundingClientRect().top) * width / element.clientWidth;
    const x = (view.getBoundingClientRect().left + view.clientWidth / 2 - element.getBoundingClientRect().left) / element.clientWidth;
    return { page, y, inset: line, x, scrolled: scrolledPdf.current };
  }

  /** Return to original in the PDF: the same line of the same page, held while the pages and the PDF's own landing settle. */
  const restoreGraphPdf = useRef<(place: NonNullable<GraphReturn["pdf"]>) => void>(() => undefined);
  restoreGraphPdf.current = (place) => {
    restoring.current?.();
    scrolledPdf.current = place.scrolled;
    const at = () => {
      const sheet = pdfReferencePage(place.page);
      const width = pdfMarks?.pages[place.page - 1]?.[0];
      if (!sheet || !width) return null;
      const view = sheet.closest<HTMLElement>(".pdf-view");
      if (view) view.scrollLeft = Math.max(0, place.x * sheet.clientWidth - view.clientWidth / 2);
      return sheet.getBoundingClientRect().top + window.scrollY + place.y * sheet.clientWidth / width - place.inset;
    };
    restoring.current = restoreScroll({ window: at }, { limit: 20000, settle: 3000, refit: true });
  };

  const followPaperReference = (target: PaperReferenceTarget, key: string) => {
    if (pdfOn && (target.page === undefined || target.y === undefined)) return;
    if (!referenceOrigin.current) {
      if (pdfOn) {
        const place = pdfPlaceAtLine();
        if (!place) return;
        referenceOrigin.current = { format: "pdf", position: { page: place.page, y: place.y }, inset: place.inset, x: place.x, scrolled: place.scrolled };
      } else {
        const position = measurePosition();
        if (!position) return;
        referenceOrigin.current = { format: "text", position };
      }
    }
    if (!pinRef.current) {
      const shown = signals.shownTie.get();
      const tie = shown && ties.index.ties[shown.tie];
      const record = tie?.record ?? (tie?.phrase ? `${PHRASE_RECORD}${tie.phrase}` : null);
      if (shown && record) setReferencePin({ tie: shown.tie, record });
    }
    clearReferenceLanding();
    setVisitedReference(target);
    if (!paneRoom) setSheetCollapsed(true);
    restoring.current?.();
    const navigation = ++referenceNavigation.current;
    requestAnimationFrame(() => {
      if (referenceNavigation.current !== navigation) return;
      if (pdfOn && target.page !== undefined && target.y !== undefined) {
        pdfReferenceScroll({ page: target.page, y: target.y }, navigation);
        return;
      }
      const body = bodyRef.current;
      const line = target.line;
      if (line === undefined) return;
      const part = doc.parts.findIndex((piece) => !piece.blank && piece.lines.start <= line && piece.lines.end >= line);
      if (!body || part < 0) return;
      const nearby = [part - 1, part, part + 1].filter((index) => index >= 0 && index < doc.parts.length);
      void body.ensure(nearby).then(() => {
        if (referenceNavigation.current !== navigation) return;
        body.settle(nearby);
        const mounted = body.partElement(part);
        const equation = /^equation:(?:m\.)?(.+)$/.exec(key)?.[1];
        const display = equation && Array.from(mounted?.querySelectorAll(".math-display[id]") ?? [])
          .find((el) => el.id.toLowerCase() === `eq-${equation}`);
        const element = display || blocksOf(mounted, doc.parts[part].lines.end, { start: line, end: line })[0];
        if (!element) return;
        scrollToReference(() => element.getBoundingClientRect().top + window.scrollY - readingTop() - 16,
          navigation, () => {
            if (element instanceof HTMLElement) {
              if (target.tone !== undefined) element.style.setProperty("--reference-topic", `var(--tone-${target.tone})`);
              element.setAttribute("data-reference-landing", "");
              referenceLanding.current = element;
            }
            body.hold(element);
          });
      });
    });
  };

  const returnToSelected = () => {
    const origin = referenceOrigin.current;
    if (!origin) return;
    referenceOrigin.current = null;
    setVisitedReference(null);
    clearReferenceLanding();
    const navigation = ++referenceNavigation.current;
    const current = () => referenceNavigation.current === navigation;
    const finish = () => { if (current()) setReferencePin(null); };
    if (origin.format === "pdf") {
      pdfReferenceScroll(origin.position, navigation, () => {
        const sheet = pdfReferencePage(origin.position.page);
        const view = sheet?.closest<HTMLElement>(".pdf-view");
        if (view && sheet) view.scrollLeft = Math.max(0, origin.x * sheet.clientWidth - view.clientWidth / 2);
        scrolledPdf.current = origin.scrolled;
        finish();
      }, origin.inset);
    } else {
      void restorePosition(origin.position, current).then(finish);
    }
  };

  // The adapted edition's credit stands beside a link to the authors' paper (and the auxiliary note's marked PDF).
  const after =
    side === "adapted" && ADAPTED ? (
      <a className="adapted-credit-link" href={routeHref({ view: "read", stage: ADAPTED.of })}>Read the authors’ paper.</a>
    ) : undefined;
  const pdfAfter =
    side === "adapted" && ADAPTED
      ? ADAPTED.pdfs.slice(1).map((p) => (
          <span key={p.name}>
            {" · "}
            <a className="pdf-link" href={`${import.meta.env.BASE_URL}pdf/${p.name}`} target="_blank" rel="noopener">{p.label}</a>
          </span>
        ))
      : undefined;
  const inspecting = !!inspect;
  const graphReturn = readEntry<GraphReturn>(GRAPH_RETURN);
  const goTarget = pickTarget(graphPick);
  // Beside the right page the inspector takes the Lean page's place instead of a column.
  const columnInspector = inspecting && mid && !paneOn;
  const outlineAvailable = mid && !(columnInspector && !wide) && !(paneOn && !outlineRoom);
  const outlineColumn = outlineAvailable && !outlineHidden;
  const setOutline = (open: boolean) => {
    outlinePosition.current = pdfOn ? null : measurePosition();
    setOutlineHidden(!open);
    requestAnimationFrame(() => {
      const focus = open ? outlineRef.current?.querySelector<HTMLElement>('input[type="search"]') : sectionsToggleRef.current;
      focus?.focus({ preventScroll: true });
    });
  };
  useLayoutEffect(() => {
    const position = outlinePosition.current;
    outlinePosition.current = null;
    if (position) void restorePosition({ ...position, top: readingTop() });
  }, [outlineColumn, readingTop, restorePosition]);
  const sectionsProps = { entries: outline, counts: countsRef, doc, onJump: (id: string) => jumpWithHistory(id, true), onLine: jumpToLine, topics: ties.index.topics, families: ties.index.families, parts: ties.index.parts };
  const visitOriginPassage = route.beside
    ? visit && visit.stage === stage
      ? (visit.anchor ?? null)
      : route.anchor
        ? (resolveBeside(doc, structure, route.anchor)?.passage ?? null)
        : null
    : null;

  const targets = paperReferences.status === "ready" ? paperReferences.value : null;
  const referenceProps: PaperReferenceProps = {
    referenceTargets: targets ? Object.fromEntries(Object.entries(targets).flatMap(([key, value]) => {
      if (pdfOn) return value.stage || value.pdfFile || (value.page !== undefined && value.y !== undefined) ? [[key, value]] : [];
      if (value.line === undefined) return [];
      const { pdfFile, ...textTarget } = value;
      return [[key, textTarget]];
    })) : undefined,
    onPaperReference: followPaperReference,
    paperReferenceHref: (target) => {
      if (target.pdfFile) return `${import.meta.env.BASE_URL}pdf/${encodeURIComponent(target.pdfFile)}#page=${target.page ?? 1}`;
      const usePdf = pdfOn && (!target.stage || target.page !== undefined);
      return routeHref({ view: "read", stage: target.stage ?? stage, at: target.line?.toString(),
        pdf: usePdf || undefined, page: usePdf ? target.page : undefined });
    },
  };
  const paneProps = {
    ...referenceProps,
    onReturnToSelection: awayFromSelection ? returnToSelected : undefined,
    returnTone: visitedReference?.tone,
    stage,
    structures,
    signals,
    ties,
    readingStops: stepModel.stops,
    readingSourceReady: !(route.pdf || pdfOnly) || pdfOn,
    pin: graphPick ? (graphPick.record ? { record: graphPick.record, tie: null } : null) : (pin ?? referencePin),
    decl: graphPick ? (graphPick.decl?.name ?? null) : (route.decl ?? null),
    declModule: graphPick ? graphPick.decl?.module : route.declModule,
    alignment,
    hoverRef: paneHover,
    onRecord: openFromMap,
    onDecl: openDeclHere,
    onInspect: inspectFromGraph,
    onBack: graphPick ? backFromGraph : undefined,
    backTitle,
    held: graphPick ? null : held,
    onRelease: closeLean,
    placeOf: placeWords,
    onOpenTie: (t: number, land?: boolean) => openStatement(t, undefined, land),
    onMode: setMode,
    onCombine: combinePane,
    graphRequested: route.graph,
    mode,
    onName: openDecl,
    passageHref: links.beside,
    onPoint: pointAt,
    passagePart: (part: number) => (doc.parts[part]?.kind === "passage" ? doc.parts[part].anchor : undefined),
  };

  /** Below 1024px, or with the pane turned off: the inspector over the whole screen, opened on demand. */
  const selectedPin = pin ?? referencePin;
  const sheetAvailable = !paneRoom && !route.beside;
  const sheetSelection = !!selectedPin || !!route.decl || !!held || !!graphPick;
  const sheetShown = sheetAvailable && !sheetCollapsed && (sheetOpen || sheetSelection || !!requestedMode);
  const sheetMounted = sheetShown || (sheetAvailable && sheetCollapsed && sheetSelection);
  sheetShownRef.current = sheetShown;
  const overview = openingMap && requestedMode !== "lean" && (paneOn || sheetShown);
  overviewRef.current = overview;
  const selectedTie = selectedPin?.tie != null ? ties.index.ties[selectedPin.tie] : null;
  const heldPlace = held ? placeWords(held.anchor ?? undefined) : selectedTie ? placeWords(selectedTie.anchor ?? undefined, selectedTie.at) : "";

  // Showing or hiding the pane, or choosing Lean, decides between the map and the preview again.
  useEffect(() => {
    setReadingFollow(signals.follow.get());
  }, [overview, setReadingFollow, signals]);

  const inspector = inspect && (
    <Inspector
      stage={stage}
      target={inspect}
      structures={structures}
      node={route.node ?? null}
      links={links}
      inModal={!mid}
      onSelect={selectRecord}
      onClose={closeInspector}
      onSameTopic={(anchor) => setChooser(anchor)}
      onVisit={(s, anchor) => openVisit(inspect.kind === "passage" ? (inspect.anchor ?? undefined) : doc.parts[signals.part.get()]?.anchor, { stage: s, anchor })}
    />
  );

  return (
    <div
      className={`reader reader--${wide ? "wide" : mid ? "mid" : "narrow"}${columnInspector ? " reader--inspecting" : ""}${outlineColumn ? " reader--outlined" : ""}${paneOn ? " reader--follow" : ""}`}
      onClick={(event) => {
        if (event.defaultPrevented || event.button !== 0 || event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return;
        const link = (event.target as Element).closest<HTMLAnchorElement>("a[href]");
        if (!link || link.target || link.hasAttribute("download") || link.dataset.external !== undefined || link.href !== window.location.href) return;
        // Reopen this exact paper passage without adding a duplicate history entry.
        if (!route.at && !route.anchor && !route.node) return;
        event.preventDefault();
        if (route.at || route.node) void landSlice(route.at, { node: route.node, smooth: true });
        else if (route.anchor) void jumpTo(route.anchor, { smooth: true });
      }}
    >
      {outlineColumn && (
        <aside className="reader__outline" ref={outlineRef} inert={route.beside ? true : undefined}>
          <Heading signals={signals}>{(current) => <OutlineColumn {...sectionsProps} current={current} onCollapse={() => setOutline(false)} />}</Heading>
        </aside>
      )}

      <div
        className="reader__paper"
        ref={paperRef}
        onClick={onPaperClick}
        onClickCapture={(event) => {
          // A reference opens or closes under the paragraph: the statement being read stays
          // the statement being read until the reader scrolls. Its own handler stops the event.
          if ((event.target as Element).closest?.("a[data-ref], .ref-inset")) stepped.current = true;
        }}
        onPointerDown={(event) => (downAt.current = { x: event.clientX, y: event.clientY })}
        onPointerOver={onPaperPointer}
        onPointerLeave={onPaperLeave}
        onFocus={onPaperFocus}
        onBlur={() => pointAt(null)}
        inert={route.beside ? true : undefined}
      >
        {paneOn && (
          <a
            className="skip-link"
            href="#the-proof"
            onClick={(event) => {
              event.preventDefault();
              const pane = document.querySelector<HTMLElement>(".map-pane");
              const to = document.querySelector<HTMLElement>(".lean-page__title") ?? pane;
              if (to === pane) pane?.setAttribute("tabindex", "-1");
              to?.focus({ preventScroll: true });
              if (pinRef.current?.tie != null) openedByKey.current = pinRef.current.tie;
            }}
          >
            Skip to the Lean and the graph
          </a>
        )}
        <div className="reader-strip" ref={stripRef} data-referencing={awayFromSelection || undefined} data-pdf={pdfOn || undefined}>
          {mid && !outlineColumn && (
            <button type="button" className="sections-toggle" ref={sectionsToggleRef} aria-expanded={sectionsSide} onClick={() => outlineAvailable ? setOutline(true) : setSectionsSide(!sectionsSide)}>
              <svg viewBox="0 0 16 16" width="14" height="14" aria-hidden="true">
                <path d="M2.5 4h11M2.5 8h11M2.5 12h7" stroke="currentColor" strokeWidth="1.4" strokeLinecap="round" />
              </svg>
              <span>Sections</span>
            </button>
          )}
          {!mid && (
            <button type="button" className="sections-toggle" onClick={() => setSectionsOpen(true)}>
              <svg viewBox="0 0 16 16" width="14" height="14" aria-hidden="true">
                <path d="M2.5 4h11M2.5 8h11M2.5 12h7" stroke="currentColor" strokeWidth="1.4" strokeLinecap="round" />
              </svg>
              <span className="visually-hidden">Sections</span>
            </button>
          )}
          <Crumbs signals={signals} outline={outline} place={!outlineColumn} phone={phone} hint={ties.stops.length > 0 && !isPhraseLayer(ties)} phrases={isPhraseLayer(ties)} onJump={(id) => jumpWithHistory(id, true)} />
          {(side || (pdfOwn && !pdfOnly)) && (
            <div className="reader-strip__formats">
              {side && (
                <span className="view-toggle edition-switch" role="group" aria-label="Read the authors’ paper or the adapted edition">
                  <button type="button" aria-pressed={side === "authors"} onClick={() => switchEdition("authors")}>Authors’ paper</button>
                  <button type="button" aria-pressed={side === "adapted"} onClick={() => switchEdition("adapted")}>Adapted edition</button>
                </span>
              )}
              {pdfOwn && !pdfOnly && (
                <span className="view-toggle" role="group" aria-label="Read the typeset text or the authors’ PDF">
                  <button type="button" aria-pressed={!pdfOn} onClick={() => showPdf(false)}>Text</button>
                  <button type="button" aria-pressed={pdfOn} disabled={!pdfMarks} onClick={() => showPdf(true)}>PDF</button>
                </span>
              )}
            </div>
          )}
          {!paneRoom && awayFromSelection && (
            <button type="button" className="control reference-return" data-tone={visitedReference?.tone} onClick={returnToSelected}>
              Return to original
            </button>
          )}
          {(ties.stops.length > 0 || pdfOn) && (
            <div className="reader-strip__reading-controls">
              {ties.stops.length > 0 && <StepControls signals={signals} ties={ties} pinned={pin?.tie} previewing={!openingMap} onStep={step} />}
              {pdfOn && <PdfZoom zoom={pdfZoom} onChange={changePdfZoom} />}
            </div>
          )}
          {!paneOn && !sheetShown && (
            <button
              type="button"
              className="control reader-strip__map"
              ref={showPaneRef}
              aria-expanded={false}
              onClick={paneRoom ? () => showMap(true) : () => {
                setSheetCollapsed(false);
                setSheetOpen(true);
              }}
            >
              <svg viewBox="0 0 14 14" width="13" height="13" aria-hidden="true">
                <rect x="1.5" y="1.5" width="11" height="11" rx="1.5" fill="none" stroke="currentColor" strokeWidth="1.3" />
                <path d="M7 1.5v11" stroke="currentColor" strokeWidth="1.3" />
              </svg>
              <span className="reader-strip__word">Show pane</span>
            </button>
          )}
          {goTarget && !route.beside && (
            <div className="reader-strip__visit">
              <button
                type="button"
                className="control reader-strip__return reader-strip__go"
                title={`Go to ${"at" in goTarget ? placeWords(ties.index.ties[goTarget.tie].anchor ?? undefined, goTarget.at) : placeWords(goTarget.anchor)} in the paper`}
                onClick={goToGraphPick}
              >
                Go to passage
                <svg viewBox="0 0 12 12" width="12" height="12" aria-hidden="true">
                  <path d="M4.5 2.5L8 6l-3.5 3.5" fill="none" stroke="currentColor" strokeWidth="1.5" strokeLinecap="round" strokeLinejoin="round" />
                </svg>
              </button>
            </div>
          )}
          {graphReturn && !graphPick && !route.beside && (
            <div className="reader-strip__visit">
              <button type="button" className="control reader-strip__return" onClick={returnFromGraph}>
                <svg viewBox="0 0 12 12" width="12" height="12" aria-hidden="true">
                  <path d="M7.5 2.5L4 6l3.5 3.5" fill="none" stroke="currentColor" strokeWidth="1.5" strokeLinecap="round" strokeLinejoin="round" />
                </svg>
                Return to original
              </button>
              <button type="button" className="reader-strip__dismiss" aria-label="Stay here and remove the button that returns to the original place" onClick={dismissGraphReturn}>
                <svg viewBox="0 0 12 12" width="10" height="10" aria-hidden="true">
                  <path d="M2.5 2.5l7 7M9.5 2.5l-7 7" stroke="currentColor" strokeWidth="1.5" strokeLinecap="round" />
                </svg>
              </button>
            </div>
          )}
          {visit && !route.beside && (
            <div className="reader-strip__visit">
              <button type="button" className="control reader-strip__return" onClick={returnToOrigin}>
                <svg viewBox="0 0 12 12" width="12" height="12" aria-hidden="true">
                  <path d="M7.5 2.5L4 6l3.5 3.5" fill="none" stroke="currentColor" strokeWidth="1.5" strokeLinecap="round" strokeLinejoin="round" />
                </svg>
                Return to {visit.label}
              </button>
              <button type="button" className="reader-strip__dismiss" aria-label={`Stay here and remove the button that returns to ${visit.label}`} onClick={dismissVisit}>
                <svg viewBox="0 0 12 12" width="10" height="10" aria-hidden="true">
                  <path d="M2.5 2.5l7 7M9.5 2.5l-7 7" stroke="currentColor" strokeWidth="1.5" strokeLinecap="round" />
                </svg>
              </button>
            </div>
          )}
        </div>

        {/* Every width shows who made what, the phone too: the paper's own line, then the status
            sentence (in a library paper, that its links, titles, notes and comparisons were made
            with AI and not reviewed). Wide layouts carry it at the head of the outline column. */}
        {doc.creditPart === null && (
          <p className="account-line">
            {names.job} {names.reader}
            {after && <> {after}</>}
            {status && <> {status}</>} {pdf && <PdfLink pdf={pdf} />}
            {pdfAfter}
          </p>
        )}
        {editionNotice && (
          <p className="reader-notice" role="status">
            {editionNotice}
          </p>
        )}
        {isPhraseLayer(ties) && ties.stops.length > 0 && !pdfOn && <p className="reader-hint">{READER_HINT}</p>}
        {notice && (
          <p className="reader-notice" role="status">
            {notice}
          </p>
        )}
        {pdfOn && pdfDisclosure && <p className="account-line" dangerouslySetInnerHTML={{ __html: pdfDisclosure }} />}
        {pdfOn && pdfMarks && (
          <PdfView
            ref={pdfView}
            zoom={pdfZoom}
            onTextFit={setPdfTextFit}
            url={pdfFile}
            label={side === "adapted" ? `Adapted edition · ${pdfLabel ?? "PDF"}` : undefined}
            marks={pdfMarks}
            at={route.at}
            pinned={!!selectedPin}
            selectionAt={referencePin ? selectedTie?.at : undefined}
            shownTie={paperHighlight}
            preview={preview}
            page={route.page}
            position={pdfOrigin?.page === route.page && pdfOrigin?.at === route.at ? pdfOrigin?.pdfLocation : undefined}
            reference={visitedReference?.page !== undefined && visitedReference.y !== undefined
              ? { page: visitedReference.page, y: visitedReference.y, tone: visitedReference.tone }
              : undefined}
            readingLine={readingLine}
            onPosition={onPdfPosition}
            onPick={(id, mark, page) => {
              writeEntry("pdfOrigin", undefined);
              navigate({ ...route, anchor: undefined, decl: undefined, declModule: undefined, node: mark.record ?? `${PHRASE_RECORD}${id}`, at: mark.at, pdf: true, page, beside: undefined });
            }}
          />
        )}
        {pdfPending && <p className="reader-notice" role="status">Opening PDF…</p>}
        {!pdfPending && !pdfOn && !pdfOnly && <PaperBody
          ref={bodyRef}
          stage={stage}
          doc={doc}
          structures={structures}
          graph={graph}
          initial={initial.parts}
          topInset={readingTop()}
          inspected={inspect?.kind === "passage" ? inspect.anchor : null}
          statements={statements}
          onReferenceLean={openReferenceLean}
        />}
      </div>

      {columnInspector && (
        <aside className="reader__inspector" aria-label="Steps linked to this passage" inert={route.beside ? true : undefined}>
          {inspector}
        </aside>
      )}

      {paneOn && (
        <div className="reader__map">
          {!route.beside && <PaperSplit />}
          <PaneClose onClose={closeMap} />
          {paneReady && (
            <GraphBoundary scope={`pane beside ${route.stage}`}>
            <Suspense fallback={null}>
              <MapPane
                {...paneProps}
                inert={!!route.beside}
                leanSlot={
                  inspecting ? (
                    inspector
                  ) : sectionsSide ? (
                    <section className="sections-side" aria-label="Sections of this paper">
                      <header className="sections-side__head">
                        <h3>Sections</h3>
                        <button type="button" className="lean-page__action" onClick={() => setSectionsSide(false)}>
                          Close
                        </button>
                      </header>
                      <Heading signals={signals}>
                        {(current) => (
                          <Sections
                            {...sectionsProps}
                            current={current}
                            onJump={(id) => {
                              setSectionsSide(false);
                              jumpWithHistory(id, true);
                            }}
                            onLine={(line) => {
                              setSectionsSide(false);
                              jumpToLine(line);
                            }}
                          />
                        )}
                      </Heading>
                    </section>
                  ) : undefined
                }
              />
            </Suspense>
            </GraphBoundary>
          )}
        </div>
      )}

      {sheetMounted && (
        <RightSheet onClose={closeSheet} visible={sheetShown}>
          <GraphBoundary scope={`sheet beside ${route.stage}`}>
            <Suspense fallback={<p className="right-sheet__wait">Loading the Lean</p>}>
              <MapPane {...paneProps} />
            </Suspense>
          </GraphBoundary>
        </RightSheet>
      )}

      {sheetAvailable && sheetCollapsed && sheetSelection && (
        <HeldBar
          state={graphPick ? (graphPick.decl ? "Selected declaration" : "Selected step") : held ? "Selected paragraph" : route.decl ? "Selected declaration" : "Selected words"}
          place={heldPlace}
          onView={() => setSheetCollapsed(false)}
          onResume={closeLean}
        />
      )}

      {!mid && inspect && (
        <Modal
          title={inspect.kind === "selection" ? (inspect.passages === 1 ? "Steps linked to this passage" : `Steps linked to these ${inspect.passages} passages`) : "Steps linked to this passage"}
          placement={phone ? "sheet" : "side-end"}
          className="modal--inspector"
          onClose={closeInspector}
        >
          {inspector}
        </Modal>
      )}

      {!mid && sectionsOpen && (
        <Modal title="Sections" placement={phone ? "sheet" : "side-start"} className="modal--sections" onClose={() => setSectionsOpen(false)}>
          <Heading signals={signals}>
            {(current) => (
              <Sections
                {...sectionsProps}
                current={current}
                onJump={(id) => {
                  setSectionsOpen(false);
                  jumpWithHistory(id, true);
                }}
                onLine={(line) => {
                  setSectionsOpen(false);
                  jumpToLine(line);
                }}
              />
            )}
          </Heading>
        </Modal>
      )}

      {chooser && (
        <Chooser
          here={{ stage, anchor: chooser }}
          structures={structures}
          graph={graph}
          placement={phone ? "sheet" : "centre"}
          beside={links.beside}
          onChoose={(d: Destination) => openVisit(chooser, { stage: d.stage, anchor: d.anchor })}
          onBegin={(s) => {
            const from = chooser;
            setChooser(null);
            go({ view: "read", stage: s }, { visit: originHere(from) });
          }}
          onClose={() => setChooser(null)}
        />
      )}

      {route.beside && (
        <Visit
          key={`${route.beside.stage}:${route.beside.anchor}`}
          target={route.beside}
          origin={visitOriginPassage ? { stage, anchor: visitOriginPassage } : null}
          originLabel={visit?.label ?? placeLabel(visitOriginPassage ?? undefined)}
          compare={paneRoom}
          structures={structures}
          links={links}
          onReturn={returnToOrigin}
          onClose={closeVisit}
          onPromote={promote}
          onFollow={(s, anchor) => go({ ...here, beside: { stage: s, anchor } })}
        />
      )}
    </div>
  );
}

function sameFollow(a: Followed, b: Followed): boolean {
  return a.tie === b.tie && a.anchor === b.anchor && a.part === b.part && a.atTop === b.atTop && a.preview === b.preview;
}

/** Renders with the section being read: the one thing here that changes while scrolling. */
function Heading({ signals, children }: { signals: ReaderSignals; children(current: string | null): React.ReactNode }) {
  return <>{children(useSignal(signals.heading))}</>;
}

function Crumbs({ signals, outline, place, phone, hint, phrases, onJump }: { signals: ReaderSignals; outline: OutlineEntry[]; place: boolean; phone: boolean; hint: boolean; phrases?: boolean; onJump(id: string): void }) {
  const chain = chainOf(outline, useSignal(signals.heading));
  const here = chain[chain.length - 1];
  return (
    <nav className="crumbs" aria-label="Where you are in this paper">
      {/* The first screen says what to do; it goes as soon as there is a section to name. */}
      {hint && !chain.length && (phrases ? (
        <span className="reader-strip__hint" title="The margin shows topic colours in phrase order. Sections lists the topics. Use the Left and Right arrow keys to step through linked phrases.">
          {READER_HINT}
        </span>
      ) : (
        <span className="reader-strip__hint" title="Faint highlights mark linked statements. Use the Left and Right arrow keys to move between them.">
          {phone ? "Tap" : "Click"} a highlighted statement to see its proof step.
        </span>
      ))}
      {/* Where the reader is, as the section's number only ("§1.2"), and only where no contents
          column stands beside the paper: a title cut short in the strip says nothing. */}
      {place && here && stripNumber(here.title) && (
        <ol>
          <li className="crumbs__here">
            <a
              href={`#${encodeURIComponent(here.id)}`}
              title={sectionLabel(here.title)}
              aria-current="location"
              onClick={(event) => {
                if (event.button !== 0 || event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return;
                event.preventDefault();
                onJump(here.id);
              }}
            >
              {stripNumber(here.title)}
            </a>
          </li>
        </ol>
      )}
    </nav>
  );
}

const NO_PREVIEW = new Signal<LinkPreview | null>(null);

/** "12 of 86" between two arrows: the tied statements, one at a time. j and k do the same. */
function StepControls({ signals, ties, pinned, previewing, onStep }: { signals: ReaderSignals; ties: TieModel; pinned?: number | null; previewing?: boolean; onStep(by: 1 | -1): void }) {
  const followed = useSignal(signals.follow);
  const preview = useSignal(signals.linkPreview ?? NO_PREVIEW);
  const ahead = pinned == null && followed.tie === null ? preview : null;
  const tie = pinned ?? followed.tie ?? ahead?.tie ?? null;
  const place = tie === null ? -1 : ties.place[tie];
  // Not yet reached, or the last one passed: said before the count, so it is never read as the line's.
  const cue = ahead ? (ahead.kind === "next" ? "Next: " : "Last: ") : "";
  const arrow = (d: string) => (
    <svg viewBox="0 0 12 12" width="12" height="12" aria-hidden="true">
      <path d={d} fill="none" stroke="currentColor" strokeWidth="1.5" strokeLinecap="round" strokeLinejoin="round" />
    </svg>
  );
  return (
    <div className="reader-strip__steps" role="group" aria-label="Tied statements">
      <button type="button" aria-label="Previous tied statement" aria-keyshortcuts="ArrowLeft K" title="Previous tied statement (← or k)" onClick={() => onStep(-1)}>
        {arrow("M7.5 2.5L4 6l3.5 3.5")}
      </button>
      {/* As wide as its longest wording from the start, so a selection that changes it moves nothing beside it. */}
      <span className="num" aria-live="polite" data-preview={ahead?.kind} style={{ minWidth: `${`${previewing ? "Next: " : ""}${isPhraseLayer(ties) ? "Link" : "Statement"} ${ties.stops.length} of ${ties.stops.length}`.length * 0.92}ch` }}>
        {cue}
        {isPhraseLayer(ties)
          ? place >= 0
            ? `Link ${place + 1} of ${ties.stops.length}`
            : `${ties.stops.length} links`
          : place >= 0
            ? `Statement ${place + 1} of ${ties.stops.length}`
            : `${ties.stops.length} statements`}
      </span>
      <button type="button" aria-label="Next tied statement" aria-keyshortcuts="ArrowRight J" title="Next tied statement (→ or j)" onClick={() => onStep(1)}>
        {arrow("M4.5 2.5L8 6l-3.5 3.5")}
      </button>
    </div>
  );
}

/** A section's number as the strip shows it: "§1.2", "App. A", or nothing for a section with no number. */
function stripNumber(title: string): string {
  const numbered = title.match(/^(\d+(?:\.\d+)*)\.?\s/);
  if (numbered) return `§${numbered[1]}`;
  const appendix = title.match(/^Appendix\s+([A-Z](?:\.\d+)*)\b/);
  return appendix ? `App. ${appendix[1]}` : "";
}

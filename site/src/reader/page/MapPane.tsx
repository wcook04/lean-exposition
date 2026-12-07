// A linked passage shares its pane with the local graph. Either can be read at full height.
import { memo, useCallback, useEffect, useLayoutEffect, useMemo, useRef, useState, type MutableRefObject, type ReactNode } from "react";
import type { Alignment } from "../../api/lean";
import type { Stage } from "../../api/types";
import { useEdition } from "../../app/data";
import { navigate, routeHref } from "../../app/router";
import { ArgumentTree, type Insets, type MapViewHandle } from "../../map/ArgumentTree";
import { FocusGraph, relationCounts, type FGCard, type FGRelation } from "../../map/FocusGraph";
import { GraphBoundary } from "../../map/GraphBoundary";
import { mainGoal, startingGoals } from "../../map/TheoremPlate";
import { useKeptCamera } from "../../map/scene";
import { chooseGoal, reach, scopedGraph } from "../../map/treeModel";
import { recordMark } from "../../map/leanMarks";
import { recordTopicLookups } from "../../map/topicTone";
import { fetchModule, moduleIfLoaded, useLeanLookahead, useLeanShell } from "../../lean/data";
import type { LeanWalk } from "../../lean/walk";
import { passageTopics, phraseTitle, statementFor, topicOf as tieTopic, type TieModel } from "../ties";
import { focusOn, indexFocusGraph, makeFocus, modulesFor, paperPlaces, passageStart, startOf, type Subject } from "./focusModel";
import { passageOf, passageRecords, type Structures } from "./model";
import { LeanDock, ParagraphLinks, plainName, recordOfDecl, type LeanOpen } from "./RecordDock";
import { SubjectBand, type SubjectState } from "./SubjectBand";
import { GuidePanel } from "./Guides";
import site from "@instance/site";
import { clampDock, DOCK_MAX, DOCK_MIN, readDockShare, saveDockShare } from "./panePrefs";
import { ModeToggle, type PaneMode } from "./ModeToggle";
import { POINT_DWELL, rightPreview, rightPreviewPlace, type Pin, type ReaderSignals } from "./rightPage";
import { useSignal, useSlowSignal } from "./signal";
import { noteHtml } from "../math";
import { dockDecl, ExpandedAnnotation, prefetchPhraseNotes, type PaperReferenceProps } from "./PhraseCard";
import { loadComparator } from "../../lean/comparatorMark";
import { loadLeanNotes } from "../../lean/noteSummaries";
import { loadOurs } from "../../lean/ours";
import "../../map/focus-graph.css";
import "./map-pane.css";

/** The fewest neighbours worth a drawing: below this a line of names says the same. */
const DRAW_FROM = 4;
/** Under this width the graph folds to one line, and the dock keeps the rest. */
const FOLD_WIDTH = 600;
/** The trial tile the pane's overview starts from; the fill plan then sizes tiles to the pane. */
const PANE_TILE_W = 164;
const PANE_TILE_H = 76;

/** Lights these records on the graph from outside it, without moving anything. */
export type PaneHover = (ids: ReadonlySet<string> | null) => void;

/** A paragraph the reader clicked: the records tied to it, or its passage's. */
export interface HeldParagraph {
  anchor: string | null;
  records: string[];
  /** Where no step is tied to it: the first declaration its phrases are tied to. */
  decl?: string;
  /** Every link in the paragraph, in the order of the text. */
  ties?: number[];
  /** The paragraph on the page. */
  block?: HTMLElement;
}

interface Props extends PaperReferenceProps {
  /** Back to the preceding graph subject and reading place. */
  onBack?(): void;
  backTitle?: string;
  /** The selected graph card's mapped words, used by its annotation and Lean. */
  inspectedTie?: number | null;
  onReturnToSelection?: () => void;
  returnTone?: number;
  stage: Stage;
  structures: Structures;
  /** What changes as the reader reads; the page re-renders here, never above. */
  signals: ReaderSignals;
  ties: TieModel;
  readingStops?: readonly number[];
  readingSourceReady?: boolean;
  /** What the address has pinned: a clicked phrase or card. */
  pin: Pin | null;
  /** A declaration the address names: a card clicked, or a name walked to in the Lean. */
  decl?: string | null;
  declModule?: string;
  /** A paragraph the reader clicked. */
  held?: HeldParagraph | null;
  alignment?: Alignment | null;
  /** Filled by the pane: the paper's statements light cards through it. */
  hoverRef?: MutableRefObject<PaneHover | null>;
  /** Fills the pane while it is open: the passage inspector, or the sections. */
  leanSlot?: ReactNode;
  inert?: boolean;
  /** A record was chosen (a card, a link in the route): it becomes the subject. */
  onRecord?(id: string): void;
  /** A neighbour chosen in the graph: open it and follow its mapped passage. Without it, onRecord and onDecl. */
  onInspect?(id: string, decl?: { name: string; module?: string }): void;
  /** A declaration was chosen: it becomes the subject. */
  onDecl?(name: string, module?: string): void;
  /** Auto (or Escape): let go of what was selected and follow the paper from where the reader is. The paper does not move. */
  onRelease(): void;
  /** Where a passage is in the paper, in words: "§5.6", a heading. */
  placeOf?(anchor: string | undefined, at?: string): string;
  /** Linked words were chosen in the pane (a paragraph’s list): select them; `land` also brings the paper to them. */
  onOpenTie?(tie: number, land?: boolean): void;
  /** From an opened statement to the Lean following the text. */
  onFollowText?(): void;
  mode: PaneMode;
  /** The address explicitly asks for the graph, even when the pane is narrow. */
  graphRequested?: boolean;
  onMode(mode: PaneMode): void;
  onCombine?(): void;
  onPoint(tie: number | null, record?: string): void;
  onName?(walk: LeanWalk): void;
  /** Open the steps and links of the passage being read. */
  passageHref?(stage: Stage, anchor: string): string;
}

type Why = "decl" | "pin" | "phrase" | "steps" | "paragraph" | "follow";

/** A title as the paper sets it: inline TeX typeset, the rest as text. */
function TitleText({ card }: { card: FGCard }) {
  if (!card.title.includes("$")) return <>{card.title}</>;
  const html = noteHtml(card.title.replace(/\$`([^`]*)`\$/g, (_, tex: string) => `$${tex}$`)).html;
  return <span dangerouslySetInnerHTML={{ __html: html }} />;
}
const renderTitle = (card: FGCard) => <TitleText card={card} />;

/** Choose graph groups against the opening split, independent of the fitted height. */
function usePairedGraphSize(active: boolean) {
  const pair = useRef<HTMLDivElement>(null);
  const [layoutHeight, setLayoutHeight] = useState<number>();
  useLayoutEffect(() => {
    const box = pair.current;
    if (!active || !box) return;
    const header = box.querySelector(".map-pane__local-head");
    const measure = () => {
      const height = box.clientHeight;
      if (!height) return;
      const chrome = Math.ceil(header?.getBoundingClientRect().height ?? 0) + 1;
      box.style.setProperty("--paired-graph-chrome", chrome + "px");
      setLayoutHeight(Math.max(1, Math.floor(height * 0.4) - chrome));
    };
    measure();
    if (typeof ResizeObserver === "undefined") return;
    const observer = new ResizeObserver(measure);
    observer.observe(box);
    if (header) observer.observe(header);
    return () => observer.disconnect();
  }, [active]);
  const onPaintedHeight = useCallback((height: number) => {
    pair.current?.style.setProperty("--paired-graph-paint", Math.ceil(height) + "px");
  }, []);
  return { pair, layoutHeight, onPaintedHeight };
}

export const MapPane = memo(function MapPane({ onBack, backTitle, inspectedTie = null, stage, structures, signals, ties, readingStops = ties.stops, readingSourceReady = true, pin, decl = null, declModule, held = null, alignment = null, hoverRef, leanSlot, inert, onRecord, onInspect, onDecl, onRelease, placeOf, onOpenTie, mode, graphRequested, onMode, onCombine, onPoint, onName, passageHref, referenceTargets, onPaperReference, paperReferenceHref, onReturnToSelection, returnTone }: Props) {
  const edition = useEdition();
  const { graph } = edition;
  const rootRef = useRef<HTMLElement>(null);
  const viewRef = useRef<HTMLDivElement>(null);
  const leanButtonRef = useRef<HTMLButtonElement>(null);

  const minimiseRef = useRef<HTMLButtonElement>(null);
  const layoutFocus = useRef<"tabs" | "split" | "lean" | null>(null);
  const [separate, setSeparate] = useState(false);

  // ---- What the reader is on ---------------------------------------------------------

  const follow = useSlowSignal(signals.paneFollow ?? signals.follow);
  const pointed = useSignal(signals.point);
  const preview = useSignal(rightPreview);
  const previewPlace = useSignal(rightPreviewPlace);
  const anchor = follow.anchor;
  const passage = useMemo(() => passageRecords(anchor ? passageOf(structures[stage], anchor) : undefined), [anchor, structures, stage]);
  const followRecord = follow.tie !== null ? ties.index.ties[follow.tie].record : null;
  const pinTie = pin && pin.tie !== null ? ties.index.ties[pin.tie] : null;

  // The caption can preview the very link Next will open, before the reader gets there.
  const readingTie = pin?.tie ?? follow.tie;
  const previewNext = !pin && follow.preview === "next";
  const warmModules = useMemo(() => {
    if (readingTie === null || inert || leanSlot || !readingSourceReady || decl || held || (pin && pin.tie === null)) return "";
    const segments = ties.segmentsOf;
    const segment = segments[readingTie]?.[0];
    if (segment === undefined) return "";
    let position = 0, end = readingStops.length;
    while (position < end) {
      const middle = (position + end) >>> 1;
      if (segments[readingStops[middle]][0] < segment) position = middle + 1;
      else end = middle;
    }
    const next = !previewNext && segments[readingStops[position]]?.[0] === segment ? position + 1 : position;
    const modules = new Set<string>();
    for (const index of [next, next + 1, position - 1]) {
      const tie = ties.index.ties[readingStops[index]];
      if (!tie?.lean) continue;
      const record = tie.record ? alignment?.records[tie.record] : undefined;
      const statement = record?.statements.find((item) => item.at === tie.at);
      const module = tie.rows ? tie.rows[0]?.module : statement?.lean?.[0]?.module ?? record?.lean?.[0]?.module ?? tie.module;
      if (module) modules.add(module);
    }
    return [...modules].join("\n");
  }, [alignment, decl, held, inert, leanSlot, pin, previewNext, readingSourceReady, readingStops, readingTie, ties]);
  useLeanLookahead(warmModules);

  // ---- The paper's argument and its main result ----------------------------------------

  const home = useMemo(() => mainGoal(edition), [edition]);
  const selected = useMemo(() => edition.overview?.papers.find((p) => p.stage === stage)?.paper_scope.selected_goal_ids ?? [], [edition, stage]);
  const reaches = useMemo(() => new Map<string, Set<string>>(), [graph]);
  const reachOf = useCallback(
    (goal: string) => {
      let r = reaches.get(goal);
      if (!r) {
        r = reach(scopedGraph(graph, goal), goal);
        reaches.set(goal, r);
      }
      return r;
    },
    [graph, reaches],
  );
  const candidates = useMemo(() => startingGoals(edition).map((g) => ({ id: g.id, title: g.title, own: g.stages.includes(stage) })), [edition, stage]);

  // ---- The data the drawing reads ------------------------------------------------------

  const shellState = useLeanShell();
  const shell = shellState.status === "ready" ? shellState.shell : null;
  const paperReferenceProps = { referenceTargets, onPaperReference, paperReferenceHref, onReturnToSelection, returnTone, leanIndex: shell?.index };
  const places = useMemo(
    () => paperPlaces(ties, (structures[stage]?.paper.sections ?? []).map((s) => ({ start: s.heading_span.start_byte, title: s.title }))),
    [ties, structures, stage],
  );
  const readAt = follow.tie !== null ? startOf(ties.index.ties[follow.tie].at) : passageStart(ties, anchor);
  const [loaded, setLoaded] = useState(0);
  const input = useMemo(
    () => ({ graph, stage, home, selected, onMap: (id: string) => reachOf(home).has(id), alignment, shell, module: (name: string) => moduleIfLoaded(name), places, readAt }),
    // `loaded` changes when a module arrives: moduleIfLoaded then answers.
    // eslint-disable-next-line react-hooks/exhaustive-deps
    [graph, stage, home, selected, reachOf, alignment, shell, places, readAt, loaded],
  );
  // The stored records can fill declaration identities on the live graph.
  const focusIndex = useMemo(() => indexFocusGraph(graph, home), [graph, home, edition.context]);
  const tools = useMemo(() => makeFocus(input, focusIndex), [input, focusIndex]);

  // ---- The subject -----------------------------------------------------------------------

  // The declaration a phrase's card shows (its selected tab): the graph follows it.
  const shown = useSignal(dockDecl);
  const [showSteps, setShowSteps] = useState(false);
  useEffect(() => setShowSteps(false), [pin?.record, pin?.tie]);
  /** The steps around a phrase that no step holds: its passage's, else the nearest phrase's that has one. */
  const stepsNear = useCallback(
    (t: number): string[] => {
      const tie = ties.index.ties[t];
      const own = passageTopics(ties, tie.anchor).filter((id) => graph.nodes.get(id)?.kind !== "declaration" && graph.nodes.has(id));
      if (own.length) return own;
      const at = ties.order.indexOf(t);
      for (let d = 1; d < ties.order.length; d++) {
        for (const k of [at - d, at + d]) {
          const id = ties.index.ties[ties.order[k]]?.record;
          if (id && graph.nodes.has(id) && graph.nodes.get(id)!.kind !== "declaration") return [id];
        }
      }
      return [];
    },
    [ties, graph],
  );
  const onGraph = useCallback((id: string) => graph.nodes.has(id), [graph]);
  const asSubject = useCallback((id: string): Subject => (graph.nodes.get(id)?.kind === "declaration" ? { kind: "decl", name: tools.declOf(id)! } : { kind: "records", ids: [id] }), [graph, tools]);
  const phraseIndex = pin || decl ? inspectedTie ?? pin?.tie ?? null : held ? null : pointed ? pointed.tie : follow.tie;
  const phraseTie = phraseIndex === null ? undefined : ties.index.ties[phraseIndex];
  const shownHere = shown?.stage === stage && shown.tie === phraseIndex ? shown : null;
  const phraseRows = phraseTie?.lean ? phraseTie.rows : undefined;
  const phraseRow = decl
    ? phraseRows?.find((row) => row.name === decl && (!declModule || declModule === row.module))
    : phraseRows?.find((row) => row.name === shownHere?.name && row.module === shownHere.module) ?? phraseRows?.[0];

  const fresh = useMemo((): { subject: Subject; why: Why } | null => {
    if (decl) return { subject: { kind: "decl", name: decl }, why: "decl" };
    // In the split layout the graph follows the exact declaration displayed above it,
    // including an alternative declaration chosen for the same words.
    if (mode === "lean" && !separate && phraseRow)
      return { subject: { kind: "decl", name: phraseRow.name }, why: pin ? "phrase" : "follow" };
    if (pin) {
      if (onGraph(pin.record)) return { subject: asSubject(pin.record), why: "pin" };
      if (pin.tie !== null && pinTie?.rows?.length) {
        const steps = showSteps ? stepsNear(pin.tie) : [];
        if (steps.length) return { subject: { kind: "records", ids: steps }, why: "steps" };
        return { subject: { kind: "decl", name: phraseRow?.name ?? pinTie.rows[0].name }, why: "phrase" };
      }
    }
    if (held) {
      const ids = held.records.filter(onGraph);
      if (ids.length) return { subject: { kind: "records", ids }, why: "paragraph" };
      return held.decl ? { subject: { kind: "decl", name: held.decl }, why: "paragraph" } : null;
    }
    // Following: the statement under the reading line, its step or else its declaration.
    if (followRecord && onGraph(followRecord)) return { subject: asSubject(followRecord), why: "follow" };
    const first = follow.tie !== null ? ties.index.ties[follow.tie].rows?.[0]?.name : undefined;
    if (first) return { subject: { kind: "decl", name: first }, why: "follow" };
    return null;
  }, [decl, pin, pinTie, mode, separate, phraseRow, onGraph, asSubject, showSteps, stepsNear, held, followRecord, follow.tie, ties]);
  // A paragraph with nothing tied to it keeps the last subject, and the line over the drawing says whose it is.
  // Before anything has been tied, the statement nearest the reading position, or else the main result,
  // so the graph is never blank and never draws a whole passage at once.
  const kept = useRef<{ subject: Subject; why: Why; anchor: string | null } | null>(null);
  if (fresh) kept.current = { ...fresh, anchor: held?.anchor ?? anchor };
  const active = fresh ?? kept.current;
  const needsOpening = active === null;
  const opening = useMemo((): { subject: Subject; why: Why } | null => {
    if (!needsOpening) return null;
    let best: string | null = null;
    let gap = Infinity;
    for (const t of ties.order) {
      const tie = ties.index.ties[t];
      if (!tie.record || !onGraph(tie.record)) continue;
      const d = Math.abs((startOf(tie.at) ?? 0) - (readAt ?? 0));
      if (d < gap) [best, gap] = [tie.record, d];
    }
    return { subject: best ? asSubject(best) : { kind: "records", ids: [home] }, why: "follow" };
  }, [needsOpening, ties, onGraph, asSubject, readAt, home]);
  const current = active ?? opening;
  const subjectKey = current ? (current.subject.kind === "decl" ? `d:${current.subject.name}` : `r:${current.subject.ids.join("|")}`) : "";

  // The Lean modules the drawing reads, fetched once each.
  const needed = useMemo(() => (current ? modulesFor(current.subject, tools) : []), [current, tools]);
  const missing = useMemo(() => needed.filter((name) => !moduleIfLoaded(name)), [needed, loaded]);
  useEffect(() => {
    let live = true;
    for (const name of missing) {
      fetchModule(name).then(
        () => live && setLoaded((n) => n + 1),
        () => undefined,
      );
    }
    return () => {
      live = false;
    };
  }, [missing]);

  const focus = useMemo(() => (current ? focusOn(current.subject, input, tools) : null), [current, input, tools]);
  const cardOf = useCallback((id: string) => focus?.cards.get(id), [focus]);

  // ---- Pointing: the paper lights cards, cards preview in the dock ----------------------

  const [hovered, setHovered] = useState<ReadonlySet<string> | null>(null);
  useEffect(() => {
    if (!hoverRef) return;
    hoverRef.current = setHovered;
    return () => {
      hoverRef.current = null;
    };
  }, [hoverRef]);
  const lit = useMemo(() => {
    const ids = new Set<string>();
    if (pointed) {
      if (onGraph(pointed.record)) ids.add(pointed.record);
      else if (pointed.tie !== null) for (const row of ties.index.ties[pointed.tie].rows ?? []) ids.add(tools.declCard(row.name));
    }
    for (const id of hovered ?? []) if (onGraph(id)) ids.add(id);
    return [...ids];
  }, [pointed, hovered, onGraph, ties, tools]);

  const [previewCard, setPreviewCard] = useState<string | null>(null);
  const previewTimer = useRef(0);
  const pointer = useRef<{ x: number; y: number } | null>(null);
  const waitForPointer = useRef(false);
  const keepSubject = useCallback(() => {
    waitForPointer.current = true;
    window.clearTimeout(previewTimer.current);
    setPreviewCard(null);
  }, []);
  const onCardHover = useCallback((id: string | null) => {
    window.clearTimeout(previewTimer.current);
    if (!id) return setPreviewCard(null);
    if (waitForPointer.current) return;
    previewTimer.current = window.setTimeout(() => setPreviewCard(id), POINT_DWELL);
  }, []);
  useEffect(() => () => window.clearTimeout(previewTimer.current), []);
  useEffect(() => setPreviewCard(null), [subjectKey, mode]);

  /** A card or a link in the route was chosen: it becomes the subject. */
  const onSubject = useCallback(
    (id: string) => {
      keepSubject();
      const name = tools.declOf(id);
      if (onInspect) onInspect(id, name ? { name, module: tools.rowOf(name)?.module } : undefined);
      else if (name) onDecl?.(name, tools.rowOf(name)?.module);
      else onRecord?.(id);
    },
    [tools, onDecl, onRecord, onInspect, keepSubject],
  );

  // ---- What the dock and the Lean view show ----------------------------------------------

  const openRecord = pin?.record ?? (inspectedTie !== null ? ties.index.ties[inspectedTie].record : null)
    ?? (decl ? recordOfDecl(alignment, decl) : null);
  const heldFirst = held?.records.find(onGraph) ?? null;
  const following = (): LeanOpen => {
    if (follow.tie !== null) return { via: "follow", record: followRecord, tie: follow.tie, decl: null };
    const topics = passageTopics(ties, anchor);
    return { via: "follow", record: null, tie: null, decl: null, topics: topics.length ? topics : passage };
  };
  const dockOpen = useMemo<LeanOpen>(() => {
    if (previewCard) {
      const name = tools.declOf(previewCard);
      return name ? { via: "point", record: null, tie: null, decl: name, declModule: tools.rowOf(name)?.module } : { via: "point", record: previewCard, tie: null, decl: null };
    }
    if (decl) return { via: "pin", record: inspectedTie === null ? null : openRecord, tie: inspectedTie, decl, declModule };
    if (pin) return { via: "pin", record: pin.record, tie: inspectedTie ?? pin.tie, decl: null };
    if (held) {
      if (heldFirst) return { via: "pin", record: heldFirst, tie: statementFor(ties, heldFirst), decl: null };
      if (held.decl) return { via: "pin", record: null, tie: null, decl: held.decl, declModule: tools.rowOf(held.decl)?.module };
      return { via: "pin", record: null, tie: null, decl: null, topics: passageTopics(ties, held.anchor) };
    }
    return following();
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [previewCard, tools, decl, declModule, inspectedTie, openRecord, pin, held, heldFirst, ties, followRecord, follow.tie, anchor, passage]);
  const leanOpen = useMemo<LeanOpen>(() => {
    if (pin || decl) return { via: "pin", record: openRecord, tie: inspectedTie ?? pin?.tie ?? null, decl, declModule };
    if (heldFirst) return { via: "pin", record: heldFirst, tie: statementFor(ties, heldFirst), decl: null };
    if (held?.decl) return { via: "pin", record: null, tie: null, decl: held.decl, declModule: tools.rowOf(held.decl)?.module };
    if (held) return { via: "pin", record: null, tie: null, decl: null, topics: passageTopics(ties, held.anchor) };
    if (pointed) return { via: "point", record: pointed.record, tie: pointed.tie, decl: null };
    return following();
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [pin, decl, openRecord, declModule, inspectedTie, held, heldFirst, tools, ties, pointed, followRecord, follow.tie, anchor, passage]);

  // Auto shows the overview at the top. Away from the top the last linked passage stays in the pane.
  const unlinked = mode === "graph" && !leanSlot && follow.atTop === true && !pin && !decl && !held;

  // ---- The whole proof map, one button away ------------------------------------------------

  const [whole, setWhole] = useState(false);
  const showWhole = mode === "graph" && (whole || unlinked);
  const treeRef = useRef<MapViewHandle>(null);
  useKeptCamera(treeRef, useCallback((id: string) => graph.nodes.has(id), [graph]));
  // Shown for want of Lean, the map marks no step: nothing on it stands for the paragraph.
  const subjectRecords = useMemo(() => (unlinked ? [] : current?.subject.kind === "records" ? [...current.subject.ids] : []), [unlinked, current]);
  const goal = useMemo(
    () => (!subjectRecords.length || subjectRecords.some((id) => reachOf(home).has(id)) ? home : (chooseGoal(subjectRecords, candidates, reachOf, home) ?? home)),
    [subjectRecords, reachOf, home, candidates],
  );
  const coverage = useMemo(() => {
    const ids = new Set<string>();
    for (const p of structures[stage]?.paper.passages ?? []) for (const id of [...p.claim_ids, ...p.assumption_ids]) ids.add(id);
    return ids;
  }, [structures, stage]);
  const litIds = useMemo(() => (subjectRecords.length ? new Set(subjectRecords) : null), [subjectRecords]);
  const previewIds = useMemo(() => (lit.length ? new Set(lit) : null), [lit]);
  const { toneOf, topicOf } = useMemo(() => recordTopicLookups(graph, ties.index, places), [graph, ties.index, places]);
  const insets: Insets = useMemo(() => ({ top: 8, left: 8, bottom: 16, right: 8 }), []);
  const onTreeHover = useCallback((id: string | null) => onPoint(id ? statementFor(ties, id) : null, id ?? undefined), [onPoint, ties]);
  const onTrace = useCallback((id: string) => navigate({ view: "map", goal, node: id, trace: "rests" }), [goal]);
  const onTreeSelect = useCallback((id: string | null) => {
    if (!id) return;
    if (onInspect) {
      setPreviewCard(null);
      onSubject(id);
      return;
    }
    const declaration = tools.declOf(id);
    const statement = statementFor(ties, id) ?? (declaration ? ties.stops.find((t) => {
      const tie = ties.index.ties[t];
      return tie.name === declaration || tie.rows?.some((row) => row.name === declaration);
    }) : undefined);
    if (statement !== undefined && onOpenTie) {
      setPreviewCard(null);
      setWhole(false);
      onOpenTie(statement, true);
      return;
    }
    onSubject(id);
  }, [onOpenTie, onInspect, onSubject, ties, tools]);

  // ---- The dock's height, and the fold on a narrow pane ---------------------------------

  const [narrow, setNarrow] = useState(false);
  const [unfolded, setUnfolded] = useState(!!graphRequested);
  useEffect(() => {
    if (graphRequested) setUnfolded(true);
  }, [graphRequested]);
  useLayoutEffect(() => {
    const el = rootRef.current;
    if (!el) return;
    const read = () => setNarrow(el.clientWidth > 0 && el.clientWidth < FOLD_WIDTH);
    read();
    const ro = new ResizeObserver(read);
    ro.observe(el);
    return () => ro.disconnect();
  }, []);
  const [share, setShare] = useState(readDockShare);
  const onHandleDown = (event: React.PointerEvent<HTMLDivElement>) => {
    const view = viewRef.current;
    if (event.button !== 0 || !view) return;
    event.preventDefault();
    const handle = event.currentTarget;
    handle.setPointerCapture(event.pointerId);
    const box = view.getBoundingClientRect();
    let value = share;
    view.classList.add("is-dragging");
    const move = (e: PointerEvent) => {
      value = clampDock((box.bottom - e.clientY) / box.height);
      view.style.setProperty("--dock-share", String(value));
    };
    const end = () => {
      handle.removeEventListener("pointermove", move);
      handle.removeEventListener("pointerup", end);
      handle.removeEventListener("pointercancel", end);
      view.classList.remove("is-dragging");
      saveDockShare(value);
      setShare(value);
    };
    handle.addEventListener("pointermove", move);
    handle.addEventListener("pointerup", end);
    handle.addEventListener("pointercancel", end);
  };
  const onHandleKey = (event: React.KeyboardEvent) => {
    const step = event.key === "ArrowUp" ? 0.05 : event.key === "ArrowDown" ? -0.05 : 0;
    if (!step) return;
    event.preventDefault();
    const next = clampDock(share + step);
    saveDockShare(next);
    setShare(next);
  };
  useLayoutEffect(() => {
    viewRef.current?.style.setProperty("--dock-share", String(share));
  });

  // ---- The line over the drawing ----------------------------------------------------------

  const subjectTitle = focus?.subjects.length === 1 ? (focus.cards.get(focus.subjects[0])?.title ?? "") : "";
  // Letting go is in the subject band (Auto); the line over the drawing only says what is drawn.
  const again = null;
  const label = ((): ReactNode => {
    if (!current) return null;
    const why = current.why;
    const offMap = current.subject.kind === "decl" && !reachOf(home).has(focus?.subjects[0] ?? "");
    if (why === "phrase")
      return (
        <>
          The Lean around the declaration this phrase is tied to.
          <button type="button" onClick={() => setShowSteps(true)}>
            Show the paragraph’s steps
          </button>
          {again}
        </>
      );
    if (why === "steps")
      return (
        <>
          The steps of the paragraph around this phrase.
          <button type="button" onClick={() => setShowSteps(false)}>
            Show the Lean around its declaration
          </button>
          {again}
        </>
      );
    if (why === "decl") return <>{offMap ? "Lean declarations that use, or are used by, the declaration you chose." : "The declaration you chose."}{again}</>;
    if (why === "pin") return <>The step you chose.{again}</>;
    if (why === "paragraph")
      return (
        <>
          The steps of the paragraph you chose.
          {again}
        </>
      );
    if (current.subject.kind === "decl") return <>Lean declarations that use, or are used by, the declaration linked to this paragraph.</>;
    return null;
  })();

  // ---- Layout ----------------------------------------------------------------------------

  const counts = useMemo(() => {
    if (!focus) return { uses: 0, usedBy: 0, usesHow: "", usedByHow: "", usesIds: [] as string[], usedByIds: [] as string[] };
    const here = new Set(focus.subjects);
    // Each side counted as FocusGraph counts it: unique neighbours, a card used by the subject and
    // using it counted among its users, and each relation counted apart.
    const usedByKinds = new Map<string, Set<FGRelation>>();
    const usesKinds = new Map<string, Set<FGRelation>>();
    for (const e of focus.edges) {
      const into = here.has(e.to) && !here.has(e.from) ? [usedByKinds, e.from] as const : here.has(e.from) && !here.has(e.to) ? [usesKinds, e.to] as const : null;
      if (!into) continue;
      const [map, id] = into;
      if (!map.has(id)) map.set(id, new Set());
      map.get(id)!.add(e.kind ?? "use");
    }
    for (const id of usedByKinds.keys()) usesKinds.delete(id);
    const tally = (side: Map<string, Set<FGRelation>>) => {
      const n = new Map<FGRelation, number>();
      for (const kinds of side.values()) for (const k of kinds) n.set(k, (n.get(k) ?? 0) + 1);
      return relationCounts(n);
    };
    return { uses: usesKinds.size, usedBy: usedByKinds.size, usesHow: tally(usesKinds), usedByHow: tally(usedByKinds), usesIds: [...usesKinds.keys()], usedByIds: [...usedByKinds.keys()] };
  }, [focus]);
  // The graph has to earn its space. With no neighbour there is nothing to draw, and with one to
  // three a line of names says it all: the drawing is kept for four or more (docs/reader-design.md).
  const neighbours = counts.uses + counts.usedBy;
  const drawn = !!focus && neighbours >= DRAW_FROM;
  const few = mode === "graph" && !showWhole && !drawn;
  // Under the drawing the dock is a short card until the reader opens it.
  const [dockWide, setDockWide] = useState(false);
  const folded = mode === "graph" && narrow && !unfolded && !showWhole;
  const tabbed = separate || (mode === "graph" && !!graphRequested && !unlinked);
  const pairedLocal = mode === "lean" && !separate && !!fresh && neighbours > 0;
  const overviewFallback = !!fresh && !separate && !showWhole && !preview &&
    neighbours === 0 && !focus?.missing.length && reachOf(home).size > 1;
  // A reference pointed at in the paper: under its preview, the whole map with its cards lit. A
  // statement lights its own cards, or, with none, the cards of the statements it refers to; a section
  // lights the cards of its statements and of the statements it refers to.
  const referenceLit = useMemo(() => {
    if (!preview || !previewPlace) return null;
    let [start, end] = previewPlace.span;
    if (previewPlace.section) {
      const section = structures[stage]?.paper.sections.find((s) => s.heading_span.start_byte < end && s.heading_span.end_byte > start);
      if (section) [start, end] = [section.span.start_byte, section.span.end_byte];
    }
    const ids = new Set<string>();
    const cardsIn = (from: number, to: number) => {
      for (const tie of ties.index.ties) {
        const at = /^b(\d+)-(\d+)$/.exec(tie.at ?? "");
        if (at && Number(at[1]) < to && Number(at[2]) > from && graph.nodes.has(tie.record)) ids.add(tie.record);
      }
    };
    cardsIn(start, end);
    if (!ids.size || previewPlace.section) for (const [from, to] of previewPlace.linked(start, end)) cardsIn(from, to);
    return ids.size ? ids : null;
  }, [preview, previewPlace, structures, stage, ties, graph]);
  const referenceMap = !!referenceLit && !separate && reachOf(home).size > 1;
  const paired = referenceMap || pairedLocal || overviewFallback;

  // ---- The subject band and the Lean guide ----------------------

  const guideStage = site.library && stage === site.library.main ? site.library.guide : undefined;
  const [guideOpen, setGuideOpen] = useState(false);
  // A guide is read with nothing else in mind: a new selection takes its place.
  useEffect(() => setGuideOpen(false), [pin?.record, pin?.tie, decl, held]);
  // What a selection's card and Lean read from is fetched once the page has settled, so the first
  // selection's column, which waits for all of it to arrive together, comes at once.
  useEffect(() => {
    const timer = window.setTimeout(() => {
      prefetchPhraseNotes(stage);
      void loadComparator();
      void loadLeanNotes();
      void loadOurs();
    }, 1500);
    return () => window.clearTimeout(timer);
  }, [stage]);
  const holding = !!pin || !!decl || !!held;
  const bandState: SubjectState = decl
    ? "declaration"
    : pin
      ? pin.tie !== null
        ? "words"
        : "step"
      : held
        ? "paragraph"
        : preview || (mode === "lean" && pointed)
          ? "preview"
          : follow.preview ?? "following";
  const bandPlace = pinTie ? (placeOf?.(pinTie.anchor ?? undefined, pinTie.at) ?? "") : held ? (placeOf?.(held.anchor ?? undefined) ?? "") : "";
  const bandTitle = pin?.tie != null ? phraseTitle(ties, pin.tie) : decl ? plainName(alignment, decl) : subjectTitle;
  const heldList = held?.ties?.length && !pin && !decl && onOpenTie ? <ParagraphLinks ties={ties} list={held.ties} onOpen={(t) => onOpenTie(t)} onPoint={onPoint} /> : null;
  const guide = guideOpen && guideStage ? <GuidePanel stage={guideStage} onClose={() => setGuideOpen(false)} /> : null;
  const fill = !!leanSlot || !!guide;
  const expansion = mode === "lean" && !separate && !fill && !preview && !heldList && phraseRow?.annotation
    ? phraseRow.annotation_detail?.expanded_markdown
    : undefined;
  const expansionKey = expansion ? JSON.stringify([stage, phraseIndex, phraseRow?.module, phraseRow?.name]) : null;
  const [expanded, setExpanded] = useState(false);
  useLayoutEffect(() => setExpanded(false), [expansionKey]);
  const readingExpansion = !!expansion && expanded;
  const graphSize = usePairedGraphSize(pairedLocal && !fill && !readingExpansion);
  const graphTools = mode === "graph" && !fill && !unlinked;
  const showToolbar = !!onBack || !!guideStage || (!fill && tabbed) || graphTools;
  const visible = mode === "lean" || overviewFallback ? leanOpen : dockOpen;
  // The band names the topic of the annotation the pane shows, as the topic key names it. A
  // theorem or citation preview, or a passage with nothing tied, has none.
  const bandTopic = useMemo(() => {
    if (preview) return null;
    const t =
      visible.tie ??
      statementFor(ties, visible.record ?? undefined) ??
      (visible.decl ? ties.index.ties.findIndex((tie) => tie.name === visible.decl || tie.rows?.some((row) => row.name === visible.decl)) : -1);
    return t >= 0 ? tieTopic(ties, t) : null;
  }, [preview, visible, ties]);
  useLayoutEffect(() => {
    let target: HTMLElement | null = null;
    if (layoutFocus.current === "tabs") target = leanButtonRef.current;
    if (layoutFocus.current === "split") target = minimiseRef.current ?? rootRef.current;
    if (layoutFocus.current === "lean") {
      target = leanButtonRef.current ?? rootRef.current?.querySelector<HTMLElement>(".lean-page__title") ?? rootRef.current;
    }
    if (target) {
      target.focus({ preventScroll: true });
      layoutFocus.current = null;
    }
  }, [tabbed, paired, mode]);
  const minimiseGraph = () => {
    layoutFocus.current = "tabs";
    setSeparate(true);
    if (overviewFallback && mode === "graph") onMode("lean");
  };
  const combineViews = () => {
    layoutFocus.current = "split";
    setSeparate(false);
    if (onCombine) onCombine();
    else onMode("lean");
  };
  const shownTie = fill || inert || unlinked || preview || visible.via === "pin" ? null : visible.tie;
  // Commit the mark with the pane, after the scroll-follow transition has rendered.
  useLayoutEffect(() => {
    signals.shownTie.set(shownTie === null ? null : { tie: shownTie, at: ties.index.ties[shownTie].at });
  }, [signals, shownTie, ties]);
  useLayoutEffect(() => () => signals.shownTie.set(null), [signals]);

  const minimiseButton = <button type="button" ref={minimiseRef} className="map-pane__layout-button" onClick={minimiseGraph}>Minimise graph</button>;

  const drawing = (showWhole || overviewFallback || referenceMap) ? (
    <div className="map-pane__canvas" data-unlinked={unlinked ? "" : undefined}>
      {(overviewFallback || referenceMap) && (
        <header className="map-pane__local-head">
          <h3>Whole proof map</h3>
          {minimiseButton}
        </header>
      )}
      <ArgumentTree
        key={overviewFallback || referenceMap ? home : goal}
        ref={treeRef}
        graph={graph}
        goal={overviewFallback || referenceMap ? home : goal}
        insets={insets}
        persist={false}
        mode="overview"
        minScale={0.12}
        fill
        within={coverage.size ? coverage : undefined}
        toneOf={toneOf}
        topicOf={topicOf}
        tileWidth={PANE_TILE_W}
        tileHeight={PANE_TILE_H}
        copyLeaves={false}
        statusOf={recordMark}
        litIds={referenceMap ? referenceLit : overviewFallback ? null : litIds}
        previewIds={previewIds}
        coverage={coverage}
        onSelect={onTreeSelect}
        onHover={onTreeHover}
        onTrace={onTrace}
      />
      <div className="map-pane__camera-tools" role="group" aria-label="Whole proof map camera">
        <button type="button" aria-label="Zoom out" onClick={() => treeRef.current?.zoomBy(1 / 1.25)}>−</button>
        <button type="button" aria-label="Zoom in" onClick={() => treeRef.current?.zoomBy(1.25)}>+</button>
        <button type="button" onClick={() => treeRef.current?.fit()}>Fit</button>
      </div>
    </div>
  ) : folded ? (
    <div className="map-pane__strip" role="group" aria-label="The graph, folded">
      <span className="map-pane__strip-title">{subjectTitle || (focus?.subjects.length ? `${focus.subjects.length} steps` : "Nothing drawn here")}</span>
      <span className="map-pane__strip-counts">
        This uses {counts.uses}{counts.usesHow && ` (${counts.usesHow})`} · {counts.usedBy} {counts.usedBy === 1 ? "uses" : "use"} this{counts.usedByHow && ` (${counts.usedByHow})`}
      </span>
      <button type="button" onClick={() => setUnfolded(true)}>
        Show the graph
      </button>
    </div>
  ) : focus ? (
    <FocusGraph
      layoutHeight={paired ? graphSize.layoutHeight : undefined}
      onPaintedHeight={paired ? graphSize.onPaintedHeight : undefined}
      embeddedHeader={paired ? {
        title: "Dependency graph",
        action: minimiseButton,
      } : undefined}
      subjects={focus.subjects}
      card={cardOf}
      edges={focus.edges}
      route={paired ? undefined : focus.route}
      routeNote={paired ? undefined : focus.routeNote}
      routeLabel={focus.routeLabel}
      label={paired ? undefined : label}
      lit={lit}
      held={previewCard}
      onSubject={onSubject}
      onHover={paired ? undefined : onCardHover}
      renderTitle={renderTitle}
      roles={focus.roles}
      manyLabel={current?.why === "paragraph" ? "Tied to this paragraph" : "In this passage"}
    />
  ) : (
    <p className="map-pane__none">Nothing in this stretch of the paper is tied to a step or to the Lean.</p>
  );

  return (
    <section
      ref={rootRef}
      tabIndex={-1}
      className="map-pane"
      data-view={fill ? "panel" : mode}
      aria-label="The Lean and the proof map"
      inert={inert ? true : undefined}
      onPointerMove={(event) => {
        const next = { x: event.clientX, y: event.clientY };
        const before = pointer.current;
        if (!waitForPointer.current) {
          pointer.current = next;
          return;
        }
        // Recentring can put a different card under the same pointer. Wait for the reader to move.
        if (before && Math.hypot(next.x - before.x, next.y - before.y) < 6) return;
        pointer.current = next;
        waitForPointer.current = false;
        if (!paired) onCardHover((event.target as Element).closest<HTMLElement>(".fg__card[data-card]")?.dataset.card ?? null);
      }}
    >
      {showToolbar && <div className="map-pane__bar">
        {onBack && (
          <button type="button" className="map-pane__back" onClick={() => { keepSubject(); onBack(); }} aria-label={backTitle ? `Back to ${backTitle}` : "Back"}>
            <svg viewBox="0 0 12 12" width="12" height="12" aria-hidden="true">
              <path d="M7.5 2.5L4 6l3.5 3.5" fill="none" stroke="currentColor" strokeWidth="1.6" strokeLinecap="round" strokeLinejoin="round" />
            </svg>
            <span className="map-pane__back-word">Back</span>
            {backTitle && <span className="map-pane__back-to">to {backTitle}</span>}
          </button>
        )}
        {tabbed && !fill && <ModeToggle mode={mode} onMode={(next) => {
          if (next === "graph") setUnfolded(true);
          onMode(next);
        }} leanButtonRef={leanButtonRef} graphCount={focus && !showWhole ? neighbours : null} />}
        {tabbed && !fill && !unlinked && <button type="button" className="map-pane__layout-button" onClick={combineViews}>Combine views</button>}
        {graphTools && (
          <button type="button" className="map-pane__whole" aria-pressed={whole} onClick={() => setWhole(!whole)}>
            {whole ? "Neighbours of this step" : "Whole proof map"}
          </button>
        )}
        {narrow && unfolded && !whole && mode === "graph" && !fill && (
          <button type="button" className="map-pane__whole" onClick={() => setUnfolded(false)}>
            Fold the graph
          </button>
        )}
        {guideStage && (
          <button type="button" className="map-pane__guide" aria-expanded={guideOpen} onClick={() => setGuideOpen(!guideOpen)}>
            How to read the Lean
          </button>
        )}
      </div>}
      {!fill && <SubjectBand state={bandState} place={bandPlace} title={bandTitle} topic={bandTopic} onResume={holding ? onRelease : undefined} onManual={!holding && follow.tie !== null && onOpenTie ? () => onOpenTie(follow.tie!) : undefined} />}
      {fill ? (
        <div className="map-pane__fill">
          <LeanDock {...paperReferenceProps} open={leanOpen} ties={ties} stage={stage} alignment={alignment} slot={leanSlot ?? guide} onRelease={onRelease} onPick={(id) => onRecord?.(id)} onPoint={onPoint} onName={onName} passageHref={passageHref ?? ((s, a) => routeHref({ view: "read", stage: s, anchor: a }))} />
        </div>
      ) : ((mode === "lean" && !unlinked) || overviewFallback || referenceMap) ? (
        <div ref={graphSize.pair} className={paired ? "map-pane__paired" : "map-pane__lean"} data-overview-fallback={overviewFallback || referenceMap || undefined} data-reference-map={referenceMap || undefined}>
          <LeanDock
            {...paperReferenceProps}
            open={leanOpen}
            ties={ties}
            stage={stage}
            alignment={alignment}
            slot={preview ?? heldList}
            onOpenGraph={() => onMode("graph")}
            expansionBelow={!!expansion}
            onPick={(id) => onRecord?.(id)}
            onPoint={onPoint}
            onName={onName}
            passageHref={passageHref ?? ((s, a) => routeHref({ view: "read", stage: s, anchor: a }))}
          />
          {expansion && (
            <div className="map-pane__expansion phrase-card" data-open={readingExpansion || undefined}>
              <ExpandedAnnotation key={expansionKey} markdown={expansion} onOpen={setExpanded} {...paperReferenceProps} leanContext={phraseRow} />
            </div>
          )}
          {paired && (
            <section className="map-pane__local" hidden={readingExpansion} aria-label={overviewFallback || referenceMap ? "Whole-paper graph" : "Local dependency graph"}>
              <div className="map-pane__drawing">
                <GraphBoundary scope={overviewFallback || referenceMap ? "the whole-paper graph" : `graph around ${focus!.subjects.join(", ")}`}>{drawing}</GraphBoundary>
              </div>
            </section>
          )}
        </div>
      ) : few ? (
        <div className="map-pane__lean map-pane__few" data-neighbours={neighbours}>
          {neighbours === 0 ? (
            <p className="map-pane__fewline">Nothing in the recorded graph uses this or is used by it: no link the paper states and no use in the Lean is recorded at either end.</p>
          ) : (
            <p className="map-pane__fewline">
              {(["uses", "usedBy"] as const).map((side) => {
                const ids = side === "uses" ? counts.usesIds : counts.usedByIds;
                if (!ids.length) return null;
                return (
                  <span key={side} className="map-pane__fewside">
                    <span className="map-pane__fewword">{side === "uses" ? "The selection uses" : "These use the selection"}</span>
                    {ids.map((id, i) => (
                      <span key={id}>
                        {i > 0 && ", "}
                        <button type="button" onClick={() => onSubject(id)} title={side === "uses" ? counts.usesHow : counts.usedByHow}>
                          {cardOf(id) ? renderTitle(cardOf(id)!) : id}
                        </button>
                      </span>
                    ))}
                  </span>
                );
              })}
              <span className="map-pane__fewnote">Too few to draw: {neighbours === 1 ? "this is the one recorded neighbour" : `these are all ${neighbours} recorded neighbours`}.</span>
            </p>
          )}
          <LeanDock
            {...paperReferenceProps}
            open={dockOpen}
            ties={ties}
            stage={stage}
            alignment={alignment}
            slot={preview ?? heldList}
            onPick={(id) => onRecord?.(id)}
            onPoint={onPoint}
            onName={onName}
            passageHref={passageHref ?? ((s, a) => routeHref({ view: "read", stage: s, anchor: a }))}
          />
        </div>
      ) : (
        <div ref={viewRef} className={`map-pane__graphview${folded ? " is-folded" : ""}${dockWide || folded ? "" : " is-brief"}`}>
          <div className="map-pane__drawing">
            {unlinked && (
              <h3 className="map-pane__unlinked">Whole proof map</h3>
            )}
            <GraphBoundary scope={showWhole ? `whole proof map of ${goal}` : `graph around ${focus?.subjects.join(", ") || "nothing"}`}>{drawing}</GraphBoundary>
          </div>
          {!folded && dockWide && !(unlinked && !preview) && (
            <div
              className="map-pane__handle"
              role="separator"
              aria-orientation="horizontal"
              aria-label="Size the part under the graph"
              aria-valuemin={Math.round(DOCK_MIN * 100)}
              aria-valuemax={Math.round(DOCK_MAX * 100)}
              aria-valuenow={Math.round(share * 100)}
              tabIndex={0}
              onPointerDown={onHandleDown}
              onKeyDown={onHandleKey}
            >
              <span aria-hidden="true" />
            </div>
          )}
          {!(unlinked && !preview) && (
          <div className="map-pane__dock">
            <LeanDock
            {...paperReferenceProps}
              open={dockOpen}
              ties={ties}
              stage={stage}
              alignment={alignment}
              slot={preview ?? (previewCard ? null : heldList)}
              brief={!dockWide && !folded}
              onBrief={folded ? undefined : setDockWide}
              onRelease={onRelease}
              noClose={!pin && !decl && !held}
              onOpenLean={() => {
                layoutFocus.current = "lean";
                onMode("lean");
              }}
              onPick={(id) => onRecord?.(id)}
              onPoint={onPoint}
              onName={onName}
              passageHref={passageHref ?? ((s, a) => routeHref({ view: "read", stage: s, anchor: a }))}
            />
          </div>
          )}
        </div>
      )}
    </section>
  );
});

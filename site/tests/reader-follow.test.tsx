// The map beside the paper: which records and main result a passage selects,
// exclusive unfolding (exactly the branches that draw them), and the reader
// taking control (a pan, zoom or unfold pauses following; the toggle resumes).
import { act, createRef } from "react";
import { createRoot, type Root } from "react-dom/client";
import { afterEach, beforeEach, describe, expect, it, vi } from "vitest";
import { graphFixture, structureFixture } from "./fixtures";
import { chooseGoal, neededExpansion, pathFromGoal, reach, scopedGraph, visibleSet } from "../src/map/treeModel";
import { passageOf, passageRecords } from "../src/reader/page/model";
import { Signal } from "../src/reader/page/signal";
import { paneForStatement, pdfReadingAt, type Followed, type Pointed } from "../src/reader/page/rightPage";
import { tieModel } from "../src/reader/ties";
import type { MapViewHandle } from "../src/map/ArgumentTree";
import type { Alignment, PhraseLean, Tie } from "../src/api/lean";

const graph = graphFixture();
const goal = "full_support";
const scoped = scopedGraph(graph, goal);
const reachOf = (g: string) => reach(scopedGraph(graph, g), g);
const insets = { top: 20, right: 20, bottom: 20, left: 20 };

describe("the pane in automatic reading", () => {
  const tie: Tie = { record: goal, at: "b10-20", anchor: "passage", role: "statement", lean: true, name: null, module: null, lines: null };
  const decl: PhraseLean = { name: "Example.result", module: "Example", line: 5, end_line: 7, lines: [5, 7], relation: "states", note: "" };
  const alignment: Alignment = {
    dictionary: [],
    records: { [goal]: { short: "Full support", lean: [], statements: [{
      at: tie.at, paper: "expository", role: "statement", markdown: "A result.",
      start_byte: 10, end_byte: 20, anchor: tie.anchor, section: "", heading_id: null, lean: [decl],
    }] } },
  };

  it("uses Graph when there's no declaration the pane can show", () => {
    expect(paneForStatement(undefined, alignment)).toBe("graph");
    expect(paneForStatement({ ...tie, lean: false }, alignment)).toBe("graph");
    expect(paneForStatement({ ...tie, rows: [] }, alignment)).toBe("graph");
    expect(paneForStatement({ ...tie, record: "unmapped" }, alignment)).toBe("graph");
    expect(paneForStatement(tie, null)).toBe("graph");
  });

  it("uses Lean for phrase rows and legacy ties without waiting for supporting data", () => {
    expect(paneForStatement({ ...tie, rows: [decl] }, null)).toBe("lean");
    expect(paneForStatement({ ...tie, record: "", name: decl.name, module: decl.module }, null)).toBe("lean");
    expect(paneForStatement(tie, undefined)).toBe("lean");
    expect(paneForStatement(tie, alignment)).toBe("lean");
  });

  it("uses a record's declarations when the reader selected that record", () => {
    const record = { ...alignment.records[goal], lean: [decl] };
    const linked = { ...alignment, records: { [goal]: record } };
    expect(paneForStatement(undefined, linked, goal)).toBe("lean");
    expect(paneForStatement(undefined, linked)).toBe("graph");
  });

  it("follows an exact PDF mark through view changes and releases it on the reader's next scroll", () => {
    const marks = new Map([[tie.at, {}], ["b30-40", {}]]);
    expect(pdfReadingAt(marks, tie.at, undefined, false)).toBe(tie.at);
    expect(pdfReadingAt(marks, tie.at, "b30-40", false)).toBe(tie.at);
    expect(pdfReadingAt(marks, tie.at, "b30-40", true)).toBe("b30-40");
    expect(pdfReadingAt(marks, tie.at, undefined, true)).toBeUndefined();
    expect(pdfReadingAt(marks, "56", "b30-40", false)).toBe("b30-40");
  });
});

describe("passage → records → main result", () => {
  const expository = structureFixture("expository");
  it("takes the passage's claims then assumptions, as the inspector lists them", () => {
    const p = passageOf(expository, "contact-and-gap")!;
    expect(passageRecords(p)).toEqual([...p.claim_ids, ...p.assumption_ids]);
  });

  it("chooses the main result whose argument contains most of them", () => {
    const records = passageRecords(passageOf(expository, "contact-and-gap"));
    const candidates = [
      { id: "scalar_value", own: false },
      { id: "full_support", own: true },
      { id: "qaoa_thermodynamic_first", own: false },
    ];
    const counts = candidates.map((c) => records.filter((id) => reachOf(c.id).has(id)).length);
    const best = candidates[counts.indexOf(Math.max(...counts))].id;
    expect(chooseGoal(records, candidates, reachOf, "scalar_value")).toBe(best);
  });

  it("prefers the account's own result on a tie, then the current one, and keeps the current one when nothing is contained", () => {
    const flat = () => new Set(["x"]);
    expect(chooseGoal(["x"], [{ id: "a", own: false }, { id: "b", own: true }], flat, "a")).toBe("b");
    expect(chooseGoal(["x"], [{ id: "a", own: false }, { id: "b", own: false }], flat, "b")).toBe("b");
    expect(chooseGoal(["nothing"], [{ id: "a", own: true }], flat, "c")).toBe("c");
  });
});

describe("exclusive expansion", () => {
  const deep = [...reach(scoped, goal)].filter((id) => (pathFromGoal(scoped, goal, id)?.length ?? 0) >= 4 && graph.nodes.get(id)!.kind !== "assumption");

  it("opens exactly the routes to the records, short of the records themselves", () => {
    const target = deep[0];
    const open = neededExpansion(scoped, goal, [target]);
    const path = pathFromGoal(scoped, goal, target)!;
    expect([...open].sort()).toEqual(path.slice(1, -1).sort());
    expect(visibleSet(scoped, goal, open).has(target)).toBe(true);
    // Nothing fewer draws it.
    for (const id of open) {
      const less = new Set(open);
      less.delete(id);
      expect(visibleSet(scoped, goal, less).has(target)).toBe(false);
    }
  });

  it("draws an assumption through a record that assumes it, without opening that record", () => {
    const assumption = [...reach(scoped, goal)].find((id) => graph.nodes.get(id)!.kind === "assumption" && (pathFromGoal(scoped, goal, id)?.length ?? 0) >= 4)!;
    const path = pathFromGoal(scoped, goal, assumption)!;
    const open = neededExpansion(scoped, goal, [assumption]);
    expect(open.has(path[path.length - 2])).toBe(false);
    expect(visibleSet(scoped, goal, open).has(path[path.length - 2])).toBe(true);
  });
});

// ---- The engine: focusIds and pausing ---------------------------------------------------

let root: Root;
let container: HTMLDivElement;

beforeEach(() => {
  (globalThis as Record<string, unknown>).IS_REACT_ACT_ENVIRONMENT = true;
  vi.stubGlobal("ResizeObserver", class { observe() {} disconnect() {} });
  vi.stubGlobal("matchMedia", (q: string) => ({ matches: false, media: q, addEventListener() {}, removeEventListener() {} }));
  sessionStorage.clear();
  container = document.createElement("div");
  document.body.appendChild(container);
  root = createRoot(container);
});

afterEach(() => {
  act(() => root.unmount());
  container.remove();
  vi.unstubAllGlobals();
});

describe("ArgumentTree.focusIds and onUserMove", async () => {
  const { ArgumentTree } = await import("../src/map/ArgumentTree");
  type Handle = import("../src/map/ArgumentTree").MapViewHandle;
  const opened = () => [...container.querySelectorAll<HTMLElement>(".card__inputs[aria-expanded='true']")].map((b) => b.closest<HTMLElement>(".card")!.dataset.record!).sort();
  const draw = (props: Record<string, unknown> = {}, ref = createRef<Handle>()) => {
    act(() => root.render(<ArgumentTree ref={ref} graph={graph} goal={goal} insets={insets} persist={false} onSelect={() => {}} onTrace={() => {}} {...props} />));
    return ref;
  };
  const deep = [...reach(scoped, goal)].filter((id) => (pathFromGoal(scoped, goal, id)?.length ?? 0) >= 4 && graph.nodes.get(id)!.kind !== "assumption");

  it("unfolds exactly what draws the records and folds the rest, lighting them without saving", () => {
    const onUserMove = vi.fn();
    const a = deep[0];
    const b = deep.find((id) => !pathFromGoal(scoped, goal, id)!.some((p) => pathFromGoal(scoped, goal, a)!.slice(1, -1).includes(p)) ) ?? deep[deep.length - 1];
    const ref = draw({ onUserMove, litIds: new Set([a]) });
    act(() => void ref.current!.focusIds([a], { exclusive: true }));
    expect(opened()).toEqual([...neededExpansion(scoped, goal, [a])].sort());
    expect(container.querySelector(`.card[data-record="${a}"]`)!.className).toContain("is-passage");
    act(() => void ref.current!.focusIds([b], { exclusive: true }));
    expect(opened()).toEqual([...neededExpansion(scoped, goal, [b])].sort());
    expect(onUserMove).not.toHaveBeenCalled();
    expect(Object.keys(sessionStorage).filter((k) => k.startsWith("lx-tree-expanded"))).toEqual([]);
  });

  it("reports an unfold or a wheel as the reader taking control", () => {
    const onUserMove = vi.fn();
    draw({ onUserMove });
    const inputs = container.querySelector<HTMLButtonElement>(".card__inputs")!;
    act(() => inputs.click());
    expect(onUserMove).toHaveBeenCalledTimes(1);
    act(() => void container.querySelector(".tree")!.dispatchEvent(new WheelEvent("wheel", { deltaY: 30, bubbles: true, cancelable: true })));
    expect(onUserMove).toHaveBeenCalledTimes(2);
  });
});

// ---- The pane: following, pausing, back into the text -----------------------------------

vi.mock("../src/app/data", () => ({ useEdition: () => ({ graph }) }));
vi.mock("../src/app/router", () => ({ navigate: vi.fn(), routeHref: () => "#" }));
vi.mock("../src/map/TheoremPlate", () => ({
  TheoremBody: () => null,
  StatementExcerpt: () => null,
  mainGoal: () => "full_support",
  startingGoals: () => [
    { id: "full_support", title: "Full support", stages: ["long", "short", "expository"] },
    { id: "scalar_value", title: "Value identities", stages: ["long"] },
  ],
}));

describe("MapPane", async () => {
  const { MapPane } = await import("../src/reader/page/MapPane");
  const structures = { expository: structureFixture("expository") };

  const signals = {
    heading: new Signal<string | null>(null),
    part: new Signal(0),
    follow: new Signal<Followed>({ tie: null, anchor: null, part: 0 }),
    shownTie: new Signal<{ tie: number; at: string } | null>(null),
    point: new Signal<Pointed | null>(null),
    caption: new Signal<string | null>(null),
  };
  const ties = tieModel(null);
  // jsdom lays nothing out and has no element scrolling: the drawing still builds every card and line.
  beforeEach(() => {
    Element.prototype.scrollTo ??= function scrollTo() {};
  });

  function show(anchor: string | null, props: Record<string, unknown> = {}) {
    act(() => signals.follow.set({ tie: null, anchor, part: 0 }));
    act(() => root.render(<MapPane stage="expository" structures={structures} signals={signals} ties={ties} pin={null} mode="graph" onMode={() => {}} onRecord={() => {}} onRelease={() => {}} onPoint={() => {}} {...props} />));
  }
  const drawn = (band: string) => [...container.querySelectorAll<HTMLElement>(`.fg__card[data-band="${band}"]`)].map((el) => el.dataset.card!);
  const argument = (id: string, side: "out" | "in") =>
    (side === "out" ? graph.out : graph.in).get(id)!.filter((e) => e.kind === "supports" || e.kind === "assumes").map((e) => (side === "out" ? e.to : e.from));

  it("opens on one statement near the reading position, every record that uses it on the left and every record it uses on the right", () => {
    show(null);
    const subject = drawn("subject");
    expect(subject).toHaveLength(1);
    const [id] = subject;
    if (id.startsWith("decl:")) return;
    const users = new Set(argument(id, "in").filter((x) => x !== id));
    const uses = new Set(argument(id, "out").filter((x) => x !== id && !users.has(x)));
    for (const u of users) expect(drawn("users")).toContain(u);
    for (const u of uses) expect(drawn("uses")).toContain(u);
    expect(container.querySelector(".fg__more, .nb-view__more")).toBeNull();
  });

  it("names the chain of uses up to the main result, each link a way in", () => {
    const onRecord = vi.fn();
    const deep = [...reach(scoped, goal)].find((id) => (pathFromGoal(scoped, goal, id)?.length ?? 0) >= 3 && graph.nodes.get(id)!.kind === "claim")!;
    show(null, { pin: { record: deep, tie: null }, onRecord });
    const crumbs = [...container.querySelectorAll<HTMLButtonElement>(".fg__crumb button")];
    expect(crumbs.length).toBeGreaterThanOrEqual(2);
    expect(crumbs[crumbs.length - 1].className).toContain("is-main");
    act(() => crumbs[crumbs.length - 1].click());
    expect(onRecord).toHaveBeenCalledWith(goal);
    show(null, { pin: { record: goal, tie: null } });
    expect(container.querySelector(".fg__route")!.textContent).toMatch(/^This is (the paper’s main result|one of the paper’s main results)\.$/);
  });

  it("changes the subject on a card click and never the view", () => {
    const onRecord = vi.fn();
    const onMode = vi.fn();
    show(null, { onRecord, onMode });
    const neighbour = container.querySelector<HTMLButtonElement>('.fg__card[data-band="uses"], .fg__card[data-band="users"]')!;
    act(() => neighbour.click());
    expect(onRecord).toHaveBeenCalledWith(neighbour.dataset.card);
    expect(onMode).not.toHaveBeenCalled();
  });

  it("keeps the dock under the graph, never empty, with nothing open", () => {
    show(null);
    expect(container.querySelector(".fg")).not.toBeNull();
    expect(container.querySelector(".map-pane__dock .lean-page")!.textContent!.trim()).not.toBe("");
  });

  it("reports the exact passage shown in Auto, including a tie with no map record", () => {
    const passages = tieModel({
      meaning: "",
      passages: [],
      segments: [[0, 5, [0]]],
      ties: [{ record: "", role: "statement", lean: true, name: "A", module: "M", lines: [1, 2], anchor: "changed-cases", at: "b0-5" }],
    });
    show("changed-cases", { mode: "lean", ties: passages });
    act(() => signals.follow.set({ tie: 0, anchor: "changed-cases", part: 0 }));
    expect(signals.shownTie.get()).toEqual({ tie: 0, at: "b0-5" });
    show("changed-cases", { mode: "lean", ties: passages, decl: "A" });
    expect(signals.shownTie.get()).toBeNull();
  });

  it("keeps an unlinked opening in the selected tab", () => {
    show("changed-cases", { mode: "lean" });
    expect(container.querySelector(".map-pane .tree")).toBeNull();
    expect(container.querySelector(".map-pane__lean .lean-page")).not.toBeNull();
    expect(signals.shownTie.get()).toBeNull();

    show(null, { mode: "graph" });
    act(() => signals.follow.set({ tie: null, anchor: null, part: 0, atTop: true }));
    expect(container.querySelector(".map-pane .tree")).not.toBeNull();
    expect(container.querySelector(".map-pane__unlinked")?.textContent).toBe("Whole proof map");
    expect(container.querySelector(".map-pane__dock")).toBeNull();
  });

  it("keeps keyboard focus in the pane when Open its Lean replaces the graph dock", () => {
    const pin = { record: goal, tie: null };
    const onMode = vi.fn();
    show(null, { pin, onMode, graphRequested: true });
    const open = [...container.querySelectorAll<HTMLButtonElement>(".map-pane__dock button")].find((button) => button.textContent === "Open its Lean")!;
    act(() => {
      open.focus();
      open.click();
    });
    expect(onMode).toHaveBeenCalledWith("lean");
    show(null, { pin, mode: "lean", onMode });
    expect(open.isConnected).toBe(false);
    expect(container.querySelector(".map-pane")!.contains(document.activeElement)).toBe(true);
  });

  it("combines a linked statement's Lean and graph, then offers the separate tabs and lets the reader recombine", () => {
    const onMode = vi.fn();
    const onCombine = vi.fn();
    const linkedTies = tieModel({
      meaning: "",
      passages: [],
      segments: [[0, 5, [0]]],
      ties: [{ record: goal, role: "statement", lean: true, name: "Example.result", module: "Example", lines: [1, 2], anchor: "contact-and-gap", at: "b0-5" }],
    });
    const props = { pin: { record: goal, tie: 0 }, ties: linkedTies, onMode, onCombine };
    const button = (label: string) => [...container.querySelectorAll<HTMLButtonElement>("button")].find((item) => item.textContent === label)!;

    show(null, { ...props, mode: "lean" });
    expect(container.querySelector(".map-pane__paired .lean-page")).not.toBeNull();
    expect(container.querySelector(".map-pane__paired .map-pane__local")).not.toBeNull();
    expect(container.querySelector(".mode-toggle")).toBeNull();
    expect(button("Combine views")).toBeUndefined();
    act(() => button("Minimise graph").click());

    expect(container.querySelector(".map-pane__local")).toBeNull();
    expect(container.querySelector(".map-pane__lean .lean-page")).not.toBeNull();
    const words = [...container.querySelectorAll<HTMLButtonElement>(".mode-toggle button")];
    expect(words.map((w) => w.textContent!.replace(/ · \d+$/, ""))).toEqual(["Lean", "Graph"]);
    expect(document.activeElement).toBe(words[0]);
    act(() => words[1].click());
    expect(onMode).toHaveBeenCalledWith("graph");
    show(null, { ...props, mode: "graph", graphRequested: true });
    act(() => button("Whole proof map").click());
    expect(container.querySelector(".map-pane .tree")).not.toBeNull();
    expect(container.querySelector(".fg")).toBeNull();
    act(() => button("Neighbours of this step").click());
    expect(container.querySelector(".fg")).not.toBeNull();
    act(() => button("Combine views").click());
    expect(onCombine).toHaveBeenCalledOnce();
    show(null, { ...props, mode: "lean" });
    expect(container.querySelector(".map-pane__paired .map-pane__local")).not.toBeNull();
    expect(container.querySelector(".mode-toggle")).toBeNull();
    expect(document.activeElement).toBe(button("Minimise graph"));
  });

  it("opens an expanded annotation after the Lean and returns the same graph when closed", async () => {
    const row: PhraseLean = {
      name: "Example.result", module: "Example", line: 1, end_line: 2, lines: [1, 2], relation: "states", note: "",
      annotation: "The short note.", annotation_detail: { expanded_markdown: "The longer explanation uses $x$.", sources: [] },
    };
    const annotatedTies = tieModel({
      meaning: "",
      passages: [],
      segments: [[0, 5, [0]]],
      ties: [{ record: goal, role: "statement", lean: true, name: row.name, module: row.module, lines: row.lines,
        anchor: "contact-and-gap", at: "b0-5", rows: [row] }],
    });
    show(null, { pin: { record: goal, tie: 0 }, ties: annotatedTies, mode: "lean" });
    const lean = container.querySelector(".lean-page")!;
    const graph = container.querySelector<HTMLElement>(".map-pane__local")!;
    const details = container.querySelector<HTMLDetailsElement>(".map-pane__expansion details")!;
    expect(lean.nextElementSibling).toBe(details.parentElement);
    expect(details.parentElement!.nextElementSibling).toBe(graph);
    expect(container.querySelectorAll(".passage-annotation__expansion")).toHaveLength(1);
    expect(details.open).toBe(false);
    expect(graph.hidden).toBe(false);

    await act(async () => {
      details.open = true;
      details.dispatchEvent(new Event("toggle"));
    });
    expect(details.querySelector(".katex")).not.toBeNull();
    expect(graph.hidden).toBe(true);

    await act(async () => {
      details.open = false;
      details.dispatchEvent(new Event("toggle"));
    });
    expect(container.querySelector(".map-pane__local")).toBe(graph);
    expect(graph.hidden).toBe(false);
  });

  it("opens the drawing on a narrow pane when Graph is explicitly requested", () => {
    const width = vi.spyOn(Element.prototype, "clientWidth", "get").mockReturnValue(579);
    try {
      const button = (label: string) => [...container.querySelectorAll("button")].find(b => b.textContent === label)!;
      // With no open paragraph, the pane has the main-result focus graph.
      show(null);
      expect(button("Show the graph")).toBeTruthy();
      expect(container.querySelector(".fg__tools")).toBeNull();
      show(null, { mode: "lean" });
      show(null, { graphRequested: true });
      expect(container.querySelector(".fg__tools")).not.toBeNull();
      act(() => button("Fold the graph").click());
      expect(container.querySelector(".fg__tools")).toBeNull();
      act(() => container.querySelector<HTMLButtonElement>(".mode-toggle button:last-child")!.click());
      expect(container.querySelector(".fg__tools")).not.toBeNull();
    } finally {
      width.mockRestore();
    }
  });

  it("lights the card of a statement under the pointer", () => {
    show(null);
    const id = drawn("uses")[0] ?? drawn("subject")[0];
    act(() => signals.point.set({ tie: null, record: id }));
    expect(container.querySelector(`.fg__card[data-card="${CSS.escape(id)}"]`)!.className).toContain("is-lit");
    act(() => signals.point.set(null));
  });
});

describe("framing a passage", async () => {
  const { ArgumentTree } = await import("../src/map/ArgumentTree");
  type Handle = import("../src/map/ArgumentTree").MapViewHandle;
  const W = 820;
  const H = 900;
  const pane = { top: 20, right: 20, bottom: 20, left: 20 };

  it("puts every lit record wholly inside the visible canvas", async () => {
    // A sized canvas, measured cards and reduced motion, so the framing lands at once.
    vi.stubGlobal(
      "ResizeObserver",
      class {
        constructor(private cb: (entries: unknown[]) => void) {}
        observe(el: HTMLElement) {
          if (el.classList.contains("tree")) this.cb([{ contentRect: { width: W, height: H }, target: el }]);
        }
        disconnect() {}
      },
    );
    vi.stubGlobal("matchMedia", (q: string) => ({ matches: q.includes("reduce"), media: q, addEventListener() {}, removeEventListener() {} }));
    const height = Object.getOwnPropertyDescriptor(HTMLElement.prototype, "offsetHeight");
    Object.defineProperty(HTMLElement.prototype, "offsetHeight", { configurable: true, get() { return this.dataset?.card ? (this.dataset.card === goal ? 300 : 120) : 0; } });
    try {
      const expository = structureFixture("expository");
      for (const anchor of ["value-and-diffusion", "contact-and-gap", "endpoints", "curvature-transfer"]) {
        const records = passageRecords(passageOf(expository, anchor)).filter((id) => reach(scoped, goal).has(id) && graph.nodes.get(id)!.kind !== "assumption");
        if (!records.length) continue;
        const ref = createRef<Handle>();
        act(() => root.render(<ArgumentTree key={anchor} ref={ref} graph={graph} goal={goal} insets={pane} persist={false} litIds={new Set(records)} onSelect={() => {}} onTrace={() => {}} />));
        act(() => void ref.current!.focusIds(records, { exclusive: true }));
        await act(() => new Promise((r) => setTimeout(r, 1300)));
        const world = container.querySelector<HTMLElement>(".tree__world")!.style.transform;
        const [, tx, ty, k] = world.match(/translate\(([-\d.]+)px, ([-\d.]+)px\) scale\(([-\d.]+)\)/)!.map(Number);
        expect(k).toBeGreaterThanOrEqual(0.5 - 1e-6);
        expect(k).toBeLessThanOrEqual(1 + 1e-6);
        const lit = [...container.querySelectorAll<HTMLElement>(".card.is-passage")];
        expect(lit.length).toBeGreaterThan(0);
        for (const el of lit) {
          const [, x, y] = el.style.transform.match(/translate\(([-\d.]+)px, ([-\d.]+)px\)/)!.map(Number);
          const w = parseFloat(el.style.width);
          const h = el.dataset.card === goal ? 300 : 120;
          const box = { x0: x * k + tx, y0: y * k + ty, x1: (x + w) * k + tx, y1: (y + h) * k + ty };
          expect(box.x0, `${anchor} ${el.dataset.card}`).toBeGreaterThanOrEqual(pane.left - 0.5);
          expect(box.y0, `${anchor} ${el.dataset.card}`).toBeGreaterThanOrEqual(pane.top - 0.5);
          expect(box.x1, `${anchor} ${el.dataset.card}`).toBeLessThanOrEqual(W - pane.right + 0.5);
          expect(box.y1, `${anchor} ${el.dataset.card}`).toBeLessThanOrEqual(H - pane.bottom + 0.5);
        }
      }
    } finally {
      if (height) Object.defineProperty(HTMLElement.prototype, "offsetHeight", height);
    }
  });
});

describe("compact line limits", async () => {
  const { compactLines } = await import("../src/map/canvas/representation");
  it("fits as many title lines as the tile's height on screen holds", () => {
    // 124px card at k = 0.65: 80.6px on screen, less 18px padding and border, 15.86px lines -> 3.
    expect(compactLines(124, 0.65, "card")).toBe(3);
    expect(compactLines(124, 0.79, "card")).toBe(5);
    expect(compactLines(124, 0.52, "card")).toBe(2);
    expect(compactLines(40, 0.5, "card")).toBe(1);
    // The plate keeps a line for "MAIN RESULT"; its title starts at 24px.
    expect(compactLines(300, 0.65, "root")).toBe(5);
    expect(compactLines(200, 1, "card")).toBe(compactLines(200, 1, "lean") - 1);
  });
});

describe("the lineage", async () => {
  const { lineageOf } = await import("../src/map/treeModel");
  it("takes every record below the card, down to records with no inputs", () => {
    const scoped = scopedGraph(graph, goal);
    const top = [...reach(scoped, goal)].find((id) => id !== goal && (scoped.out.get(id) ?? []).length > 0)!;
    const lineage = lineageOf(scoped, top, undefined);
    expect(lineage.size).toBeGreaterThan(0);
    for (const id of lineage) for (const e of scoped.out.get(id) ?? []) if (["supports", "formalizes", "assumes"].includes(e.kind)) expect(lineage.has(e.to)).toBe(true);
    for (const id of lineage) expect(reach(scoped, top).has(id)).toBe(true);
    expect(lineage.has(top)).toBe(false);
  });
});

describe("shrink to fit", async () => {
  const { fitTitle, wrapLines, titlePieces } = await import("../src/map/canvas/representation");

  it("splits a Lean name after dots and underscores and between camel-case words, never inside a word", () => {
    const pieces = titlePieces("OAI.ZeroTemperatureSK.full_support", true).map((p) => p.text);
    expect(pieces).toEqual(["OAI.", "Zero", "Temperature", "SK.", "full_", "support"]);
    expect(pieces.join("")).toBe("OAI.ZeroTemperatureSK.full_support");
  });
  // Each piece 40px wide at 100px, joined by 25px spaces: about 5.2px and 3.25px at 13px.
  const words = (n: number, w = 40) => ({ pieces: Array.from({ length: n }, (_, i) => ({ w, gap: i ? 25 : 0 })) });

  it("keeps 13px when the whole title fits", () => {
    expect(fitTitle(words(3), 176, 124, 0.7, "card")).toEqual({ size: 13, lines: expect.any(Number), fits: true });
  });

  it("chooses the largest smaller size at which the whole title fits, else clamps at 11px", () => {
    // A tile 176 x 124 at k = 0.55: 80.8px wide and 49.2px tall on screen less padding (two lines at 13px).
    const t = words(14, 130);
    const fit = fitTitle(t, 176, 124, 0.55, "card");
    const width = 176 * 0.55 - 2 - 16;
    if (fit.fits) {
      expect(fit.size).toBeLessThanOrEqual(13);
      expect(wrapLines(t, fit.size, width)).toBeLessThanOrEqual(fit.lines);
      // No larger size would have fitted.
      for (let s = fit.size + 0.5; s <= 13; s += 0.5) {
        const lines = Math.max(1, Math.floor((124 * 0.55 - 19 + 0.5) / (s * 1.22)));
        expect(wrapLines(t, s, width)).toBeGreaterThan(lines);
      }
    } else expect(fit.size).toBe(11);
    expect(fitTitle(words(60, 200), 176, 124, 0.52, "card")).toMatchObject({ size: 11, fits: false });
  });

  it("breaks a Lean name only between its pieces, down to 11px", () => {
    const lean = { pieces: [{ w: 240, gap: 0 }, { w: 1020, gap: 0 }, { w: 300, gap: 0 }] };
    // The longest piece (1020 at 100px) must fit across: 112px at 11px.
    expect(fitTitle(lean, 196, 112, 0.55, "lean").fits).toBe(false);
    expect(fitTitle(lean, 196, 112, 0.7, "lean")).toMatchObject({ fits: true });
  });
});

describe("every tile shows words, and the plate", async () => {
  const { DENSE_H, DENSE_MIN_K, DENSE_TILE, DENSE_W, MAX_K, MIN_TEXT, STEPS_MIN_K, TILE, fitPlate, fitTitle, floorK, keptPieces, repFor, shortTitle, titlePieces, wrapLines, STATEMENT_W } = await import("../src/map/canvas/representation");
  const { shortTitle: tileTitle } = await import("../src/compare/useAlignment");
  const words = (n: number, w = 40) => ({ pieces: Array.from({ length: n }, (_, i) => ({ w, gap: i ? 25 : 0 })) });
  const measured = (text: string, lean = false) => ({
    pieces: titlePieces(text, lean).map((p, i) => ({ text: p.text, w: p.text.length * 52, gap: i && p.space ? 25 : 0 })),
    ellipsis: 60,
  });

  it("gives every record of the edition words at 11px or more at every scale the camera allows", () => {
    expect(floorK(true, false)).toBeCloseTo(11 / 13);
    for (const node of graph.nodes.values()) {
      const lean = node.kind === "declaration";
      for (const text of [node.label, tileTitle(node.id, node.label)]) {
        const t = measured(text, lean);
        for (let k = DENSE_MIN_K; k <= MAX_K + 1e-9; k += 0.05) {
          const fit = fitTitle(t, DENSE_W, DENSE_H, k, lean ? "lean" : "card", DENSE_TILE);
          expect(fit.size).toBeGreaterThanOrEqual(MIN_TEXT);
          if (!fit.fits) expect(fit.short?.replace("…", "").length).toBeGreaterThan(0);
        }
        for (let k = STEPS_MIN_K; k <= 0.8; k += 0.05) {
          const fit = fitTitle(t, 176, 104, k, lean ? "lean" : "card", TILE);
          expect(fit.size).toBeGreaterThanOrEqual(MIN_TEXT);
          if (!fit.fits) expect(fit.short?.replace("…", "").length).toBeGreaterThan(0);
        }
      }
    }
  });

  it("holds two lines in a dense tile at the floor", () => {
    expect(fitTitle(words(4, 300), DENSE_W, DENSE_H, DENSE_MIN_K, "card", DENSE_TILE)).toMatchObject({ fits: true, lines: 2 });
  });

  it("draws tiles at every scale in the dense layout", () => {
    expect(repFor(1.8, true)).toBe("compact");
    expect(repFor(1.8)).toBe("card");
  });

  it("cuts one word wider than a line rather than leaving the tile empty", () => {
    const fit = fitTitle(measured("Unbreakablelongwordthatcannotfitonanylineofatile"), DENSE_W, DENSE_H, DENSE_MIN_K, "card", DENSE_TILE);
    expect(fit).toMatchObject({ fits: false, kept: 0 });
    expect(fit.short).toMatch(/^Unbreak.*…$/);
    expect(wrapLines(words(3, 900), 11, 90)).toBe(Infinity);
  });

  it("cuts after a whole word, with room for the ellipsis, and drops trailing punctuation", () => {
    const t = {
      pieces: ["Existence,", "coupling", "and", "uniqueness", "of", "the", "controlled", "diffusion"].map((text, i) => ({ text, w: text.length * 50, gap: i ? 25 : 0 })),
      ellipsis: 100,
    };
    // At 10px a 60px line holds "Existence," (50px), then "coupling and" (57.5px), but "and…" would overflow.
    const kept = keptPieces(t, 10, 60, 2);
    expect(kept).toBe(2);
    expect(shortTitle(t, kept)).toBe("Existence, coupling…");
    expect(shortTitle(t, 1)).toBe("Existence…");
    expect(shortTitle(t, 4)).toBe("Existence, coupling and uniqueness…");
    expect(fitTitle(t, 176, 40, 0.5, "card")).toMatchObject({ fits: false, short: expect.stringMatching(/…$/) });
  });

  it("keeps hyphenated words whole in the plate's title", () => {
    expect(titlePieces("Full support of zero-temperature SK minimizers", false, true).map((p) => p.text)).toEqual(["Full", "support", "of", "zero-temperature", "SK", "minimizers"]);
    expect(titlePieces("zero-temperature", false).map((p) => p.text)).toEqual(["zero-", "temperature"]);
  });

  it("adds the theorem's first sentence to the plate when it is wide and tall enough", () => {
    const title = words(6, 400);
    // Two lines at 24px, or one line at 19.5px, within a fifth of it: the plate takes one line.
    expect(fitPlate(title, 800, 427, 0.65, 91)).toMatchObject({ size: 19.5, lines: 1, fits: true, statement: true });
    // The 560px measure holds the six words at 21px (25.25 x 21 = 530px).
    expect(fitPlate(title, 800, 427, 0.85, 91)).toMatchObject({ size: 21, lines: 1, statement: true });
    // Unmeasured, too narrow for STATEMENT_W, or too short: the title alone.
    expect(fitPlate(title, 800, 427, 0.65, 0).statement).toBe(false);
    expect(800 * 0.44 - 18).toBeLessThan(STATEMENT_W);
    expect(fitPlate(title, 800, 427, 0.44, 91).statement).toBe(false);
    expect(fitPlate(title, 800, 200, 0.6, 91)).toMatchObject({ statement: false, fits: true });
  });
});

describe("opening a card", async () => {
  const { ArgumentTree } = await import("../src/map/ArgumentTree");
  const W = 1400;
  const H = 700;
  const stub = () => {
    vi.stubGlobal(
      "ResizeObserver",
      class {
        constructor(private cb: (entries: unknown[]) => void) {}
        observe(el: HTMLElement) {
          if (el.classList.contains("tree")) this.cb([{ contentRect: { width: W, height: H }, target: el }]);
        }
        disconnect() {}
      },
    );
    vi.stubGlobal("matchMedia", (q: string) => ({ matches: q.includes("reduce"), media: q, addEventListener() {}, removeEventListener() {} }));
    const height = Object.getOwnPropertyDescriptor(HTMLElement.prototype, "offsetHeight");
    Object.defineProperty(HTMLElement.prototype, "offsetHeight", { configurable: true, get() { return this.dataset?.card ? (this.dataset.card === goal ? 300 : 120) : 0; } });
    return () => {
      if (height) Object.defineProperty(HTMLElement.prototype, "offsetHeight", height);
    };
  };
  const draw = async () => {
    const restore = stub();
    cleanup = restore;
    const ref = createRef<MapViewHandle>();
    const onSelect = vi.fn();
    act(() => root.render(<ArgumentTree ref={ref} graph={graph} goal={goal} insets={insets} persist={false} onSelect={onSelect} onTrace={() => {}} />));
    await act(() => new Promise((r) => setTimeout(r, 1300)));
    return { ref, onSelect };
  };
  let cleanup: (() => void) | null = null;
  afterEach(() => {
    cleanup?.();
    cleanup = null;
  });

  it("zooms vertical wheel and pinch gestures about the pointer, and pans horizontal gestures", async () => {
    const { ref } = await draw();
    const scene = () => ref.current!.getScene().camera;
    const before = scene();
    const tree = container.querySelector(".tree")!;
    const wheel = (init: WheelEventInit, target = tree) => {
      const event = new WheelEvent("wheel", { bubbles: true, cancelable: true, clientX: 300, clientY: 200, ...init });
      act(() => { target.dispatchEvent(event); });
      return event.defaultPrevented;
    };
    expect(wheel({ deltaY: -10.5, deltaX: 0.4 })).toBe(true);
    const zoomed = scene();
    expect(zoomed.k).toBeGreaterThan(before.k);
    expect((300 - zoomed.x) / zoomed.k).toBeCloseTo((300 - before.x) / before.k);
    expect((200 - zoomed.y) / zoomed.k).toBeCloseTo((200 - before.y) / before.k);
    wheel({ deltaY: 10.5 });
    expect(scene().k).toBeCloseTo(before.k);
    wheel({ deltaX: 60 });
    expect(scene().k).toBeCloseTo(before.k);
    expect(scene().x).toBeCloseTo(before.x - 60, 0);
    wheel({ deltaY: -40, ctrlKey: true });
    expect(scene().k).toBeGreaterThan(before.k);
    wheel({ deltaY: 40, metaKey: true });
    expect(scene().k).toBeCloseTo(before.k);
    const after = scene();
    expect(wheel({ deltaY: 100 }, tree.querySelector(".tree__ui")!)).toBe(false);
    expect(scene()).toEqual(after);
    // Browsers can report wheel deltas in lines or whole pages. The camera still enforces its bounds.
    for (const deltaMode of [WheelEvent.DOM_DELTA_LINE, WheelEvent.DOM_DELTA_PAGE]) {
      const startScale = scene().k;
      wheel({ deltaMode, deltaY: -1 });
      const increased = scene().k;
      expect(increased).toBeGreaterThan(startScale);
      wheel({ deltaMode, deltaY: 1 });
      expect(scene().k).toBeLessThan(increased);
    }
  });

  it("selects on a click without unfolding or zooming, and hover draws nothing new", async () => {
    const { ref, onSelect } = await draw();
    const before = container.querySelectorAll(".card").length;
    const k = ref.current!.getScene().camera.k;
    const el = container.querySelector<HTMLElement>(".card:not(.card--root) .card__open")!;
    const card = el.closest<HTMLElement>(".card")!;
    act(() => card.dispatchEvent(new PointerEvent("pointerenter", { bubbles: false })));
    await act(() => new Promise((r) => setTimeout(r, 420)));
    expect(container.querySelectorAll(".card").length).toBe(before);
    act(() => el.click());
    expect(onSelect).toHaveBeenCalledWith(card.dataset.record);
    await act(() => new Promise((r) => setTimeout(r, 60)));
    expect(container.querySelectorAll(".card").length).toBe(before);
    expect(ref.current!.getScene().camera.k).toBe(k);
  });
});


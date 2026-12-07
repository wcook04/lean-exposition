// The reader design (docs/reader-design.md): section aids set under their heads, the pane's
// remembered choices, the subject band, the inspector's order and words, and the conventions
// that bear on a card.
import { act } from "react";
import { createRoot, type Root } from "react-dom/client";
import { afterEach, beforeEach, describe, expect, it, vi } from "vitest";
import type { PhraseLean } from "../src/api/lean";
import { ReaderTour } from "../src/reader/ReaderTour";

vi.mock("@instance/site", async (importOriginal) => {
  const original = (await importOriginal()) as { default: Record<string, unknown> };
  return { default: { ...original.default, library: true, comparisonsHeld: undefined } };
});

const AIDS = {
  glossary: [
    { term: "Natural subtraction", convention: "$a - b = 0$ when $b > a$.", cards: ["declaration:Euler.first"] },
    { term: "Unrelated", convention: "Nothing here.", cards: ["tie:other"] },
    { term: "Real division", convention: "$x / 0 = 0$.", cards: ["tie:p1", "result:Euler.second"] },
  ],
  showcase: [
    { card: "p1", why: "The main estimate, stated as the paper states it.", text: "x" },
    { card: "p2", why: "A definition that differs from the paper's.", text: "y" },
  ],
};

beforeEach(() => {
  vi.stubGlobal(
    "fetch",
    vi.fn(async (url: string) => {
      const body = String(url).endsWith("aids.json") ? AIDS : String(url).endsWith("lean-notes.json") ? { notes: {} } : null;
      return { ok: body !== null, json: async () => body } as Response;
    }),
  );
});
afterEach(() => {
  vi.unstubAllGlobals();
});

it("lets reading keys pass through its tour and undoes the sample expansion on Escape", async () => {
  vi.useFakeTimers();
  const host = document.createElement("div");
  host.innerHTML = '<button type="button">Help</button><div class="map-pane"><div class="map-pane__expansion"><details><summary>Expanded annotation</summary></details></div></div><div class="mount"></div>';
  document.body.append(host);
  const opener = host.querySelector("button")!;
  const details = host.querySelector("details")!;
  const summary = host.querySelector("summary")!;
  const rect = new DOMRect(20, 100, 150, 34);
  vi.spyOn(summary, "getClientRects").mockReturnValue([rect] as unknown as DOMRectList);
  vi.spyOn(summary, "getBoundingClientRect").mockReturnValue(rect);
  const root = createRoot(host.querySelector(".mount")!);
  const close = vi.fn(() => root.render(null));
  try {
    opener.focus();
    await act(async () => root.render(<ReaderTour capabilities={{ passages: true, lean: true, expansion: true, graph: true }} onClose={close} />));
    const next = () => document.querySelector<HTMLButtonElement>(".reader-tour__next")!;
    expect(document.activeElement).toBe(next());
    const arrow = new KeyboardEvent("keydown", { key: "ArrowRight", bubbles: true, cancelable: true });
    next().dispatchEvent(arrow);
    expect(arrow.defaultPrevented).toBe(false);
    await act(async () => next().click());
    await act(async () => next().click());
    await act(async () => vi.advanceTimersByTime(710));
    expect(details.open).toBe(true);
    const escape = new KeyboardEvent("keydown", { key: "Escape", bubbles: true, cancelable: true });
    await act(async () => next().dispatchEvent(escape));
    expect(escape.defaultPrevented).toBe(true);
    expect(close).toHaveBeenCalledOnce();
    expect(details.open).toBe(false);
    expect(document.activeElement).toBe(opener);
  } finally {
    await act(async () => root.unmount());
    host.remove();
    vi.useRealTimers();
  }
});

it("offers only the tour steps available in the current edition", async () => {
  const host = document.createElement("div");
  document.body.append(host);
  const root = createRoot(host);
  const close = vi.fn();
  try {
    await act(async () => root.render(<ReaderTour capabilities={{ passages: false, lean: false, expansion: false, graph: false }} onClose={close} />));
    const tour = document.querySelector(".reader-tour")!;
    expect(tour.querySelector("h2")?.textContent).toBe("Find a section");
    expect(tour.querySelector("[aria-label='Step 1 of 1']")).not.toBeNull();
    expect(tour.querySelector(".reader-tour__next")?.textContent).toBe("Done");
  } finally {
    await act(async () => root.unmount());
    host.remove();
  }
});

// ---------------------------------------------------------------- section aids

describe("section aids", async () => {
  const { sectionAidFor, sectionAidHtml, prepareDocument } = await import("../src/reader/engine");

  const aids = {
    "5.6": "By number.",
    "Whole Title Here": "By whole title.",
    "Background": "By title without number.",
    A: "By appendix letter.",
  };

  it("finds an aid by section number, whole title, title without its number, or appendix letter", () => {
    expect(sectionAidFor(aids, "5.6 Anything at all")).toBe("By number.");
    expect(sectionAidFor(aids, "5.6. Anything at all")).toBe("By number.");
    expect(sectionAidFor(aids, "Whole Title Here")).toBe("By whole title.");
    expect(sectionAidFor(aids, "2 Background")).toBe("By title without number.");
    expect(sectionAidFor(aids, "A Proof of the lemma")).toBe("By appendix letter.");
    expect(sectionAidFor(aids, "Appendix A. Proof of the lemma")).toBe("By appendix letter.");
    expect(sectionAidFor({ "The flow on $\\mathbb R^3$": "The whole-space flow." }, "The flow on \\mathbb R^3")).toBe("The whole-space flow.");
    expect(sectionAidFor(aids, "7 Something else")).toBeNull();
    expect(sectionAidFor(aids, "Introduction")).toBeNull();
  });

  it("sets a one-sentence aid as a paragraph, escaped", () => {
    const html = sectionAidHtml("This section defines <b> & proves nothing.");
    const el = document.createElement("div");
    el.innerHTML = html;
    expect(el.children).toHaveLength(1);
    expect(el.firstElementChild!.tagName).toBe("P");
    expect(el.firstElementChild!.classList.contains("section-aid")).toBe(true);
    expect(el.querySelector(".section-aid__label")?.textContent).toBe("Section takeaway.");
    expect(el.querySelector("details")).toBeNull();
    expect(html).toContain("&lt;b&gt; &amp; proves");
    expect(html).not.toContain("<b>");
  });

  it("sets a longer aid as a disclosure: the first sentence in the summary, the rest in the body", () => {
    const first = "The formal development proves the bound $|x| \\le 1.5$ for every admissible flow.";
    const rest = "It then extends it to the closure. Nothing else is formalised.";
    const el = document.createElement("div");
    el.innerHTML = sectionAidHtml(`${first} ${rest}`);
    const details = el.querySelector("details.section-aid")!;
    expect(details).not.toBeNull();
    const summary = details.querySelector("summary")!;
    // The formula is typeset, and its full stop did not end the sentence.
    expect(summary.querySelector(".katex")).not.toBeNull();
    const label = summary.querySelector(".section-aid__label")!.textContent!;
    const summaryText = summary.textContent!.replace(label, "").trim();
    expect(summaryText.endsWith("for every admissible flow.")).toBe(true);
    expect(summaryText).not.toContain("closure");
    const body = details.querySelector(":scope > p")!.textContent!;
    expect(body).toContain("It then extends it to the closure. Nothing else is formalised.");
    expect(body).not.toContain("admissible flow");
  });

  it("keeps a short authored takeaway visible and its detailed note behind the disclosure", () => {
    const el = document.createElement("div");
    el.innerHTML = sectionAidHtml("The next wave starts here.\n\nThe formal argument estimates both residual terms.");
    expect(el.querySelector("summary")?.textContent).toContain("The next wave starts here.");
    expect(el.querySelector("summary")?.textContent).not.toContain("residual");
    expect(el.querySelector("details > p")?.textContent).toContain("The formal argument estimates both residual terms.");
  });

  const source = [
    "# 5.6 The paper's title",
    "",
    "Authors.",
    "",
    "## 5.6 Main estimate",
    "",
    "We prove it.",
    "",
    "### A. Appendix part",
    "",
    "More text.",
    "",
    "## 9 Unaided",
    "",
    "End.",
    "",
  ].join("\n");
  const prepare = (sectionAids?: Record<string, string>) =>
    prepareDocument({ stage: "t", bytes: new TextEncoder().encode(source), documentPath: "t/paper.md", documentPaths: { t: "t/paper.md" }, ...(sectionAids ? { sectionAids } : {}) });

  it("inserts the aid directly after its h2 or h3, and never after an h1", () => {
    const html = prepare({ "5.6": "Aid for five six.", A: "Aid for the appendix." }).renderAll().map((p) => p.html).join("");
    const el = document.createElement("div");
    el.innerHTML = html;
    const h1 = el.querySelector("h1")!;
    const h2 = el.querySelector("h2")!;
    const h3 = el.querySelector("h3")!;
    expect(h1.nextElementSibling?.classList.contains("section-aid")).toBe(false);
    expect(h2.nextElementSibling?.classList.contains("section-aid")).toBe(true);
    expect(h2.nextElementSibling!.textContent).toContain("Aid for five six.");
    expect(h3.nextElementSibling?.classList.contains("section-aid")).toBe(true);
    expect(h3.nextElementSibling!.textContent).toContain("Aid for the appendix.");
    expect(el.querySelectorAll(".section-aid")).toHaveLength(2);
  });

  it("renders byte-identical HTML without section aids", () => {
    const plain = prepare().renderAll().map((p) => p.html);
    const again = prepare().renderAll().map((p) => p.html);
    const unmatched = prepare({ "42": "Matches nothing." }).renderAll().map((p) => p.html);
    expect(again).toEqual(plain);
    expect(unmatched).toEqual(plain);
    expect(plain.join("")).not.toContain("section-aid");
  });
});

// ---------------------------------------------------------------- pane preferences

describe("the pane's remembered choices", async () => {
  const prefs = await import("../src/reader/page/panePrefs");
  beforeEach(() => {
    localStorage.clear();
    document.documentElement.removeAttribute("data-tones");
  });

  it.each(["fresh", "previously disabled"])("shows topic colours on a %s entry", (entry) => {
    if (entry === "previously disabled") {
      localStorage.setItem("lx-reader-tones", "off");
      document.documentElement.setAttribute("data-tones", "off");
    }
    const tones = prefs.readTones();
    prefs.applyTones(tones);
    expect(tones).toBe(true);
    expect(localStorage.getItem("lx-reader-tones")).toBeNull();
    expect(document.documentElement.hasAttribute("data-tones")).toBe(false);
  });
});

// ---------------------------------------------------------------- mounting helpers

let container: HTMLDivElement;
let root: Root;
beforeEach(() => {
  (globalThis as { IS_REACT_ACT_ENVIRONMENT?: boolean }).IS_REACT_ACT_ENVIRONMENT = true;
  container = document.createElement("div");
  document.body.appendChild(container);
  root = createRoot(container);
});
afterEach(() => {
  act(() => root.unmount());
  container.remove();
});
const flush = async () => {
  for (let i = 0; i < 5; i++) await act(async () => await Promise.resolve());
};

// ---------------------------------------------------------------- subject band

describe("the subject band", async () => {
  const { SubjectBand } = await import("../src/reader/page/SubjectBand");
  const words = () => container.querySelector(".subject-band__words, .subject-band__state > .visually-hidden")!.textContent;
  const live = () => container.querySelector('[aria-live="polite"]')!.textContent;

  it("says each state in words", () => {
    const expected = { following: "Following the paper", preview: "Preview", words: "Selected words", paragraph: "Selected paragraph", declaration: "Selected declaration" } as const;
    for (const [state, text] of Object.entries(expected)) {
      act(() => root.render(<SubjectBand state={state as keyof typeof expected} place="§5.6" />));
      expect(words()).toBe(text);
      expect(container.querySelector(".subject-band")!.getAttribute("data-state")).toBe(state);
    }
  });

  it("keeps Auto and Manual as one switch", () => {
    const onResume = vi.fn();
    const onManual = vi.fn();
    const side = (name: string) => [...container.querySelectorAll<HTMLButtonElement>(".mode-switch__side")].find((b) => b.textContent === name)!;
    for (const state of ["following", "preview"] as const) {
      act(() => root.render(<SubjectBand state={state} place="§5.6" onResume={onResume} onManual={onManual} />));
      expect(side("Auto select").getAttribute("aria-pressed")).toBe("true");
      expect(side("Manual").getAttribute("aria-pressed")).toBe("false");
    }
    act(() => side("Manual").click());
    expect(onManual).toHaveBeenCalledTimes(1);
    act(() => root.render(<SubjectBand state="following" place="§5.6" />));
    expect(side("Manual").disabled).toBe(true);
    act(() => root.render(<SubjectBand state="words" place="§5.6" onResume={onResume} />));
    expect(side("Manual").getAttribute("aria-pressed")).toBe("true");
    expect(side("Auto select").title).toBe("Auto select: the pane follows the passage you are reading");
    expect(side("Manual").title).toBe("Manual: the pane stays on what you selected");
    act(() => side("Auto select").click());
    expect(onResume).toHaveBeenCalledTimes(1);
  });

  it("shows the selected location as text", () => {
    act(() => root.render(<SubjectBand state="words" place="§5.6" onResume={() => {}} />));
    expect(container.querySelector("button.subject-band__place")).toBeNull();
    expect(container.textContent).toContain("in §5.6");
  });

  it("announces a change of state, not the first state nor a new title within one state", () => {
    act(() => root.render(<SubjectBand state="following" title="One" />));
    expect(live()).toBe("");
    act(() => root.render(<SubjectBand state="following" title="Two" />));
    expect(live()).toBe("");
    act(() => root.render(<SubjectBand state="words" title="Theorem 1.1" place="§1" />));
    expect(live()).toBe("Selected words: Theorem 1.1");
    act(() => root.render(<SubjectBand state="words" title="Lemma 2.3" place="§2" />));
    expect(live()).toBe("Selected words: Theorem 1.1");
    act(() => root.render(<SubjectBand state="following" title="Lemma 2.3" />));
    expect(live()).toBe("Following the paper");
  });
});

// ---------------------------------------------------------------- phrase card

describe("the inspector's phrase card", async () => {
  const { NoteBody, PaperPassage, PhraseCard } = await import("../src/reader/page/PhraseCard");
  const row = (over: Partial<PhraseLean>): PhraseLean => ({ name: "Euler.first", module: "Euler", ...over }) as PhraseLean;
  const fidelityText = () => container.querySelector(".phrase-card__fidelity")!.textContent!;

  it("orders the quotation, the comparison, the reading note and the conventions", async () => {
    act(() => root.render(<PhraseCard row={row({ fidelity: "stronger", fidelity_note: "It drops a hypothesis." })} note="The Lean says $x = 1$." quote="the words <em>as set</em>" phrase="p1" names={["Euler.first"]} />));
    await flush();
    const card = container.querySelector(".phrase-card")!;
    const order = [...card.children].map((el) => el.className.split(" ")[0]);
    expect(order).toEqual(["phrase-card__quote", "phrase-card__compare", "phrase-card__note", "phrase-card__conventions"]);
    // Both conventions that bear on this card, in the glossary's order.
    expect([...card.querySelectorAll(".phrase-card__conventions summary")].map((s) => s.textContent)).toEqual(["Natural subtraction", "Real division"]);
  });

  it("shows the Lean comparison and reading notes ahead of the optional passage", () => {
    const quote = "Every smooth velocity field remains smooth <em>on the common interval</em>.";
    act(() => root.render(<>
      <PhraseCard inLean row={row({ fidelity: "stronger", fidelity_note: "Only on the common interval." })}
        quote={quote} note="The complete reading note."
        explanation={{ text: "The paper's argument.", grounded: false, open: "The endpoint remains open." }} />
      <PaperPassage quote={quote} collapsible />
    </>));
    const disclosure = container.querySelector<HTMLDetailsElement>(".phrase-card__passage")!;
    expect(disclosure.open).toBe(false);
    expect(disclosure.querySelector("summary")!.textContent).toBe("Full passage in the paper");
    expect(disclosure.previousElementSibling?.classList.contains("phrase-card")).toBe(true);
    expect(disclosure.querySelector("blockquote")!.innerHTML).toBe(quote);
    expect(container.querySelector(".phrase-card blockquote")).toBeNull();
    expect(container.querySelector(".phrase-card__fidelity")!.closest("details")).toBeNull();
    expect(fidelityText()).toContain("Only on the common interval.");
    expect(container.querySelector(".phrase-card__open")!.closest("details")).toBeNull();
    const notes = container.querySelector<HTMLDetailsElement>(".phrase-card__notes")!;
    expect(notes.open).toBe(true);
    expect(notes.textContent).toContain("The complete reading note.");
  });

  it("can start with the full reading note even when it has a summary", () => {
    act(() => root.render(<NoteBody text="The complete reading note." summary="Short version." initiallyOpen />));
    expect(container.querySelector("p")!.textContent).toContain("The complete reading note.");
    expect(container.querySelector("button")!.getAttribute("aria-expanded")).toBe("true");
    act(() => container.querySelector("button")!.click());
    expect(container.querySelector("p")!.textContent).toContain("Short version.");
  });

  it("keeps a verdict on part of a selected phrase attached to that part", () => {
    const quote = "Every maximal solution agrees on the common interval.";
    act(() => root.render(<PhraseCard inLean quote={quote} phrase="whole" note={undefined}
      merged={[{ id: "whole", quote }, { id: "part", quote: "on the common interval" }]}
      row={row({ assessments: [{ phrase: "part", fidelity: "weaker", fidelity_note: "Only for a shorter interval." }] })} />));
    expect(container.querySelector("blockquote")).toBeNull();
    expect(container.querySelector(".phrase-card__passage")).toBeNull();
    expect(container.querySelector(".phrase-card__notes")).toBeNull();
    expect(container.querySelector(".phrase-card__for")!.textContent).toBe("For “on the common interval”");
    expect(fidelityText()).toContain("Only for a shorter interval.");
  });

  it("leads with the selected assessment and names the equations behind each further qualification", () => {
    const merged = [{ id: "line", quote: "$$x=1\\tag{7.63}$$" }, { id: "whole", quote: "A rescaling and its bound." }];
    const assessments = [
      { phrase: "line", fidelity: "weaker" as const, fidelity_note: "The rescaling alone does not give equality." },
      { phrase: "whole", fidelity: "weaker" as const, fidelity_note: "Boundedness uses continuity and periodicity." },
    ];
    const bytes = new TextEncoder().encode(merged[1].quote).length;
    act(() => root.render(<PhraseCard inLean row={row({ assessments })} phrase="whole" merged={merged} quoteBytes={bytes} note={undefined} />));
    const details = container.querySelector<HTMLDetailsElement>(".phrase-card__comparisons")!;
    expect(details.open).toBe(false);
    expect(fidelityText()).toContain("Boundedness uses continuity and periodicity.");
    expect(details.textContent).toContain("Equation (7.63)");
    expect(details.textContent).toContain("The rescaling alone does not give equality.");
    expect(container.querySelectorAll(".phrase-card__who")).toHaveLength(1);
    expect(container.querySelector(".phrase-card__assessment")?.querySelector(".phrase-card__for")).toBeNull();
    act(() => root.render(<PhraseCard inLean row={row({ assessments })} phrase="whole" merged={merged} quoteBytes={bytes + 10} note={undefined} />));
    expect(container.querySelector(".phrase-card__assessment")?.querySelector(".phrase-card__for")?.textContent).toContain(merged[1].quote);
    act(() => root.render(<PhraseCard inLean row={row({ assessments: [assessments[0], { ...assessments[1], fidelity: "different" }] })}
      phrase="whole" merged={merged} note={undefined} />));
    expect(container.querySelector(".phrase-card__comparisons")).toBeNull();
    expect(container.querySelectorAll(".phrase-card__assessment")).toHaveLength(2);
    expect(container.querySelectorAll(".phrase-card__assessment [data-fidelity='weaker']")).toHaveLength(1);
    expect(container.querySelectorAll(".phrase-card__assessment [data-fidelity='different']")).toHaveLength(1);
  });

  it("shows a same verdict's note and says AI-assessed", () => {
    act(() => root.render(<PhraseCard row={row({ fidelity: "same", fidelity_note: "After reading $n$ as a natural number." })} note={undefined} />));
    expect(fidelityText()).toContain("Lean states the same as this phrase:");
    expect(fidelityText()).toContain("After reading");
    expect(container.querySelector(".phrase-card__fidelity .katex")).not.toBeNull();
    // The verdict says who assessed it; the block's label does not say it a second time.
    expect(fidelityText()).toContain("AI-assessed");
    expect(container.querySelector(".phrase-card__compare .phrase-card__label")!.textContent).toBe("Comparison with these words");
  });

  it("says when no comparison is recorded, and does not call it AI-assessed", () => {
    act(() => root.render(<PhraseCard row={row({})} note={undefined} />));
    expect(fidelityText()).toBe("Not assessed. No comparison of these words with this Lean is recorded.");
    expect(container.querySelector(".phrase-card__fidelity")!.getAttribute("data-fidelity")).toBe("unassessed");
    expect(container.textContent).not.toContain("AI-assessed");
    expect(container.textContent).not.toMatch(/same/i);
  });

  it("says a withheld comparison is withheld", () => {
    act(() => root.render(<PhraseCard row={row({ fidelity: "held" as never })} note={undefined} />));
    expect(container.querySelector(".phrase-card__fidelity")!.getAttribute("data-fidelity")).toBe("held");
    expect(fidelityText()).not.toMatch(/same|not assessed/i);
    expect(container.textContent).not.toContain("AI-assessed");
  });

  it("says what its verdict means on the verdict itself, with no list of the others", () => {
    act(() => root.render(<PhraseCard row={row({ fidelity: "weaker" })} note={undefined} />));
    expect(container.querySelector(".phrase-card__legend")).toBeNull();
    const verdict = [...container.querySelectorAll("strong")].find((el) => el.textContent === "Lean states less")!;
    expect(verdict.getAttribute("title")).toMatch(/more hypotheses, fewer conclusions or a looser bound/);
  });
});

// ---------------------------------------------------------------- conventions

describe("the conventions that bear on a card", async () => {
  const { cardKeys, cardTarget, conventionsFor } = await import("../src/reader/aids");
  const aids = { glossary: AIDS.glossary, showcase: [] };

  it("names a card by its phrase and each declaration, as a declaration, a result and bare", () => {
    expect(cardKeys("p1", ["A.b", "C.d"])).toEqual(["tie:p1", "p1", "declaration:A.b", "result:A.b", "A.b", "declaration:C.d", "result:C.d", "C.d"]);
    expect(cardKeys(null, ["A.b"])).toEqual(["declaration:A.b", "result:A.b", "A.b"]);
    expect(cardKeys(undefined, [])).toEqual([]);
    // Navier–Stokes names a showcase card by its bare phrase id; Euler by kind and id.
    expect(cardTarget("p::s1-theorem-premise")).toEqual({ kind: "bare", id: "p::s1-theorem-premise" });
    expect(cardTarget("result:TorusEuler.Paper.lemma_1_3")).toEqual({ kind: "result", id: "TorusEuler.Paper.lemma_1_3" });
  });

  it("matches by tie, declaration and result keys, in the glossary's order", () => {
    expect(conventionsFor(aids, ["tie:p1"]).map((c) => c.term)).toEqual(["Real division"]);
    expect(conventionsFor(aids, ["declaration:Euler.first"]).map((c) => c.term)).toEqual(["Natural subtraction"]);
    expect(conventionsFor(aids, ["result:Euler.second"]).map((c) => c.term)).toEqual(["Real division"]);
    expect(conventionsFor(aids, ["result:Euler.second", "declaration:Euler.first", "tie:other"]).map((c) => c.term)).toEqual(["Natural subtraction", "Unrelated", "Real division"]);
    expect(conventionsFor(aids, [])).toEqual([]);
    expect(conventionsFor(aids, ["tie:nothing"])).toEqual([]);
    expect(conventionsFor({ glossary: [], showcase: [] }, ["tie:p1"])).toEqual([]);
  });
});

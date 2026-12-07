// Adapted from the moving spotlight and live controls in Frontier Essay Reader's Tour.
import { useEffect, useLayoutEffect, useRef, useState } from "react";
import { createPortal } from "react-dom";

const STEPS = {
  sections: {
    title: "Find a section",
    targets: [".sections-toggle", ".reader-strip"],
    text: <>Open <strong>Sections</strong> to jump to a heading, or press <kbd className="kbd">/</kbd> to search.</>,
  },
  passages: {
    title: "Move through the paper",
    targets: [".right-sheet .subject-band", ".reader-strip__steps", ".reader-strip"],
    text: <>Use the arrows above the paper, or press <kbd className="kbd">←</kbd> or <kbd className="kbd">→</kbd>. Press <kbd className="kbd">Enter</kbd> to open the current passage.</>,
  },
  lean: {
    title: "Read the Lean source",
    targets: [".map-pane .lean-code", ".map-pane .lean-page"],
    text: <>Select a linked passage to see its Lean statement and proof. When there’s a reader annotation, it appears with the source.</>,
  },
  expansion: {
    title: "Open the longer annotation",
    targets: [".map-pane__expansion summary"],
    text: <>In the combined pane, <strong>Expanded annotation</strong> uses the graph’s space. Close it to bring the graph back.</>,
  },
  graph: {
    title: "Follow the proof graph",
    targets: [".map-pane__local-head", ".map-pane .fg__tools", ".map-pane__whole"],
    text: <>Select a card to open its step. <strong>Fit</strong> recentres the graph. Press <kbd className="kbd">g</kbd> to switch between Lean and Graph.</>,
  },
};
const EDGE = 12;

interface TourCapabilities {
  passages: boolean;
  lean: boolean;
  expansion: boolean;
  graph: boolean;
}

function visibleTarget(selectors: readonly string[]) {
  for (const selector of selectors) {
    for (const target of document.querySelectorAll<HTMLElement>(selector)) {
      if (target.getClientRects().length) return target;
    }
  }
  return null;
}

function shownBox(target: HTMLElement): DOMRect | null {
  const rect = target.getBoundingClientRect();
  const clip = target.closest(".lean-page__scroll")?.getBoundingClientRect();
  const top = Math.max(rect.top, clip?.top ?? 0, EDGE);
  const bottom = Math.min(rect.bottom, clip?.bottom ?? innerHeight, innerHeight - EDGE);
  const left = Math.max(rect.left, EDGE);
  const right = Math.min(rect.right, innerWidth - EDGE);
  return bottom > top && right > left ? new DOMRect(left, top, right - left, bottom - top) : null;
}

export function ReaderTour({ capabilities, onClose }: { capabilities: TourCapabilities; onClose(): void }) {
  const [index, setIndex] = useState(0);
  const [box, setBox] = useState<DOMRect | null>(null);
  const [travel, setTravel] = useState(false);
  const card = useRef<HTMLDivElement>(null);
  const forward = useRef<HTMLButtonElement>(null);
  const opener = useRef(document.activeElement as HTMLElement | null);
  const openedPane = useRef(false);
  const close = useRef(onClose);
  close.current = onClose;
  const keys: (keyof typeof STEPS)[] = [capabilities.passages ? "passages" : "sections"];
  if (capabilities.lean) keys.push("lean");
  if (capabilities.expansion) keys.push("expansion");
  if (capabilities.graph) keys.push("graph");
  const position = Math.min(index, keys.length - 1);
  const stepKey = keys[position];
  const step = STEPS[stepKey];

  useEffect(() => {
    const key = (event: KeyboardEvent) => {
      if (event.key !== "Escape" || document.querySelector("dialog[open]")) return;
      event.preventDefault();
      event.stopPropagation();
      close.current();
    };
    window.addEventListener("keydown", key, true);
    return () => {
      window.removeEventListener("keydown", key, true);
      if (openedPane.current) visibleTarget([".right-sheet .reader-pane-close", ".reader__map .reader-pane-close"])?.click();
      if (opener.current?.isConnected) opener.current.focus({ preventScroll: true });
    };
  }, []);

  useLayoutEffect(() => {
    setTravel(true);
    const landed = window.setTimeout(() => setTravel(false), 300);
    forward.current?.focus({ preventScroll: true });
    let target: HTMLElement | null = null;
    let demo = 0;
    let opened: HTMLDetailsElement | null = null;
    if ((stepKey === "lean" || stepKey === "graph") && !visibleTarget([".map-pane"])) {
      const show = visibleTarget([".reader-strip__map"]);
      if (show) {
        openedPane.current = true;
        show.click();
        forward.current?.focus({ preventScroll: true });
      }
    }

    const measure = () => {
      // Opening the phone's pane initially focuses its sheet. Keep the tour's controls in reach.
      if (document.activeElement?.matches(".right-sheet")) forward.current?.focus({ preventScroll: true });
      const next = visibleTarget(step.targets);
      if (next !== target) {
        target = next;
        window.clearTimeout(demo);
        if (target && !shownBox(target)) target.scrollIntoView({ block: "nearest", inline: "nearest" });
        if (stepKey === "expansion" && target) {
          demo = window.setTimeout(() => {
            const details = target?.closest("details");
            if (details && !details.open) {
              opened = details;
              target?.click();
            }
          }, 700);
        }
      }
      const rect = target ? shownBox(target) : null;
      setBox((old) => old?.x === rect?.x && old?.y === rect?.y && old?.width === rect?.width && old?.height === rect?.height ? old : rect);
    };
    measure();
    // The Lean and graph can arrive after the pane opens. Keep tracking through their first layout.
    const timer = window.setInterval(measure, 120);
    window.addEventListener("resize", measure);
    window.addEventListener("scroll", measure, true);
    return () => {
      window.clearInterval(timer);
      window.clearTimeout(landed);
      window.clearTimeout(demo);
      window.removeEventListener("resize", measure);
      window.removeEventListener("scroll", measure, true);
      if (opened?.open) opened.querySelector("summary")?.click();
    };
  }, [step, stepKey]);

  // Use the essay tour's adjacent placement, with a bottom card when the target is off screen.
  useLayoutEffect(() => {
    const node = card.current;
    if (!node) return;
    const place = () => {
      const width = node.offsetWidth;
      const height = node.offsetHeight;
      const maxX = Math.max(EDGE, innerWidth - width - EDGE);
      const maxY = Math.max(EDGE, innerHeight - height - EDGE);
      let left = maxX;
      let top = maxY;
      if (box) {
        const x = Math.min(maxX, Math.max(EDGE, box.left));
        const y = Math.min(maxY, Math.max(EDGE, box.top));
        const above = box.top - EDGE - height;
        if (box.left - EDGE - width >= EDGE) [left, top] = [box.left - EDGE - width, y];
        else if (box.right + EDGE <= maxX) [left, top] = [box.right + EDGE, y];
        else if ((stepKey === "expansion" || stepKey === "graph") && above >= EDGE) [left, top] = [x, above];
        else if (box.bottom + EDGE <= maxY) [left, top] = [x, box.bottom + EDGE];
        else if (above >= EDGE) [left, top] = [x, above];
        else if (box.top > innerHeight / 2) [left, top] = [x, EDGE];
      }
      node.style.left = left + "px";
      node.style.top = top + "px";
    };
    place();
    window.addEventListener("resize", place);
    return () => window.removeEventListener("resize", place);
  }, [box, stepKey]);

  return createPortal(
    <>
      <div className="reader-tour__ring" aria-hidden="true" hidden={!box} data-travel={travel || undefined}
        style={box ? { left: box.left - 4, top: box.top - 4, width: box.width + 8, height: box.height + 8 } : undefined} />
      <div ref={card} className="reader-tour" role="dialog" aria-modal="false" aria-label="Reader tour">
        <div key={stepKey} className="reader-tour__step" aria-live="polite">
          <div className="reader-tour__dots" role="img" aria-label={`Step ${position + 1} of ${keys.length}`}>
            {keys.map((key, i) => <span key={key} data-current={i === position || undefined} />)}
          </div>
          <h2>{step.title}</h2>
          <p>{step.text}</p>
        </div>
        <div className="reader-tour__actions">
          <button type="button" className="control control--plain reader-tour__skip" onClick={onClose}>Skip</button>
          {position > 0 && <button type="button" className="control" onClick={() => setIndex(position - 1)}>Back</button>}
          <button ref={forward} type="button" className="control reader-tour__next" onClick={() => position + 1 === keys.length ? onClose() : setIndex(position + 1)}>
            {position + 1 === keys.length ? "Done" : "Next"}
          </button>
        </div>
      </div>
    </>,
    document.body,
  );
}

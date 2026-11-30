import { describe, expect, it } from "vitest";
import { planOverview, sharedTitleSize, tileHeightFor } from "../src/map/canvas/overviewFill";
import { DENSE_TILE, resultKicker, type MeasuredTitle } from "../src/map/canvas/representation";

/** A title of words each `w` reference pixels wide (REF_PX = 100), joined by spaces 25 wide. */
const title = (...w: number[]): MeasuredTitle => ({ pieces: w.map((x, i) => ({ w: x, gap: i ? 25 : 0, text: "x" })), ellipsis: 80 });

describe("overview tiles sized to their canvas", () => {
  const span = { w0: 164, h0: 76, W0: 1317, H0: 966, slopeW: 7.3, rows: 10, sepX: 10 };
  const titles = [title(300, 250, 280), title(400), title(200, 300)];

  it("opens at the smallest scale that keeps the gaps readable, and fills the canvas's width", () => {
    const plan = planOverview(span, { width: 655, height: 641 }, titles, DENSE_TILE, 5, false);
    expect(plan.k).toBeGreaterThanOrEqual(0.5);
    expect(plan.k).toBeLessThan(0.6);
    // The tiles take the width the gaps leave: within a few pixels of the canvas.
    const lanes = span.W0 - span.slopeW * span.w0;
    expect(plan.k * (lanes + span.slopeW * plan.w)).toBeCloseTo(655, -1);
  });

  it("gives every title one size at which each fits whole", () => {
    const plan = planOverview(span, { width: 655, height: 641 }, titles, DENSE_TILE, 5, false);
    const line = plan.w * plan.k - 2 * DENSE_TILE.border - 2 * DENSE_TILE.padX - 5;
    expect(tileHeightFor(titles, plan.size, line, DENSE_TILE, 0)).toBeLessThanOrEqual(plan.h * plan.k + 0.5);
    expect(sharedTitleSize(titles, line, plan.h * plan.k - 12)).toBe(plan.size);
  });

  it("spends spare height on the row gaps once the titles fit", () => {
    const roomy = planOverview(span, { width: 655, height: 1200 }, titles, DENSE_TILE, 5, false);
    const tight = planOverview(span, { width: 655, height: 641 }, titles, DENSE_TILE, 5, false);
    expect(roomy.size).toBeGreaterThanOrEqual(tight.size);
    expect(roomy.gap).toBeGreaterThan(tight.gap);
  });

  it("shows printed names only while titles stay at a reading size beside them", () => {
    const roomy = planOverview(span, { width: 655, height: 1400 }, titles, DENSE_TILE, 5, true);
    const tight = planOverview(span, { width: 655, height: 500 }, titles, DENSE_TILE, 5, true);
    expect(roomy.kickers).toBe(true);
    expect(tight.kickers).toBe(false);
  });
});

describe("a result's printed name", () => {
  it("reads the kind and number at the start of a label", () => {
    expect(resultKicker("Theorem M.3 (lower bound over all fields)", "Lower bound over all fields")).toBe("Theorem M.3");
    expect(resultKicker("Lemma 2.3: Mild solutions are classical", "Mild solutions are classical")).toBe("Lemma 2.3");
    expect(resultKicker("Display (B.2) (weighted crossing inequality)", "Weighted crossing inequality")).toBe("Display (B.2)");
    expect(resultKicker("Lemma 1.3", "Order growth")).toBe("Lemma 1.3");
  });

  it("is left out when the label has no number or the title already starts with it", () => {
    expect(resultKicker("What crossing buys in the pricing argument", "Crossing inequality")).toBeUndefined();
    expect(resultKicker("Theorem 1.1", "Theorem 1.1 and its corollary")).toBeUndefined();
    expect(resultKicker(undefined, "Anything")).toBeUndefined();
  });
});

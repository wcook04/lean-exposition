import { describe, expect, it } from "vitest";
import { planOverview, sharedTitleSize, tileHeightFor } from "../src/map/canvas/overviewFill";
import { DENSE_TILE, resultKicker, type MeasuredTitle } from "../src/map/canvas/representation";

/** A title of words each `w` reference pixels wide (REF_PX = 100), joined by spaces 25 wide. */
const title = (...w: number[]): MeasuredTitle => ({ pieces: w.map((x, i) => ({ w: x, gap: i ? 25 : 0, text: "x" })), ellipsis: 80 });

describe("overview tiles sized to their canvas", () => {
  const long = [title(300, 250, 280), title(400), title(200, 300)];
  const short = [title(300), title(250)];
  const ranks = [
    { tiles: 1, titles: [title(300, 250)], kicker: true },
    { tiles: 7, titles: long, kicker: true },
    { tiles: 2, titles: short, kicker: false },
  ];
  const span = { w0: 164, h0: 76, rootH0: 106, W0: 1317, H0: 400, slopeW: 7.3, sepX: 10, ranks };
  const lines = (plan: ReturnType<typeof planOverview>, i: number) => plan.widths[i] * plan.k - 2 * DENSE_TILE.border - 2 * DENSE_TILE.padX - 5;

  it("opens at the smallest scale that keeps the gaps readable, and fills the canvas's width", () => {
    const plan = planOverview(span, { width: 655, height: 641 }, DENSE_TILE, 5);
    expect(plan.k).toBeGreaterThanOrEqual(0.5);
    expect(plan.k).toBeLessThanOrEqual(1);
    // The widest rank's tiles take the width the gaps leave: within a few pixels of the canvas.
    const lanes = span.W0 - span.slopeW * span.w0;
    expect(plan.k * (lanes + span.slopeW * plan.widths[1])).toBeCloseTo(655, -1);
  });

  it("makes each rank only as tall as its own titles need", () => {
    const plan = planOverview(span, { width: 655, height: 641 }, DENSE_TILE, 5);
    expect(new Set(plan.widths).size).toBe(1);
    expect(plan.heights[1]).toBeGreaterThan(plan.heights[2]);
  });

  it("gives every title one size at which each fits whole in its rank", () => {
    const plan = planOverview(span, { width: 655, height: 641 }, DENSE_TILE, 5);
    ranks.forEach((r, i) => {
      const reserve = plan.kickers && r.kicker ? 13.6 : 0;
      expect(tileHeightFor(r.titles, plan.size, lines(plan, i), DENSE_TILE, reserve)).toBeLessThanOrEqual(plan.heights[i] * plan.k + 0.5);
    });
    const pads = 2 * DENSE_TILE.border + DENSE_TILE.padTop + DENSE_TILE.padBottom;
    expect(sharedTitleSize(long, lines(plan, 1), plan.heights[1] * plan.k - pads - (plan.kickers ? 13.6 : 0))).toBeGreaterThanOrEqual(plan.size);
  });

  it("spends spare height on the gaps between ranks once the titles fit", () => {
    const roomy = planOverview(span, { width: 655, height: 1200 }, DENSE_TILE, 5);
    const tight = planOverview(span, { width: 655, height: 260 }, DENSE_TILE, 5);
    expect(roomy.size).toBeGreaterThanOrEqual(tight.size);
    expect(roomy.gap).toBeGreaterThan(tight.gap);
  });

  it("shows printed names only while titles stay at a reading size beside them", () => {
    expect(planOverview(span, { width: 655, height: 1400 }, DENSE_TILE, 5).kickers).toBe(true);
    expect(planOverview(span, { width: 655, height: 220 }, DENSE_TILE, 5).kickers).toBe(false);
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

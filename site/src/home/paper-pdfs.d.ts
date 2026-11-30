// The authored PDFs, served under pdf/ with page counts read at build time (vite.config.ts),
// and each one's first page as a picture while it matches the PDF (scripts/render-paper-pages.py).
declare module "virtual:paper-pdfs" {
  export interface FirstPage {
    /** Paths relative to the site's base, like `path`. */
    src: string;
    srcSet: string;
    width: number;
    height: number;
  }
  /** The SK site also ships its architectural companion; another instance has the three papers only. */
  export const PAPER_PDFS: Record<string, { path: string; pages: number; firstPage?: FirstPage }> & {
    architecture: { path: string; pages: number; firstPage?: FirstPage };
  };
}

// One line per record, from the authored alignment, built into the bundle (vite.config.ts).
declare module "virtual:record-index" {
  export interface RecordLine {
    /** Two to five plain words for a tile. */
    short: string;
    /** An authored argument-card title keyed by the graph's original record ID. */
    graphTitle?: string;
    /** Canonical passage and Lean declarations from the paper's numbered-result table. */
    result?: { tie?: string; lean?: string[] };
    /** How many Lean declarations are linked to the record. */
    lean: number;
    /** How those declarations relate to the record: "states", "part" and so on, each once. */
    relations: string[];
    /** The strongest thing each paper does with the record: "statement", "mention" and so on. */
    levels: Partial<Record<"long" | "short" | "expository", string>>;
  }
  export const RECORD_INDEX: Record<string, RecordLine | string | undefined>;
}

// What the site states about itself, read at build time (siteFacts.ts).
declare module "virtual:paper-figure-sizes" {
  /** "<stage>/<file>" to the image's width and height, for the figures a paper ships as files. */
  export const FIGURE_SIZES: Record<string, [number, number]>;
}

declare module "virtual:site-facts" {
  export const SITE_FACTS: import("./siteFacts").SiteFacts;
}

// The first screen's HTML, typeset at build time.
declare module "virtual:front-hero" {
  export const HERO_HTML: string;
}

declare module "virtual:paper-references/*" {
  const table: unknown;
  export default table;
}

// The What ran page's table of runs, read at build time from the graph's evidence records and their receipts (checks/runLedger.ts).
declare module "virtual:run-ledger" {
  export const RUN_LEDGER: import("../checks/runLedger").RunLedger;
}

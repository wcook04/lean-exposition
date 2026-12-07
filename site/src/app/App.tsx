import { lazy, Suspense, useEffect, useState } from "react";
import { PageGuard } from "./PageGuard";
import { ReaderSkeleton } from "../reader/skeletonView";
import { lazyCode } from "./code";
import { describeError, EditionProvider, useEdition, useEditionChanged, useEditionRetry } from "./data";
import { routeHref, useLinkInterception, useRoute, type Route } from "./router";
import { TopBar } from "./TopBar";
import { PageTitle } from "./PageTitle";
import { EDITION_PREFIX, linkedEdition, sameEdition } from "./cite";

import { FrontHero } from "../home/FrontHero";
import { PAGES, usePrefetchOnIntent } from "./prefetch";
import { useKeptPlace } from "./restore";
import { AddressNotice } from "./AddressNotice";
import { mainGoalOf } from "./mainGoal";
import type { ReaderHelp } from "../reader/ReaderPage";

const FrontPage = lazyCode(PAGES.home, (m) => m.FrontPage);
const MapPage = lazyCode(PAGES.map, (m) => m.MapPage);
const ReaderPage = lazyCode(PAGES.read, (m) => m.ReaderPage);
const ChecksPage = lazyCode(PAGES.checks, (m) => m.ChecksPage);
const ComparePage = lazyCode(PAGES.compare, (m) => m.ComparePage);
const LeanPage = lazyCode(PAGES.lean, (m) => m.LeanPage);
const AboutPage = lazyCode(PAGES.about, (m) => m.AboutPage);
const SearchPage = lazyCode(PAGES.search, (m) => m.SearchPage);
const SearchPalette = lazy(() => import("../search/SearchPalette").then((m) => ({ default: m.SearchPalette })));
const KeysHelp = lazy(() => import("./KeysHelp").then((m) => ({ default: m.KeysHelp })));

export function App() {
  useLinkInterception();
  usePrefetchOnIntent();
  const route = useRoute();
  const [searching, setSearching] = useState(false);
  const [helping, setHelping] = useState(false);
  const readerTour = route.view === "read";
  const helpPage = route.view === "read" ? `read:${route.stage}` : route.view;
  useKeptPlace(route.view);

  useEffect(() => setHelping(false), [helpPage]);

  useEffect(() => {
    const onKey = (event: KeyboardEvent) => {
      const target = event.target as HTMLElement | null;
      const typing = target && (target.isContentEditable || /^(INPUT|TEXTAREA|SELECT)$/.test(target.tagName));
      if (typing || event.defaultPrevented || event.isComposing || document.querySelector("dialog[open]")) return;
      if (event.key === "/" || ((event.metaKey || event.ctrlKey) && event.key.toLowerCase() === "k")) {
        event.preventDefault();
        setSearching(true);
      } else if (event.key === "?" && !event.metaKey && !event.ctrlKey && !event.altKey) {
        event.preventDefault();
        setHelping(true);
      } else if (event.key === "[" && !event.metaKey && !event.ctrlKey && !event.altKey) {
        // A page that steps through something with [ and ] keeps the key.
        if (document.querySelector("[data-keeps-brackets]")) return;
        // Beside Alt-Left, which is the browser's own. The control's name says where it goes.
        event.preventDefault();
        document.querySelector<HTMLElement>(".back-control")?.click();
      }
    };
    window.addEventListener("keydown", onKey);
    return () => window.removeEventListener("keydown", onKey);
  }, []);

  useEffect(() => {
    document.documentElement.dataset.view = route.view;
  }, [route.view]);

  return (
    <div className="app" data-view={route.view}>
      <EditionProvider
        paperFirst={route.view === "read" ? route.stage : null}
        fallback={(state, retry) => (
          <>
            <TopBar route={route} onSearch={() => setSearching(true)} />
            <main id="main" className="app__main" tabIndex={-1}>
              <BootScreen state={state} retry={retry} view={route.view} />
            </main>
          </>
        )}
      >
        <TopBar route={route} onSearch={() => setSearching(true)} />
        <PageTitle route={route} />
        <EditionBanner />
        <LinkedEditionNotice />
        <AddressNotice route={route} />
        <main id="main" className="app__main" tabIndex={-1}>
          <Suspense fallback={route.view === "home" ? <FrontHero /> : <Skeleton view={route.view} />}>
            <PageGuard view={route.view}>
              <Page route={route} onSearch={() => setSearching(true)} readerHelp={readerTour ? { open: helping, onOpen: () => setHelping(true), onClose: () => setHelping(false) } : undefined} />
            </PageGuard>
          </Suspense>
        </main>
        {searching && (
          <Suspense fallback={null}>
            <SearchPalette onClose={() => setSearching(false)} />
          </Suspense>
        )}
        {helping && !readerTour && (
          <Suspense fallback={null}>
            <KeysHelp onClose={() => setHelping(false)} />
          </Suspense>
        )}
      </EditionProvider>
    </div>
  );
}

function Page({ route, onSearch, readerHelp }: { route: Route; onSearch(): void; readerHelp?: ReaderHelp }) {
  switch (route.view) {
    case "home":
      return <FrontPage />;
    case "map":
      return <MapGate route={route} />;
    case "read":
      return <ReaderPage route={route} help={readerHelp} />;
    case "checks":
      return <ChecksPage route={route} />;
    case "compare":
      return <ComparePage route={route} />;
    case "lean":
      return <LeanPage route={route} />;
    case "about":
      return <AboutPage route={route} />;
    case "search":
      return <SearchPage route={route} />;
    case "missing":
      return (
        <div className="page-message">
          <h1>No page at this address</h1>
          <p>
            This site has no page at <code translate="no">{route.path}</code>. These are the pages it has:
          </p>
          <ul className="page-message__routes">
            <li>
              <a href={routeHref({ view: "read", stage: "short" })}>The short paper</a> <span>the theorem and its proof</span>
            </li>
            <li>
              <a href={routeHref({ view: "read", stage: "expository" })}>The exposition</a> <span>the ideas, with worked examples</span>
            </li>
            <li>
              <a href={routeHref({ view: "read", stage: "long" })}>The long record</a> <span>each step, with its source</span>
            </li>
            <li>
              <a href={routeHref({ view: "map" })}>The argument map</a> <span>the proof as a drawing, from the theorem down</span>
            </li>
            <li>
              <a href={routeHref({ view: "compare" })}>Compare</a> <span>each step’s statements side by side</span>
            </li>
            <li>
              <a href={routeHref({ view: "home" })}>The front page</a>
            </li>
          </ul>
          <p>
            <button type="button" className="control" onClick={onSearch}>
              Search for a result, a section or a passage
            </button>
          </p>
        </div>
      );
  }
}

function EditionBanner() {
  const changed = useEditionChanged();
  if (!changed) return null;
  return (
    <div className="edition-banner" role="alert">
      <span>
        The server has started serving a different edition, that is, a different fixed set of steps and papers. This page still has the earlier edition.
      </span>
      <button type="button" className="control" onClick={() => window.location.reload()}>
        Reload to read the new edition
      </button>
    </div>
  );
}

/**
 * The map draws theorem applications from the stored edges, so it waits for
 * them (and for the warrants) rather than re-laying itself out when they
 * arrive. Until then it shows the goal plate it is about to draw.
 */
function MapGate({ route }: { route: Extract<Route, { view: "map" }> }) {
  const edition = useEdition();
  const retry = useEditionRetry();
  if (edition.context === "ready") return <MapPage route={route} />;
  if (edition.context === "error") {
    const { title, detail } = describeError(edition.contextError);
    return (
      <div className="boot boot--error" role="alert">
        <h1>The links between steps could not be loaded</h1>
        <p>
          {title}. {detail}
        </p>
        <button type="button" className="control" onClick={retry}>
          Try again
        </button>
      </div>
    );
  }
  const long = edition.overview.papers.find((p) => p.stage === "long");
  const goal = mainGoalOf(long?.paper_scope.selected_goal_ids, edition.graph.goals, (g) => edition.graph.nodes.has(g));
  return <Skeleton view="map" title={goal ? edition.graph.nodes.get(goal)!.label : undefined} />;
}

/**
 * A still outline of the page that is about to appear: the goal plate for
 * the map, a reading column for an account. It does not animate (nothing on
 * the site loops); the words for assistive technology say what is happening.
 */
function Skeleton({ view, title }: { view: Route["view"]; title?: string }) {
  if (view === "read") return <ReaderSkeleton />;
  return (
    <div className={`skeleton${view === "map" ? " skeleton--plate" : ""}`} aria-busy="true">
      <p className="visually-hidden" role="status">
        {view === "map" ? "Loading the argument map…" : "Loading the steps…"}
      </p>
      <span className="skeleton__bar skeleton__bar--caps" />
      {title ? <p className="skeleton__title">{title}</p> : <span className="skeleton__bar skeleton__bar--title" />}
      <span className="skeleton__bar skeleton__bar--line" style={{ width: "92%" }} />
      <span className="skeleton__bar skeleton__bar--line" style={{ width: "86%" }} />
      <span className="skeleton__bar skeleton__bar--line" style={{ width: "54%" }} />
      <span className="skeleton__actions">
        <span className="skeleton__bar skeleton__bar--button" />
        <span className="skeleton__bar skeleton__bar--button" />
      </span>
    </div>
  );
}

/**
 * A link copied with "Copy link to this edition" names its edition. When the
 * server now serves another one, say so before anything is read as cited.
 */
function LinkedEditionNotice() {
  const { snapshot } = useEdition();
  const [linked] = useState(() => linkedEdition());
  const [dismissed, setDismissed] = useState(false);
  if (!linked || dismissed || sameEdition(linked, snapshot)) return null;
  return (
    <div className="edition-banner" role="alert">
      <span>
        The link you followed was copied from edition <code translate="no">{linked.slice(0, EDITION_PREFIX)}</code> of the
        steps and papers. The server is serving edition{" "}
        <code translate="no">{snapshot.manifest_sha256.slice(0, EDITION_PREFIX)}</code>, so this page has that edition, not the one the link was copied from.
      </span>
      <button type="button" className="control" onClick={() => setDismissed(true)}>
        Close this notice
      </button>
    </div>
  );
}

function BootScreen({ state, retry, view }: { state: { status: string; error?: unknown }; retry: () => void; view: Route["view"] }) {
  // The front page's first screen needs no data: it stays exactly as the HTML drew it.
  if (state.status === "loading") return view === "home" ? <FrontHero /> : <Skeleton view={view} />;
  const { title, detail } = describeError(state.error);
  return (
    <div className="boot boot--error" role="alert">
      <h1>{title}</h1>
      <p>{detail}</p>
      <button type="button" className="control" onClick={retry}>
        Try again
      </button>
    </div>
  );
}

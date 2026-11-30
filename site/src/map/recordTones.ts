// The topic colour of each record on the argument map, as the reader colours its phrases: the
// colours of one account (the lens if one is chosen, else the first account whose phrases carry
// topics), with that account's colour variables installed while the map is shown.

import { useEffect, useMemo, useState } from "react";
import type { Stage } from "../api/types";
import type { TieIndex } from "../api/lean";
import type { ArgGraph } from "../model/graph";
import { STAGE_ORDER } from "../app/papers";
import { loadTies, tieModel } from "../reader/ties";
import { paperPlaces, type PaperPlaces } from "../reader/page/focusModel";
import { useTopicColours } from "../reader/topicColours";
import { recordTopicLookups } from "./topicTone";

interface Tones { index: TieIndex; places: PaperPlaces }

const cache = new Map<string, Promise<Tones | null>>();

function tonesFor(stage: Stage): Promise<Tones | null> {
  let p = cache.get(stage);
  if (!p) {
    p = loadTies(stage).then((index) => {
      if (!index?.topics?.length) return null;
      return { index, places: paperPlaces(tieModel(index)) };
    });
    cache.set(stage, p);
  }
  return p;
}

type Lookup = ((id: string) => string | undefined) | undefined;

/** A record's topic colour (`var(--tone-N)`) and topic name; undefined until loaded. */
export function useRecordTones(graph: ArgGraph, lens: Stage | undefined): { toneOf: Lookup; topicOf: Lookup } {
  const [tones, setTones] = useState<Tones | null>(null);
  useEffect(() => {
    let live = true;
    (async () => {
      for (const stage of lens ? [lens] : STAGE_ORDER) {
        const t = await tonesFor(stage).catch(() => null);
        if (t) {
          if (live) setTones(t);
          return;
        }
      }
      if (live) setTones(null);
    })();
    return () => {
      live = false;
    };
  }, [lens]);
  useTopicColours(tones?.index.topics);
  return useMemo(() => tones ? recordTopicLookups(graph, tones.index, tones.places) : { toneOf: undefined, topicOf: undefined }, [graph, tones]);
}

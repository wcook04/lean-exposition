import type { TieIndex } from "../api/lean";
import { recordLine } from "../compare/useAlignment";
import type { ArgGraph } from "../model/graph";
import type { PaperPlaces } from "../reader/page/focusModel";

/** The topic number in a tone written as `var(--tone-N)`, for the reader's topic key (data-topic-tone). */
export function toneNumber(tone: string | undefined | null): string | undefined {
  return tone ? /--tone-([^)\s]+)/.exec(tone)?.[1] : undefined;
}

/** Exact declarations from the numbered result, or the declarations linked by the graph. */
export function cardLeanNames(graph: ArgGraph, id: string): readonly string[] {
  const name = graph.nodes.get(id)?.declaration;
  if (name) return [name];
  const canonical = recordLine(id)?.result?.lean;
  if (canonical?.length) return canonical;
  const names = new Set<string>();
  for (const edge of graph.out.get(id) ?? []) {
    if (edge.kind !== "formalizes") continue;
    const declaration = graph.nodes.get(edge.to)?.declaration;
    if (declaration) names.add(declaration);
  }
  return [...names];
}

export function recordTopicLookups(graph: ArgGraph, index: TieIndex, places: PaperPlaces) {
  const names = new Map(index.topics?.map(({ id, name }) => [id, name]));
  const byPhrase = new Map(index.ties.filter((tie) => tie.phrase).map((tie) => [tie.phrase, tie]));
  const cache = new Map<string, { tone?: string; topic?: string }>();
  const get = (id: string) => {
    const cached = cache.get(id);
    if (cached) return cached;
    const phrase = byPhrase.get(recordLine(id)?.result?.tie);
    let tone = places.recordTone.get(id);
    let topic = places.recordTopic.get(id);
    if (phrase?.tone !== undefined && phrase.topic) {
      tone = `var(--tone-${phrase.tone})`;
      topic = names.get(phrase.topic);
    }
    // In a companion edition the same result can be tied only by its declaration name.
    if (!tone) {
      const declaration = cardLeanNames(graph, id).find((name) => places.declTone.has(name));
      if (declaration) {
        tone = places.declTone.get(declaration);
        topic = places.declTopic.get(declaration);
      }
    }
    const result = { tone, topic };
    cache.set(id, result);
    return result;
  };
  return { toneOf: (id: string) => get(id).tone, topicOf: (id: string) => get(id).topic };
}

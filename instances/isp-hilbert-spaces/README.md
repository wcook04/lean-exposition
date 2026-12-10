# A counterexample to the invariant subspace problem on ℓ²

Claude (Anthropic) wrote the paper and formal proof. Terence Tao’s live reading informs the order of the guide and several of its examples. The Library’s draft notes also cover the multiplier proof, the Reach and Split estimates, the Lean construction, and related literature. [Original paper](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.pdf) · [Terence Tao’s walkthrough](https://www.youtube.com/watch?v=uMrZxpr8gWE)

| Source | Use |
| --- | --- |
| [Paper](papers/short/paper.md) and [original PDF](papers/short/paper.pdf) | The original paper in the shared reader’s two reading formats. The Markdown preserves the text, theorem and equation numbers, and bibliography of the [pinned TeX](upstream/paper.tex). Both the paper and the passage notes use the Euler and Navier–Stokes reader’s KaTeX renderer. |
| [Passage ties](alignment/phrases-short.json) and [annotations](annotations/short.json) | Exact spans, AI-assessed statement comparisons, and worked examples. Edit notes by phrase ID and declaration name, as in the [Library’s annotation contract](../../docs/library-architecture.md#passage-annotations). |
| [Reviewed annotation details](authored/annotation-details-short.json) | Expanded calculations, sentence-level evidence, reading questions, and source links from the twelve research returns. The static tie export carries the expansions and source links. |
| [Tao’s reading](authored/tao-reading.json) | Timestamp windows keyed to paper phrases and Lean declarations, with summaries checked against retained automatic captions and observations from sampled frames. The evidence lives in the private YouTube annex. The reader’s source links open the original recording. |
| [Context notes](authored/context-short.json) | Source-linked notes on the formal checks and related work for further annotation. |
| [Proof route](generated/route.json), [section aids](generated/section-aids.json), and [glossary](generated/glossary.json) | Reading aids for the existing Euler and Navier–Stokes reader engine. |
| [Evidence graph](evidence-graph.json) and [source lock](upstream/source-lock.json) | Pinned sources, mathematical dependencies, and proof-check status. |

Select a marked passage to read its short annotation. Open **Expanded annotation**
for the worked calculation and use the timestamp links to jump to Tao’s
walkthrough.

Anthropic, PBC holds the 2026 copyright. The paper and Lean files are Apache-2.0. The upstream [LICENSE](upstream/LICENSE) and [NOTICE](upstream/NOTICE) accompany the copies. Anthropic’s CI checked Lean, Comparator, and nanoda at the pinned revision. The Library reviewed the returned annotations against the pinned manuscript and Lean declarations, with separate checks of the illustrative calculations. Tao receives credit beside the reading moves drawn from his walkthrough. The broader passage-to-Lean mappings retain their recorded review states. [Upstream CI](https://github.com/anthropics/formal-math/actions/runs/46938503872/job/143666838606) · [Formalization differences](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/DEVIATIONS.md)

## Validate the reader data

Run these commands from the repository root with the [installed CLI](../../CONTRIBUTING.md#setup). The export can be inspected as JSON before building the shared reader.

```sh
paper=instances/isp-hilbert-spaces
out=$(mktemp -d)
lean-exposition validate "$paper/evidence-graph.json"
lean-exposition check-alignment "$paper/alignment" \
  --lean-tree "$paper/upstream/lean" --graph "$paper/evidence-graph.json" \
  --paper long "$paper/papers/long/absent.md" \
  --paper short "$paper/papers/short/paper.md" \
  --paper expository "$paper/papers/expository/absent.md"
lean-exposition assemble "$paper/evidence-graph.json" \
  --long "$paper/papers/long/absent.md" "$paper/papers/long/absent.json" \
  --short "$paper/papers/short/paper.md" "$paper/papers/short/correspondence.json" \
  --expository "$paper/papers/expository/absent.md" "$paper/papers/expository/absent.json" \
  --out "$out/bundle"
python site/scripts/export-static.py "$out/bundle" --lean-tree "$paper/upstream/lean" \
  --alignment "$paper/alignment" --out "$out/edition" --oracle "$out/oracle"
python scripts/apply_passage_annotations.py "$paper" "$out/edition" --complete --write
python scripts/pdf_marks.py "$paper/papers/short/paper.pdf" "$paper/papers/short/paper.md" \
  "$out/edition/ties/short.json" "$out/pdf-marks.json"
```

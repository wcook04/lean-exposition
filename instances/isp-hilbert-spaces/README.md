# A counterexample to the invariant subspace problem on ℓ²

Claude (Anthropic) wrote the paper and formal proof. Terence Tao’s live reading informs the order of the guide and several of its examples. The Library’s draft notes also cover the multiplier proof, the Reach and Split estimates, the Lean construction, and related literature. [Original paper](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.pdf) · [Terence Tao’s walkthrough](https://www.youtube.com/watch?v=uMrZxpr8gWE)

| Source | Use |
| --- | --- |
| [Paper](papers/short/paper.md) and [original PDF](papers/short/paper.pdf) | The numbered paper in the shared reader’s two reading formats. The Markdown is a formatting conversion from the [pinned TeX](upstream/paper.tex). |
| [Passage ties](alignment/phrases-short.json) and [annotations](annotations/short.json) | Exact spans and their Lean declarations. Edit notes by phrase ID and declaration name, as in the [Library’s annotation contract](../../docs/library-architecture.md#passage-annotations). |
| [Tao’s reading](authored/tao-reading.json) | Timestamp windows, paper locations, and observations from sampled frames in the private YouTube annex. Play the original at the cited timestamps. |
| [Context notes](authored/context-short.json) | Source-linked notes on the formal checks and related work for further annotation. |
| [Proof route](generated/route.json) and [glossary](generated/glossary.json) | Reading aids for the existing Euler and Navier–Stokes reader engine. |
| [Evidence graph](evidence-graph.json) and [source lock](upstream/source-lock.json) | Pinned sources, mathematical dependencies, and proof-check status. |

The paper and Lean files are Apache-2.0. The upstream [LICENSE](upstream/LICENSE) and [NOTICE](upstream/NOTICE) accompany the copies. Anthropic’s CI checked Lean, Comparator, and nanoda at the pinned revision. The Library’s text-to-Lean mappings and explanatory notes remain an AI-assisted draft awaiting mathematical review. [Upstream CI](https://github.com/anthropics/formal-math/actions/runs/46938503872/job/143666838606) · [Formalization differences](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/DEVIATIONS.md)

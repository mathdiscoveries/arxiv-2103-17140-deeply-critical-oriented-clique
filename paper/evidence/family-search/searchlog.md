# Search log

Claim: For every k >= 1 the right Cayley digraph Cay(Dic_{2k+1}, {r, r^2, ..., r^k, s}) of the dicyclic group of order 8k+4 is a deeply critical oriented clique; in particular an even-order (order 12) deeply critical oriented clique exists, refuting Conjecture 4 of Duffy, Pavan, Sandeep and Sen (arXiv:2103.17140).

## Searches

| time_utc | engine | query | total | returned | out |
|---|---|---|---|---|---|
| 2026-12-15T05:33:26Z | scholar | "oriented clique" dicyclic Cayley digraph |  | 3 | records/20261215T053325Z-scholar-oriented-clique-dicyclic-cayley-digraph.json |
| 2026-12-15T05:33:35Z | scholar | "deeply critical" oriented Cayley "even order" |  | 0 | records/20261215T053335Z-scholar-deeply-critical-oriented-cayley-even-ord.json |
| 2026-12-15T05:33:39Z | scholar | "Conjecture 4" "deeply critical oriented cliques" |  | 0 | records/20261215T053338Z-scholar-conjecture-4-deeply-critical-oriented-cl.json |
| 2026-12-15T05:33:42Z | core | abstract:(dicyclic AND oriented AND clique) | 0 | 0 | records/20261215T053342Z-core-abstract-dicyclic-and-oriented-and-cliqu.json |
| 2026-12-15T05:33:50Z | core | abstract:(deeply AND critical AND oriented AND Cayley) | 0 | 0 | records/20261215T053350Z-core-abstract-deeply-and-critical-and-oriente.json |
| 2026-12-15T05:34:04Z | arxiv | all:dicyclic AND all:oriented AND all:clique | 0 | 0 | records/20261215T053404Z-arxiv-all-dicyclic-and-all-oriented-and-all-cl.json |
| 2026-12-15T05:34:05Z | arxiv | abs:"deeply critical" AND abs:Cayley | 0 | 0 | records/20261215T053405Z-arxiv-abs-deeply-critical-and-abs-cayley.json |
| 2026-12-15T05:34:11Z | arxiv | abs:"oriented clique" AND abs:"Cayley" | 0 | 0 | records/20261215T053411Z-arxiv-abs-oriented-clique-and-abs-cayley.json |
| 2026-12-15T05:34:18Z | arxiv | abs:"oriented chromatic number" AND abs:dicyclic | 0 | 0 | records/20261215T053418Z-arxiv-abs-oriented-chromatic-number-and-abs-di.json |
| 2026-12-15T05:34:24Z | hexagon | deeply critical oriented clique | 0 | 0 | records/20261215T053424Z-hexagon-deeply-critical-oriented-clique.json |
| 2026-12-15T05:34:25Z | hexagon | dicyclic oriented clique | 0 | 0 | records/20261215T053425Z-hexagon-dicyclic-oriented-clique.json |
| 2026-12-15T05:34:36Z | zbmath | dicyclic oriented clique |  | 0 | error: HTTP 404: {'result': None, 'status': {'execution': 'Entry not found!...', 'execution_bool': False, 'internal_code': 'successful access. No results found.', 'last_id': None, 'nr_total_results': None, 'nr_request |
| 2026-12-15T05:34:37Z | zbmath | deeply critical oriented Cayley |  | 0 | error: HTTP 404: {'result': None, 'status': {'execution': 'Entry not found!...', 'execution_bool': False, 'internal_code': 'successful access. No results found.', 'last_id': None, 'nr_total_results': None, 'nr_request |
| 2026-12-15T05:34:39Z | oeis | deeply critical oriented | 0 | 0 | records/20261215T053439Z-oeis-deeply-critical-oriented.json |
| 2026-12-15T05:34:40Z | openalex | deeply critical oriented clique even order |  | 0 | error: api.openalex.org stopped until 2026-12-16T00:00:00Z: HTTP 429, Retry-After: 78965; nothing sent |
| 2026-12-15T05:34:41Z | s2 | deeply critical oriented clique dicyclic |  | 0 | error: api.semanticscholar.org stopped until 2026-12-15T07:57:55Z: HTTP 429 stating no period: 15917 s (strike 8); nothing sent |
| 2026-12-15T05:34:43Z | s2 | cites:arXiv:2103.17140 |  | 0 | error: api.semanticscholar.org stopped until 2026-12-15T07:57:55Z: HTTP 429 stating no period: 15917 s (strike 8); nothing sent |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | scholar | doi:10.1007/s00026-025-00758-x | Connected Components and Non-bipartiteness of Generalized Paley Graphs (Podesta, Videla 2025) | irrelevant | snippet: "we consider the class of Cayley graphs known as generalized Paley graphs ... We first give the connected components" (undirected Paley-type Cayley graphs; no orientation or oriented colouring) |
| C2 | scholar | https://tesidottorato.depositolegale.it/handle/20.500.14242/312140 | Geometries associated with Von Dick Groups (Stypa 2015, thesis) | irrelevant | snippet: "goes under the name of Cayley graph ... the cyclic group of order n has the presentation" (group geometry thesis; no oriented colouring) |
| C3 | scholar | https://summit.sfu.ca/item/39421 | Colouring oriented graphs on surfaces (Clow 2024, SFU thesis) | relative | snippet only, full text not read: "graph with directed diameter 2 is an oriented clique. Furthermore it is not hard to verify that every oriented clique" (oriented cliques on surfaces; snippet shows no dicyclic family or deeply critical even order) |

## Unavailable

- OpenAlex: api.openalex.org stopped until 2026-12-16T00:00:00Z after HTTP 429; nothing sent.
- Semantic Scholar (keyword query and the arXiv:2103.17140 citing-works query): api.semanticscholar.org stopped until 2026-12-15T07:57:55Z after HTTP 429; nothing sent.
- zbMATH: both queries answered HTTP 404 with "successful access. No results found." The tool logs this as an error, so it is listed here rather than as a zero-hit search.

## Not searched

- dblp (no engine in this tool).
- Paywalled full text of Journal of Graph Theory, Journal of Combinatorial Theory Series B and EuroComb proceedings (only abstracts and indexes reached through Scholar and CORE).
- Full text of candidate C3 (Clow 2024 thesis); only the Scholar snippet was read.
- Works citing arXiv:2103.17140 (Semantic Scholar refused; OpenAlex refused).

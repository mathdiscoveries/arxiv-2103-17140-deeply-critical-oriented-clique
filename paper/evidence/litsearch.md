# Search log

Claim: Refutation of Duffy-Pavan-Sandeep-Sen Conjecture 4 (arXiv:2103.17140 / JGT 2023): existence of a deeply critical oriented clique of even order 12 (dc12 = Cay(Dic_3, {r, s})).

## Searches

| time_utc | engine | query | total | returned | out |
|---|---|---|---|---|---|
| 2026-12-14T15:38:11Z | zbmath | deeply critical oriented | 7 | 7 | records/20261214T153811Z-zbmath-deeply-critical-oriented.json |
| 2026-12-14T15:38:13Z | arxiv | deeply critical oriented | 17 | 10 | records/20261214T153813Z-arxiv-deeply-critical-oriented.json |
| 2026-12-14T15:39:19Z | hexagon | deeply critical oriented cliques | 0 | 0 | records/20261214T153919Z-hexagon-deeply-critical-oriented-cliques.json |
| 2026-12-14T15:39:21Z | oeis | deeply critical oriented | 0 | 0 | records/20261214T153921Z-oeis-deeply-critical-oriented.json |
| 2026-12-14T15:39:24Z | zbmath | Duffy Sen deeply critical | 1 | 1 | records/20261214T153924Z-zbmath-duffy-sen-deeply-critical.json |
| 2026-12-14T15:41:29Z | scholar | "deeply critical" "oriented cliques" |  | 8 | records/20261214T154128Z-scholar-deeply-critical-oriented-cliques.json |
| 2026-12-14T15:41:32Z | scholar | "On deeply critical oriented cliques" Duffy Sen |  | 1 | records/20261214T154132Z-scholar-on-deeply-critical-oriented-cliques-duff.json |
| 2026-12-14T15:41:35Z | scholar | "deeply critical oriented" "even" OR "12" |  | 10 | records/20261214T154135Z-scholar-deeply-critical-oriented-even-or-12.json |
| 2026-12-14T15:41:38Z | core | abstract:(deeply AND critical) abstract:(oriented) | 899 | 10 | records/20261214T154138Z-core-deeply-critical-oriented.json |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | arxiv | arXiv:2103.17140v1 | On Deeply Critical Oriented Cliques (EuroComb 2021 / arXiv) | same-rule | Primary source preprint stating Conjecture 4 (no even-order deeply critical oriented clique) and proving odd n >= 5, n != 7 and no even-order circulants. |
| C2 | zbmath | Zbl 1522.05111 / DOI:10.1002/jgt.22953 | On deeply critical oriented cliques (Journal of Graph Theory 104(1), 150-159, 2023) | same-rule | Published journal version of arXiv:2103.17140; Scholar abstract and rbsandeep/dcoc confirm identical results (odd n >= 9 and non-existence of even-order circulants) and 0 Crossref citations. |
| C3 | zbmath | Zbl 1025.05024 / DOI:10.1006/jctb.2000.1984 | On deeply critical oriented graphs (Borodin et al., JCTB 2001) | relative | Introduces deeply critical oriented graphs and constructs odd-order family 2*3^m - 1; no even-order examples. |
| C4 | scholar | arXiv:2409.05678 | Large planar (n,m)-cliques (2024) | relative | Inspected main.tex line 274: cites only Borodin et al. (2001) and Duffy et al. (JGT 2023) for deeply critical oriented graphs; confirms no post-2023 even-order construction. |
| C5 | scholar | arXiv:2310.07227 / DOI:10.1007/978-3-032-17156-6_12 | Pushable homomorphisms of oriented graphs (2023 / 2026) | irrelevant | Mentions deeply critical oriented graphs only as a background topic not studied for signed graphs. |
| C6 | scholar | arXiv:2208.10188 | The oriented relative clique number of triangle-free planar graphs is 10 (S. S. Das, S. Nandi, S. Sen, 2022) | irrelevant | Studies triangle-free planar relative clique numbers; mentions Borodin 2001 only in historical background. (Correction 2026-12-16: earlier version of this row mistakenly paired DOI:10.1007/s00373-024-02851-z here; per raw record `records/20261214T154128Z-scholar-deeply-critical-oriented-cliques.json`, that DOI belongs to C7 below.) |
| C7 | scholar | arXiv:2306.08052 / DOI:10.1007/s00373-024-02851-z | On coloring parameters of triangle-free planar (n,m)-graphs (S. Nandi, S. Sen, S. Taruni, Graphs Combin. 40(6), Article 117, 2024) | irrelevant | Separate paper in the same staged Scholar record `records/20261214T154128Z-scholar-deeply-critical-oriented-cliques.json`; studies triangle-free planar coloring parameters and mentions Borodin 2001 only in background. |

## Unavailable

## Not searched

<!-- every source not reached: books in print, paywalled sources, sites that refused -->

- `paywalled`: Full text of `DOI:10.1002/jgt.22953` (*Journal of Graph Theory* 104(1), 150–159, 2023) not read (Wiley paywalled; abstract via Scholar, `Zbl 1522.05111` metadata, `arXiv:2103.17140v1` full TeX, and author repo `rbsandeep/dcoc` all inspected directly).
- `api`: OpenAlex rate-limited (`429` until `2026-12-15T00:00:00Z`), Semantic Scholar returned HTTP `429` on `ARXIV:2103.17140`.

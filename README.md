# Disproof of Conjecture 4 of arXiv:2103.17140v1 (`DeeplyCriticalOrientedClique`)

Self-contained zero-Mathlib pure-kernel Lean 4 (`v4.35.0`) formalization refuting Conjecture 4 of
Christopher Duffy, Pavan P D, R. B. Sandeep, and Sagnik Sen, *On Deeply Critical Oriented Cliques*,
[arXiv:2103.17140v1](https://arxiv.org/abs/2103.17140v1) (2021): "There exists a deeply critical
oriented clique of order $n$, if and only if $n$ is odd, $n \ge 5$, and $n \neq 7$."

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Definitions

An **oriented graph** on `Fin n` is an irreflexive, anti-symmetric binary relation
(`IsOrientedGraph`). An **oriented `k`-coloring** assigns colors in `Fin k` so that adjacent
vertices get distinct colors and no two arcs run in opposite directions between the same pair of
color classes (`IsOrientedColoring`). An **absolute oriented clique** (`IsAbsoluteOrientedClique`)
admits no oriented `k`-coloring for any `k < n`, so $\chi_o(\overrightarrow{G}) = n$. It is
**deeply critical** (`IsDeeplyCriticalOrientedClique`) if deleting any single arc `(a, b)`
(`deleteArc`) drops the oriented chromatic number by 2, i.e. admits an oriented `(n - 2)`-coloring
(since deleting one arc can lower $\chi_o$ by at most 2).

For every $k \ge 1$ ($m = 2k + 1$, $M = 4k + 2$), `dicClique k` constructs the right-Cayley
digraph $G_k = \mathrm{Cay}(\mathrm{Dic}_{2k+1}, \{r, r^2, \dots, r^k, s\})$ of the dicyclic group
$\mathrm{Dic}_{2k+1} = \langle r, s \mid r^{4k+2} = 1,\; s^2 = r^{2k+1},\; sr = r^{-1}s \rangle$
of even order $8k + 4$ (`12, 20, 28, 36, ...`), with upper ring $u_i = i$ ($0 \le i < M$) and
lower ring $v_i = M + i$. Its $k = 1$ member is vertex-for-vertex identical to the explicit
12-vertex counterexample `dc12`.

## Results (4 of 4 Compared Theorems)

All 4 declarations below are compared in `Challenge.lean` / `Solution.lean` / `comparator.json`: 3 main results (two theorems and the refutation corollary) and 1 supporting identification.

### Main Results (3)

1. **`DeeplyCriticalOrientedClique.not_no_even_deeply_critical_oriented_clique`** (refutation corollary): Conjecture 4 of
   arXiv:2103.17140v1 is false: not every even order $n \ge 2$ forbids deeply critical oriented
   cliques.
2. **`DeeplyCriticalOrientedClique.dc12_deeply_critical`** (order-12 theorem): the explicit 12-vertex oriented graph
   `dc12` is a deeply critical oriented clique of even order 12.
3. **`DeeplyCriticalOrientedClique.dicClique_deeply_critical`** (infinite-family theorem): for every integer $k \ge 1$,
   `dicClique k` is a deeply critical oriented clique of even order $8k + 4$, giving an infinite
   family of even-order counterexamples.

### Supporting Identification (1)

4. **`DeeplyCriticalOrientedClique.dc12_iff_dicClique_one`** (supporting identification): `dc12` coincides vertex-for-vertex
   with `dicClique 1`.

**Proof idea.** Left multiplication in $\mathrm{Dic}_{2k+1}$ is an automorphism of `dicClique k`:
it reduces orientedness to adjacency at the identity (`dicAdj_oriented`), reduces the 2-dipath
clique property (hence $\chi_o(G_k) = 8k + 4$ by finite pigeonhole) to checking every vertex
distinct from the identity (`dicAdj_twoDipath_from_one`), and reduces arc deletion to the two
kinds of outgoing arcs from the identity: $1 \to r^t$ ($1 \le t \le k$) and $1 \to s$. Each base
arc admits closed-form local deletion witnesses $(x, y)$ — $(r^t s, r^{2k+1} s)$ for $1 \to r^t$,
and $(r^{4k+1} s, r^{4k+1})$ for $1 \to s$ — such that merging $x \to a$ and $y \to b$ compresses
`Fin (8k + 4)` into a valid oriented `(8k + 2)`-coloring of $G_k - ab$
(`DeeplyCriticalOrientedClique/Basic.lean`).

All 4 compared theorems (3 main results and 1 supporting identification) are proved with `0 sorry` outside `Challenge.lean`, `0 native_decide`,
and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only (`dc12_iff_dicClique_one`
uses `[propext, Quot.sound]` only).

## Scope & Minimality

- The family `dicClique k` constructs deeply critical oriented cliques for all even orders
  $n = 8k + 4 \ge 12$ ($n \equiv 4 \pmod{8}$). `Sanity.lean` rules out $n = 2$, and even orders
  $4$, $6$, $8$, and $10$ are outside the formalization's scope (arXiv:2103.17140v1 excludes
  even-order deeply critical oriented cliques only among circulants).
- The package refutes Conjecture 4 as stated in `arXiv:2103.17140v1`; the paywalled published
  version (*Journal of Graph Theory* **104**(1), 150–159, 2023) was not read in full text.

## Prior Work

- **Christopher Duffy, Pavan P D, R. B. Sandeep, and Sagnik Sen**, *On Deeply Critical Oriented Cliques*,
  arXiv:2103.17140v1 (2021) (`https://arxiv.org/abs/2103.17140v1`): states Conjecture 4, proves
  existence for all odd $n \ge 9$ (Theorem 3; the directed $5$-cycle covers $n = 5$), and proves that
  no even-order circulant oriented clique is deeply critical (Theorem 5).
  The introductory definitions are on pp. 1–2. The bound of two on the drop in oriented
  chromatic number after deleting an arc appears on p. 2 and is used in §2, p. 6.
- **Christopher Duffy, Pavan P D, R. B. Sandeep, and Sagnik Sen**, *On deeply critical oriented cliques*,
  *Journal of Graph Theory* **104**(1), 150–159 (2023), doi:10.1002/jgt.22953, Zbl 1522.05111:
  published journal version (abstract, zbMATH metadata, and companion repository `rbsandeep/dcoc`
  inspected; paywalled full text not read).

- **Devi Imulia Dian Primaskun, Christopher Duffy, and Sanming Zhou**, *On the Existence of Deeply
  Critical Oriented Cliques of Even Order*, talk abstract, 69th Annual Meeting of the Australian
  Mathematical Society (AustMS 2025), [conference booklet](https://austms2025.org.au/assets/files/AustMS2025%20conference%20booklet.pdf)
  (December 2025), p. 96: earlier announcement of a disproof of Conjecture 4 by a family of Cayley
  graphs of a non-abelian group of even order that are deeply critical oriented cliques. It also
  announces that no normal Cayley graph of even order is one. It names neither the group nor the
  orders, so whether that family overlaps `dicClique k` cannot be determined from it. The
  construction here was found independently; the first literature searches missed the announcement,
  and the abstract was read on 26 December 2026.
- **William F. Klostermeyer and Gary MacGillivray**, *Analogues of cliques for oriented coloring*,
  Discuss. Math. Graph Theory 24 (2004), doi:10.7151/dmgt.1237. The characterization for oriented
  graphs was read in Theorem 1 of each of the Duffy and Dybizbański papers.
- **Janusz Dybizbański, Pascal Ochem, Alexandre Pinlou, and Andrzej Szepietowski**, *Oriented cliques
  and colorings of graphs with low maximum degree*, *Discrete Math.* **343** (2020), 111829,
  doi:10.1016/j.disc.2020.111829: Figure 4 is the graph `dc12` with the letters $u$ and $v$
  exchanged, and Lemma 18 proves that it is an absolute oriented clique. The paper does not discuss
  deep criticality, which `dc12_deeply_critical` adds. Theorem 1 there quotes the criterion for oriented graphs behind
  `absolute_of_twoDipath` from Klostermeyer and MacGillivray (2004). The first searches missed this
  paper too.

Other related work found in the logged literature search (companion archive:
https://mathdiscoveries.org/results/arxiv-2103-17140-deeply-critical-oriented-clique); in the material
inspected (full texts where marked, otherwise abstracts or reviews), none of the works below
constructs an even-order deeply critical oriented clique or refutes Conjecture 4:

- **Oleg V. Borodin, Dmitri G. Fon-Der-Flaass, Alexandr V. Kostochka, André Raspaud, and Éric Sopena**, *On deeply
  critical oriented graphs*, *J. Combin. Theory Ser. B* **81**(1), 150–155 (2001),
  doi:10.1006/jctb.2000.1984, Zbl 1025.05024: introduces deeply critical oriented graphs and
  constructs an infinite odd-order family $2 \cdot 3^m - 1$.
- **Susobhan Bandopadhyay, Sagnik Sen, and S. Taruni**, *Large planar $(n, m)$-cliques*,
  arXiv:2409.05678 (2024): cites Borodin et al. (2001) and Duffy et al. (2023) for deeply critical
  oriented graphs; no even-order construction.
- **Tapas Das, Pavan P D, Sagnik Sen, and S. Taruni**, *On fundamental results for pushable homomorphisms of
  oriented graphs*, arXiv:2310.07227 (2023) / *An Update on Pushable Homomorphisms*,
  doi:10.1007/978-3-032-17156-6_12 (2026): mentions deeply critical oriented graphs only as
  background.
- **Soura Sena Das, Soumen Nandi, and Sagnik Sen**, *On homomorphism related parameters of
  oriented triangle-free planar graphs*, arXiv:2208.10188 (2022), revised as arXiv:2208.10188v2 (3 July 2026). The passage citing Borodin
  et al. and Duffy et al. mentions deeply critical oriented graphs as background.
- **Soumen Nandi, Sagnik Sen, and S. Taruni**, *On coloring parameters of triangle-free planar $(n, m)$-graphs*,
  *Graphs Combin.* **40**(6) (2024), Article 117, arXiv:2306.08052, doi:10.1007/s00373-024-02851-z:
  studies coloring parameters of triangle-free planar $(n, m)$-graphs (distinct from arXiv:2208.10188).
- **Sandip Das, Koushik Kumar Dey, Pavan P D, and Sagnik Sen**, *Counting the minimum number of arcs in an oriented
  graph having weak diameter 2*, doi:10.1016/j.dam.2024.12.018 (2025), arXiv:2304.00742v2 (2024): cites deeply critical oriented graphs
  as background; no even-order example.

Companion page and verification archive:
<https://mathdiscoveries.org/results/arxiv-2103-17140-deeply-critical-oriented-clique>

## Package Layout

- `Challenge.lean`: standalone zero-Mathlib statement-first specification declaring all 8 domain
  definitions and all 4 compared theorems (4 intentional `sorry` placeholders per the Palomar
  Comparator interface).
- `Solution.lean`: re-exports the 4 proved theorems from `DeeplyCriticalOrientedClique`.
- `comparator.json`: Comparator manifest listing all 4 theorems and the standard permitted axioms.
- `DeeplyCriticalOrientedClique.lean`: library root importing `Defs` and `Basic`.
- `DeeplyCriticalOrientedClique/Defs.lean`: verbatim copies of the 8 definitions in
  `Challenge.lean`.
- `DeeplyCriticalOrientedClique/Basic.lean`: zero-Mathlib pure-kernel proofs of the 4 compared
  theorems and 4 public supporting lemmas (`orientedColoring_lift_deleteArc`,
  `deleteArc_not_colorable_below`, `absolute_of_twoDipath`, `coloring_of_witness`).
- `DeeplyCriticalOrientedClique/Sanity.lean`: affirmative and negative tests for every domain
  definition, the `dirC5` and order-2 / `dirC3` baseline checks, a hypothesis-satisfiability
  witness for `dicClique_deeply_critical`, a concrete instance of each of the two parameterized
  compared theorems, and concrete instantiation witnesses for the 4 public supporting lemmas.
- `DeeplyCriticalOrientedClique/Verify.lean`: `#print axioms` audit for 8 explicitly listed
  declarations (4 compared theorems plus 4 public supporting lemmas).
- `formalization.yaml`, `CITATION.cff`, `.zenodo.json`: package and archival metadata.

## Building

```bash
lake build DeeplyCriticalOrientedClique Challenge Solution DeeplyCriticalOrientedClique.Sanity DeeplyCriticalOrientedClique.Verify
```

To compare `Challenge` and `Solution` with the external Palomar `comparator` binary, run
`comparator comparator.json` in this directory.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.

# Disproof of Conjecture 4 of arXiv:2103.17140v1 (`DeeplyCriticalOrientedClique`)

Self-contained zero-Mathlib pure-kernel Lean 4 (`v4.35.0`) formalization refuting Conjecture 4 of
C. Duffy, Pavan P D, R. B. Sandeep, and S. Sen, *On Deeply Critical Oriented Cliques*,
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

- **C. Duffy, Pavan P D, R. B. Sandeep, and S. Sen**, *On Deeply Critical Oriented Cliques*,
  arXiv:2103.17140v1 (2021) (`https://arxiv.org/abs/2103.17140v1`): states Conjecture 4, proves
  existence for all odd $n \ge 9$ (Theorem 3; the directed $5$-cycle covers $n = 5$), and proves that
  no even-order circulant oriented clique is deeply critical (Theorem 5).
- **C. Duffy, Pavan P D, R. B. Sandeep, and S. Sen**, *On deeply critical oriented cliques*,
  *Journal of Graph Theory* **104**(1), 150–159 (2023), doi:10.1002/jgt.22953, Zbl 1522.05111:
  published journal version (abstract, zbMATH metadata, and companion repository `rbsandeep/dcoc`
  inspected; paywalled full text not read).

Related work found in the logged literature search (companion archive:
https://mathdiscoveries.org/results/arxiv-2103-17140-deeply-critical-oriented-clique); in the material
inspected (full texts where marked, otherwise abstracts or reviews), none of it constructs an
even-order deeply critical oriented clique or refutes Conjecture 4:

- **O. V. Borodin, D. Fon-Der-Flaass, A. V. Kostochka, A. Raspaud, and E. Sopena**, *On deeply
  critical oriented graphs*, *J. Combin. Theory Ser. B* **81**(1), 150–155 (2001),
  doi:10.1006/jctb.2000.1984, Zbl 1025.05024: introduces deeply critical oriented graphs and
  constructs an infinite odd-order family $2 \cdot 3^m - 1$.
- **S. Bandopadhyay, S. Sen, and S. Taruni**, *Large planar $(n, m)$-cliques*,
  arXiv:2409.05678 (2024): cites Borodin et al. (2001) and Duffy et al. (2023) for deeply critical
  oriented graphs; no even-order construction.
- **T. Das, S. Sen, and S. Taruni**, *On fundamental results for pushable homomorphisms of
  oriented graphs*, arXiv:2310.07227 (2023) / *An Update on Pushable Homomorphisms*,
  doi:10.1007/978-3-032-17156-6_12 (2026): mentions deeply critical oriented graphs only as
  background.
- **S. S. Das, S. Nandi, and S. Sen**, *The oriented relative clique number of triangle-free planar
  graphs is 10*, arXiv:2208.10188 (2022): studies triangle-free
  planar relative clique numbers; mentions Borodin et al. (2001) in historical background.
- **S. Nandi, S. Sen, and S. Taruni**, *On coloring parameters of triangle-free planar $(n, m)$-graphs*,
  *Graphs Combin.* **40**(6) (2024), Article 117, arXiv:2306.08052, doi:10.1007/s00373-024-02851-z:
  studies coloring parameters of triangle-free planar $(n, m)$-graphs (distinct from arXiv:2208.10188).
- **S. Das, K. K. Dey, Pavan P D, and S. Sen**, *Counting the minimum number of arcs in an oriented
  graph having weak diameter 2*, arXiv:2304.00742v2 (2024): cites deeply critical oriented graphs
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
  definition, the `dirC5` and order-2 / `dirC3` baseline checks, hypothesis-satisfiability
  witnesses for parameterized compared theorems, and concrete instantiation witnesses for the 4
  public supporting lemmas.
- `DeeplyCriticalOrientedClique/Verify.lean`: `#print axioms` audit for 8 explicitly listed
  declarations (4 compared theorems plus 4 public supporting lemmas).
- `formalization.yaml`, `CITATION.cff`, `.zenodo.json`: package and archival metadata.

## Building

```bash
lake build DeeplyCriticalOrientedClique Challenge Solution DeeplyCriticalOrientedClique.Sanity DeeplyCriticalOrientedClique.Verify
```

To compare `Challenge` and `Solution` with the external Palomar `comparator` binary, run
`comparator comparator.json` in this directory.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.

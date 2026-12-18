# Disproof of `def_c(G) ≤ |V(G)|` (arXiv:1711.04292v1 Conjecture 5.4) (`CyclicDeficiency`)

Pure-kernel Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization refuting Conjecture 5.4 of
A. S. Asratian, C. J. Casselgren, and P. A. Petrosyan, *Cyclic Deficiency of Graphs*,
[arXiv:1711.04292v1](https://arxiv.org/abs/1711.04292v1) (2017): "For any graph G,
def c (G) ≤ |V (G)|."

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Definitions

A proper `t`-edge coloring of a finite simple graph `G` assigns colors `0, …, t - 1` to edges so
that adjacent edges get distinct colors (`IsProperEdgeColoring`; the source uses `1, …, t`).
`CyclicDeficiencyLe G d` says `def_c(G) ≤ d` in arc-cover form: for some `t ≥ 1` and proper
`t`-edge coloring, every vertex `v` gets a cyclic arc `{start v, …, start v + len v - 1} mod t`
(`len v ≤ t`) covering its incident colors, with `∑ v, (len v - deg v) ≤ d`.
`CyclicDeficiencyAddLe G d` states the source's colour-addition form directly (Definition 1 of
arXiv:1711.04292v1): for some `t ≥ 1`, proper `t`-edge coloring `α`, and added color sets
`B v ⊆ Fin t`, each union `incidentColors G α v ∪ B v` satisfies `IsCyclicInterval` (either it or
its complement in `Fin t` is `Set.OrdConnected`), with `∑ v, (B v).card ≤ d`. Theorem 9 proves
these two definitions are equivalent (`CyclicDeficiencyLe G d ↔ CyclicDeficiencyAddLe G d`).
`cyclicDeficiency G` (`sInf {d : ℕ | CyclicDeficiencyLe G d}`) denotes the exact minimum `def_c(G)`.
`DeficiencyLe G d` says `def(G) ≤ d` for the deficiency of Giaro et al. ("the minimum number of
pendant edges whose attachment to G makes the resulting graph interval colorable", Section 1 of
the source): some `p` with `∑ v, p v ≤ d` makes `addPendants G p` (`p v` new pendant vertices at
each `v`) carry an `IsIntervalColoring` (proper, with the colors at every vertex an interval of
integers).

The counterexample family `G_h = ternaryTreeApex h` is the complete ternary tree of height `h`
(vertices `0, …, (3^(h+1) - 3) / 2`, children of `v` are `3v+1, 3v+2, 3v+3`) plus one apex vertex
joined to all `3^h` leaves, so `|V(G_h)| = (3^(h+1) + 1) / 2`.

## Results (20 of 20 Compared Theorems)

1. **`CyclicDeficiency.not_cyclic_deficiency_le_card_vertices`:** Conjecture 5.4 is false: not
   every finite simple graph on `n` vertices has `def_c(G) ≤ n`.
2. **`CyclicDeficiency.not_cyclic_deficiency_ternaryTreeApex`:** for every `h ≥ 8`,
   `def_c(G_h) > |V(G_h)|`.
3. **`CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_ge`:** for every `h ≥ 1`,
   `2 · def_c(G_h) ≥ (h - 5) · 3^h + 5` (stated as `h · 3^h + 5 ≤ 2d + 5 · 3^h` whenever
   `def_c(G_h) ≤ d`).
4. **`CyclicDeficiency.not_cyclic_deficiency_ternaryTreeApex_eight`:** `def_c(G_8) ≥ 9844`
   (`|V(G_8)| = 9842` is checked in `Sanity.lean`).
5. **`CyclicDeficiency.cyclicDeficiencyLe_of_deficiencyLe`:** `def_c(G) ≤ def(G)` for every
   finite simple graph `G` (Section 3 of the source).
6. **`CyclicDeficiency.not_deficiency_ternaryTreeApex`:** for every `h ≥ 8`,
   `def(G_h) > |V(G_h)|`.
7. **`CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_ratio`:** for every `h ≥ 1`,
   `def_c(G_h) > ((h - 6) / 3) · |V(G_h)|` (stated as `h · |V(G_h)| < 3d + 6 · |V(G_h)|`
   whenever `def_c(G_h) ≤ d`).
8. **`CyclicDeficiency.isCyclicInterval_iff_arc`:** cyclic-interval arc equivalence: for `t ≥ 1`, a subset
   `A ⊆ Fin t` is a cyclic interval modulo `t` iff it is a cyclic arc
   `{start + j mod t : j < len}` with `len ≤ t`.
9. **`CyclicDeficiency.cyclicDeficiencyLe_iff_addLe`:** arc-cover vs. colour-addition equivalence:
   `CyclicDeficiencyLe G d` holds iff `CyclicDeficiencyAddLe G d` holds.
10. **`CyclicDeficiency.degree_le_arc_len`:** covering-arc degree bound: under any proper `t`-edge
    coloring (`t ≥ 1`), an arc of length `len ≤ t` covering all incident colors at `v` satisfies
    `G.degree v ≤ len` (confirming `len - G.degree v` never truncates).
11. **`CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_one`:** exact base case `def_c(G_1) = 0`.
12. **`CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_le`:** upper bound for
    every `h ≥ 2` (witnessed in the proof by the midpoint-shift coloring): there exists `d` with
    `CyclicDeficiencyLe (ternaryTreeApex h) d` and `6 · d + 7 · 3^h ≤ 4h · 3^h + 15` (equivalently
    `2 · def_c(G_h) ≤ (4h - 7) · 3^(h - 1) + 5`).
13. **`CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_le_linear`:** asymptotic upper bound for
    every `h ≥ 1`: there exists `d` with `CyclicDeficiencyLe (ternaryTreeApex h) d` and
    `3 · d ≤ 2h · 3^h` (zero lower-order error term), establishing together with theorem 3 that
    `def_c(G_h) = Θ(h · 3^h) = Θ(|V(G_h)| log |V(G_h)|)`.
14. **`CyclicDeficiency.cyclicDeficiencySet_add_le_iff_arc`:** per-set arc-cover vs. colour-addition
    budget equivalence: for `t ≥ 1`, `A ⊆ Fin t`, and `d : ℕ`, `A` can be completed to a cyclic
    interval modulo `t` by adding at most `d` elements iff `A` is covered by a cyclic arc of
    length `len ≤ t` with `len ≤ A.card + d`.
15. **`CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_exact_upper`:** exact leading-term upper
    bound for every `h ≥ 2` (witnessed by the overlapping-range proper `3^h`-edge coloring): there
    exists `d` with `CyclicDeficiencyLe (ternaryTreeApex h) d` and
    `(72 : ℤ) * d ≤ (36 * h - 73) * 3^h + 144 - 63 * (-1)^h`.
16. **`CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_exact_upper_nat`:** subtraction-free `ℕ`
    form of theorem 15 for every `h ≥ 2`: `72 * d + 73 * 3^h ≤ 36 * h * 3^h + (if h % 2 = 0 then 81 else 207)`.
17. **`CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_exact_linear`:** linear-coefficient upper
    bound for every `h ≥ 1`: there exists `d` with `CyclicDeficiencyLe (ternaryTreeApex h) d` and
    `2 * d ≤ h * 3^h` (zero lower-order error term).
18. **`CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_le_nVerts_of_le_five`:** for every
    `1 ≤ h ≤ 5`, `CyclicDeficiencyLe (ternaryTreeApex h) (nVerts h)`, i.e. `def_c(G_h) ≤ |V(G_h)|`.
19. **`CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_sandwich`:** for every `h ≥ 2`,
    `36 * (h - 5) * 3^h + 180 ≤ 72 * def_c(G_h) ≤ (36 * h - 73) * 3^h + 144 - 63 * (-1)^h`.
20. **`CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_tendsto`:** exact asymptotic limit
    `lim_{h → ∞} def_c(G_h) / (h · 3^h) = 1/2`.

Since `2 · |V(G_h)| = 3 · 3^h + 1`, theorem 3 gives `def_c(G_h) > |V(G_h)|` once `h ≥ 8`, theorem 7
shows that `def_c(G_h) / |V(G_h)|` grows without bound, theorem 18 verifies `def_c(G_h) ≤ |V(G_h)|`
for `1 ≤ h ≤ 5` (leaving only `h ∈ {6, 7}` unresolved within this family), and theorems 15–20 match
the lower bound's leading constant, giving `lim_{h → ∞} def_c(G_h) / (h · 3^h) = 1/2`. `G_8` is not
claimed to be a smallest counterexample, and the least counterexample among all finite simple graphs
is unknown to us.

**Proof idea.** The `3^h` apex-leaf edges get distinct colors. For each leaf color and its
partner `(3^h - 1) / 2` places further around the apex's cyclic order, a signed ternary digit
weight bound shows that at least `h` tree vertices have arcs covering a cycle edge at one of the
two colors; double counting over the `3^h` leaf colors bounds `∑_{w ∈ tree} (len w - 1)` from
below (`CyclicDeficiency/Basic.lean`). For theorem 5, an interval coloring `β` of
`addPendants G p` reduced modulo a `t` above every color restricts to a proper coloring of `G`;
at each vertex the arc starting at its least color covers the `deg v + p v` colors there without
wrapping, so the excess is at most `p v` (`CyclicDeficiency/Deficiency.lean`). The arc-equivalence
module (`CyclicDeficiency/ArcEquiv.lean`) characterizes order-connected subsets and complements in
`Fin t` as modular arcs and converts between arc excess and added color sets (both per-set and
graph-wide). For theorems 11–13
(`CyclicDeficiency/MidpointUpper.lean`), coloring apex-leaf edges by leaf index `l mod 3^h` and
each tree edge entering depth-`j` vertex `w` by `blockMid h w + (-1)^j mod 3^h` yields a proper
`3^h`-edge coloring whose explicit cyclic arcs have total excess `((4h - 7) · 3^(h - 1) + 5) / 2`
for every `h ≥ 2`. For theorems 15–20 (`CyclicDeficiency/ExactAsymptoticUpper.lean`), coloring
apex-leaf edges by `(i + 1) mod 3^h` and assigning internal height-`k` child edges with overlapping
radii `r_1 = r_2 = 1`, `r_{k+1} = 3^k + 1 - r_k` (`k ≥ 2`) around each leaf-block midpoint lowers
the leading constant from `2/3` to `1/2`, matching the lower bound and establishing the limit `1/2`.

All 20 compared theorems are proved with `0 sorry` outside `Challenge.lean`, `0 native_decide`,
and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

## Prior Work

- **A. S. Asratian, C. J. Casselgren, and P. A. Petrosyan**, *Cyclic Deficiency of Graphs*,
  arXiv:1711.04292v1 (2017) (`https://arxiv.org/abs/1711.04292v1`): defines the cyclic
  deficiency `def_c(G)` (Definition 1) and states Conjecture 5.4, which this package refutes.

Related work found in the logged literature search (companion archive:
https://mathdiscoveries.org/results/arxiv-1711-04292-cyclic-deficiency-graphs); none of it
refutes Conjecture 5.4:

- **K. Giaro, M. Kubale and M. Małafiejski**, *Consecutive colorings of the edges of general
  graphs*, Discrete Math. 236 (2001) 131-143, Zbl 1007.05045, doi:10.1016/S0012-365X(00)00437-4 (read through the zbMATH
  review only): introduces the deficiency `def(G)`.
- **A. S. Asratian and R. R. Kamalian**, *Investigation on interval edge-colorings of graphs*,
  J. Combin. Theory Ser. B 62 (1994) 34-43, Zbl 0805.05024, doi:10.1006/jctb.1994.1053: introduces interval edge colourings.
- **D. de Werra and Ph. Solot**, *Compact cylindrical chromatic scheduling*,
  SIAM J. Discrete Math. 4 (1991) 528-534, Zbl 0754.05037, doi:10.1137/0404046: cyclic interval colourings from cylindrical (periodic) open-shop scheduling.
- **K. Giaro, M. Kubale and M. Małafiejski**, *On the deficiency of bipartite graphs*,
  Discrete Appl. Math. 94 (1999) 193-203, Zbl 0933.05054, doi:10.1016/S0166-218X(99)00021-9: introduces the deficiency of a graph.
- **M. Bouchard, A. Hertz and G. Desaulniers**, *Lower bounds and a tabu search algorithm for the minimum deficiency problem*,
  J. Comb. Optim. 17 (2009) 168-191, Zbl 1180.90344, doi:10.1007/s10878-007-9106-0: source to which arXiv:2609.15873v1 attributes the conjecture `def(G) <= |V(G)|`.
- **C. J. Casselgren and P. A. Petrosyan**, *Local measures of interval edge-uncolorability*,
  arXiv:2609.15873v1 (2026): recalls the Bouchard-Hertz-Desaulniers conjecture
  `def(G) <= |V(G)|`; arXiv:1608.00904v2 (Section 5) lists it as open.
- **P. A. Petrosyan and H. H. Khachatrian**, *Interval non-edge-colorable bipartite graphs and
  multigraphs*, arXiv:1301.3811v2, J. Graph Theory 76 (2014) 200-216: the construction behind the
  tree-plus-apex witness family used here.
- **P. A. Petrosyan and H. H. Khachatrian**, *Further results on the deficiency of graphs*,
  arXiv:1608.00904v2, Discrete Appl. Math. (2017), doi:10.1016/j.dam.2017.04.005.
- **A. R. Davtyan, G. M. Minasyan and P. A. Petrosyan**, *On the deficiency of complete multipartite
  graphs*, arXiv:1912.01546v1 (2019).
- **H. H. Khachatryan**, *Deficiency of outerplanar graphs* (2017),
  doi:10.46991/pysu:a/2017.51.1.022.
- **A. S. Asratian, C. J. Casselgren and P. A. Petrosyan**, *Decomposing graphs into interval
  colorable subgraphs and no-wait multi-stage schedules*, Discrete Appl. Math. (2023),
  doi:10.1016/j.dam.2022.07.015.
- **C. J. Casselgren and P. A. Petrosyan**, *Some results on the palette index of graphs*,
  DMTCS 21(3) (2019), doi:10.23638/dmtcs-21-3-11.
- **W. Kubiak**, *Compact Scheduling of Open Shops* (2021), doi:10.1007/978-3-030-91025-9_9.
- **C. J. Casselgren and P. A. Petrosyan**, *Improper interval edge colorings of graphs*,
  arXiv:2003.06166v1 (2020): studies impropriety of graphs including Hertz graphs; does not address
  cyclic deficiency of `G_h`.
- **E. Drgas-Burchardt**, *Interval colouring thickness and the Erdős family of graphs*,
  Discuss. Math. Graph Theory 46 (2026) 1211-1229, doi:10.7151/dmgt.2656: studies interval colouring
  thickness; does not address cyclic deficiency.
- **R. van Bevern and G. Kucherov (eds.)**, *Computer Science – Theory and Applications (CSR 2019)*,
  LNCS 11532, doi:10.1007/978-3-030-19955-5: proceedings volume surfaced in the prior-work search
  snippet mentioning cyclic deficiency; full text unread.
- **M. Borowiecka-Olszewska and E. Drgas-Burchardt**, *The deficiency of all generalized Hertz graphs
  and minimal consecutively non-colourable graphs in this class*, Discrete Math. 339 (2016) 1892-1908,
  doi:10.1016/j.disc.2015.12.028: studies ordinary interval deficiency of generalized Hertz graphs;
  paywalled full text unread and class containment unresolved (10 indexed OpenAlex citers checked).

Companion page and verification archive:
<https://mathdiscoveries.org/results/arxiv-1711-04292-cyclic-deficiency-graphs>

## Package Layout

- `Challenge.lean`: standalone statement-first specification declaring the definitions and all 20
  compared theorems (20 intentional `sorry` placeholders per the Palomar Comparator interface).
- `Solution.lean`: re-exports the 20 proved theorems from `CyclicDeficiency`.
- `comparator.json`: Comparator manifest listing all 20 theorems and the standard permitted axioms.
- `CyclicDeficiency.lean`: library root importing `CyclicDeficiency.Defs`,
  `CyclicDeficiency.Basic`, `CyclicDeficiency.Deficiency`, `CyclicDeficiency.ArcEquiv`,
  `CyclicDeficiency.MidpointUpper`, and `CyclicDeficiency.ExactAsymptoticUpper`.
- `CyclicDeficiency/Defs.lean`: `IsProperEdgeColoring`, `CyclicDeficiencyLe`, `repunit3`,
  `nInternal`, `nTree`, `nVerts`, `ternaryTreeApex`, `addPendants`, `IsIntervalColoring`,
  `DeficiencyLe`, `incidentColors`, `IsCyclicInterval`, `CyclicDeficiencyAddLe`, and
  `cyclicDeficiency` (verbatim copies of `Challenge.lean`).
- `CyclicDeficiency/Basic.lean`: the pure-kernel lower bound proofs for the cyclic deficiency of
  `G_h`.
- `CyclicDeficiency/Deficiency.lean`: `def_c(G) ≤ def(G)` and `def(G_h) > |V(G_h)|`.
- `CyclicDeficiency/ArcEquiv.lean`: per-set and graph-level equivalence between arc-cover and
  colour-addition cyclic deficiency definitions, cyclic-interval arc characterization, and the
  `G.degree v ≤ len` non-truncation bound.
- `CyclicDeficiency/MidpointUpper.lean`: exact midpoint-shift proper `3^h`-edge coloring of `G_h`,
  proving `def_c(G_1) = 0`, `∃ d` with `CyclicDeficiencyLe (ternaryTreeApex h) d` and
  `6 · d + 7 · 3^h ≤ 4h · 3^h + 15` (`h ≥ 2`), and `∃ d` with
  `CyclicDeficiencyLe (ternaryTreeApex h) d` and `3 · d ≤ 2h · 3^h` (`h ≥ 1`).
- `CyclicDeficiency/ExactAsymptoticUpper.lean`: overlapping-range proper `3^h`-edge coloring of
  `G_h`, proving `72 * def_c(G_h) ≤ (36h - 73) * 3^h + 144 - 63 * (-1)^h` (`h ≥ 2`), its
  subtraction-free `ℕ` form, `2 * def_c(G_h) ≤ h * 3^h` (`h ≥ 1`), `def_c(G_h) ≤ |V(G_h)|` for
  `1 ≤ h ≤ 5`, the two-sided sandwich on `cyclicDeficiency (ternaryTreeApex h)`, and
  `lim_{h → ∞} def_c(G_h) / (h · 3^h) = 1/2`.
- `CyclicDeficiency/Sanity.lean`: the frozen target's two sanity checks (`K₃` and `⊥` have
  cyclic deficiency `0`), small adjacency and degree checks of `ternaryTreeApex` and
  `addPendants`, small cases of `DeficiencyLe`, positive/negative checks of `incidentColors`,
  `IsCyclicInterval`, and `CyclicDeficiencyAddLe`, hypothesis-satisfiability witnesses, and
  concrete instances of the compared theorems.
- `CyclicDeficiency/Verify.lean`: `#print axioms` for the 20 explicitly listed compared theorems
  (other declarations such as `Sanity.lean`, definitions, and compiler auxiliaries are not
  separately queried here); the kernel gate reads the printed axiom lists from the build log.
- The source sentences each theorem formalizes are in the companion archive at
  https://mathdiscoveries.org/results/arxiv-1711-04292-cyclic-deficiency-graphs.
- `formalization.yaml`: package metadata (`v0.4`).

## Building

```bash
lake exe cache get
lake build CyclicDeficiency Challenge Solution CyclicDeficiency.Sanity CyclicDeficiency.Verify
```

To compare `Challenge` and `Solution` with the external Palomar `comparator` binary, run
`comparator comparator.json` in this directory.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.

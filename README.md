# Stabilization of rectangular tatami tilings

Author and maintainer: Suining Xiong (2301110058@pku.edu.cn).

A tatami tiling covers a rectangular grid with dominoes and unit squares, called monomers, so that no four tiles meet at a point. Write $T(n,w,m)$ for the number of tilings of the $n\times w$ grid with exactly $m$ monomers, counting positions on the grid separately.

**Theorem.** Fix integers $d\ge0$ and $m\ge1$. Call a height $n$ *admissible* if $n(n+d)\equiv m\pmod2$. Put $N=m+d+4$. For every admissible $n\ge N$,

$$
T(n,n+d,m)=T(N,N+d,m).
$$

This proves [Conjecture 3 of Erickson, Ruskey, Woodcock and Schurch (2011), p. 19](https://www.combinatorics.org/Volume_18/PDF/v18i1p109.pdf#page=19). The authors proposed $m+d+4$ for $d\ge1$ on the basis of numerical evidence. The [mathematical proof](docs/Proof.md) and the [Lean 4 formalization](docs/Formalization.md) establish stabilization at this height.

## Matchings that meet every 4-cycle

Let $G_{n,w}=P_n\square P_w$ be the rectangular grid graph, where $P_r$ is the path on $r$ vertices. Its vertices represent cells, with an edge between cells that share a side.

**Equivalent theorem.** Fix $d\ge0$ and $m\ge1$. The number of matchings in $G_{n,n+d}$ that leave exactly $m$ vertices unmatched and contain at least one edge of every 4-cycle is constant over all admissible heights $n\ge m+d+4$.

The dominoes form a matching $M$, and the monomers are its unmatched vertices. Each 4-cycle corresponds to a $2\times2$ block. The matching misses all four edges precisely when four distinct tiles meet at the center of that block. Thus the [tatami condition](docs/Models.md) holds exactly when deleting the edges of $M$ from $G_{n,w}$ leaves a graph with no 4-cycle.

For example, the $7\times8$ and $8\times9$ grids each have [exactly 50 such matchings](docs/Reproduce.md#examples) with two unmatched vertices. The size of each matching grows from 27 edges to 35, while the count stays fixed.

## The proof

The dominoes crossing the gap between consecutive diagonals all have the same direction. In a region where horizontal and vertical directions alternate, this sequence determines a partition into parallel zigzag paths. A *turn* occurs when two consecutive nonempty gaps have the same direction. Two consecutive turns must be at least $n-1$ units apart horizontally. At height $m+d+4$ and beyond, the width and monomer count together force exactly one turn.

[Sections 1–5](docs/Proof.md) establish this structure. [Section 6](docs/Count.md) reconstructs each tiling from its turn and four sets of corner choices. When $d$ is odd, increasing the height by one exchanges the roles of two opposite corners in the [counting formula](docs/Count.md#formula).

![Three rectangular tatami tilings with two monomers each. Dots mark the centers of turns.](images/rooms.svg)

For $d=1$ and $m=2$, the [counts at heights 5, 6 and 7](docs/Reproduce.md) are 60, 58 and 50. Exactly 50 tilings at each height have one turn. The remaining 10, 8 and 0 have two. The [offline gallery](examples/Gallery.html) displays all 168 tilings.

[Pairings and arrows](docs/Models.md) · [Worked examples](docs/Tracks.md) · [Background and references](docs/Background.md)

## Further results

The Lean proof establishes stabilization and the finite corner sum in the stable range. Three companion notes give proofs of the following results.

- **[Rational generating function](docs/Consequences.md).** For each fixed $d\ge0$, the stable counts as a function of $m$ are coefficients of an explicit rational function obtained by pairing opposite corners.
- **[Existence criterion](docs/Existence.md).** For $d\ge1$ and admissible $n\ge m+d+4$, a tiling exists exactly when $m\ge d-2+(d\bmod2)$.
- **[First admissible height of stabilization](docs/Sharp.md).** Suppose $d\ge1$ and admissible heights exist. The first admissible height from which the count is constant is $m+d+4$. The preceding admissible rectangle has a strictly larger count.

## Provenance

This project was carried out by Suining Xiong with extensive assistance from ChatGPT (OpenAI, GPT-6.2 Astra). The initial mathematical argument and the Lean 4 formalization were drafted with ChatGPT, which also assisted with computational checks, documentation, and figures. Suining Xiong set the research direction, checked and reorganized the argument, verified that each formal statement in Lean 4 expresses the intended theorem, and is responsible for the correctness of everything in this repository. The Lean 4 development is checked by the Lean kernel, so the proofs can be verified independently of any trust in the language model.

## Literature

1. Alejandro Erickson, Frank Ruskey, Jennifer Woodcock and Mark Schurch. [*Monomer-Dimer Tatami Tilings of Rectangular Regions*](https://doi.org/10.37236/596). *Electron. J. Comb.* **18** (2011), no. 1, P109. [Conjecture 3 (p. 19)](https://www.combinatorics.org/Volume_18/PDF/v18i1p109.pdf#page=19) states the stabilization problem. The following paragraph proposes the threshold $m+d+4$ for $d\ge1$.
2. Alejandro Erickson and Mark Schurch. [*Monomer-dimer tatami tilings of square regions*](https://doi.org/10.1016/j.jda.2012.04.002). *J. Discrete Algorithms* **16** (2012), 258–269. [Theorem 1](https://arxiv.org/pdf/1110.5103#page=3) settles the square case $d=0$.
3. Alejandro Erickson. [*Monomino-Domino Tatami Coverings*](https://dspace.library.uvic.ca/server/api/core/bitstreams/5bf721b7-da73-49e0-8bea-e2235e25aa77/content#page=1). PhD thesis, University of Victoria, 2013. [Conjecture 7.10 (p. 82)](https://dspace.library.uvic.ca/server/api/core/bitstreams/5bf721b7-da73-49e0-8bea-e2235e25aa77/content#page=98) restates the problem. [Table A.3 (p. 93)](https://dspace.library.uvic.ca/server/api/core/bitstreams/5bf721b7-da73-49e0-8bea-e2235e25aa77/content#page=109) records the counts 60, 58 and 50 illustrated above.

See [Background and related work](docs/Background.md) for the earlier conference version, the one-monomer case and further references.

## Repository

| Path             | Contents                                        |
| ---------------- | ----------------------------------------------- |
| `Challenge.lean` | Problem statement and definitions               |
| `Solution.lean`  | Main theorem and axiom checks                   |
| `Tatami/`        | Lean 4 formalization in 20 modules              |
| `docs/`          | Mathematical proofs and related literature      |
| `images/`        | Mathematical illustrations                      |
| `examples/`      | Interactive gallery of 168 tilings              |
| `scripts/`       | Verification, enumeration and figure generation |

## Verification

[Challenge.lean](Challenge.lean) defines the problem on a finite grid. [Tatami.conjecture3](Tatami/Final.lean) proves it. [Solution.lean](Solution.lean) restates the quantifiers and prints the axiom dependencies. From the repository root, run

~~~sh
lake exe cache get
lake build
lake env lean Solution.lean
~~~

[Correspondence between the proof and Lean](docs/Formalization.md#steps) · [Independent proof checking](docs/Formalization.md#check) · [Reproducing the figures and counts](docs/Reproduce.md#examples)

## License

The Lean 4 formalization and accompanying scripts are released under the [MIT License](LICENSE).

The mathematical exposition and original illustrations are licensed under [CC BY 4.0](LICENSE-CC-BY-4.0).

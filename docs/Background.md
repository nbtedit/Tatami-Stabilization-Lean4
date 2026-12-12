# The rectangular stabilization conjecture

[Main theorem](../README.md) · [Proof](Proof.md) · [Formalization](Formalization.md#steps)

## The statement and its sources

Alejandro Erickson, Frank Ruskey, Jennifer Woodcock and Mark Schurch formulated the stabilization problem as **Conjecture 3** in [*Monomer-Dimer Tatami Tilings of Rectangular Regions*](https://doi.org/10.37236/596), *The Electronic Journal of Combinatorics* **18** (2011), no. 1, P109. We use the descriptive name *rectangular stabilization conjecture*.

Write $T(r,c,m)$ for the number of tatami tilings of an $r\times c$ rectangle with exactly $m$ monomers. Fix a side difference $d\ge0$ and a monomer count $m\ge1$. A height $n$ is admissible if $n(n+d)\equiv m\pmod2$. The conjecture asserts that there exists a positive integer $n_0$ such that for every admissible $n\ge n_0$,

$$
T(n,n+d,m)=T(n_0,n_0+d,m).
$$

An early version appears on [p. 12 of the COCOON submission](https://webhome.cs.uvic.ca/~ruskey/Publications/Tatami/TatamiCOCOONsubmitted.pdf#page=12), listed on [Ruskey's publication page](https://webhome.cs.uvic.ca/~ruskey/Publications/Tatami/TatamiMonomer.html) for the [2010 conference paper](https://doi.org/10.1007/978-3-642-14031-0_32). It uses $k$ for the side difference and leaves the parity restriction implicit. The journal version makes this restriction explicit.

| Source | Location |
|---|---|
| [Journal article](https://www.combinatorics.org/Volume_18/PDF/v18i1p109.pdf#page=19) | Conjecture 3, p. 19, §4.1, immediately below Table 2 |
| [*Auspicious tatami mat arrangements*](https://arxiv.org/pdf/1103.3309#page=19), the preprint of the same article | Conjecture 3, p. 19, §4.1 |
| [A. Erickson, *Monomino-Domino Tatami Coverings*](https://dspace.library.uvic.ca/server/api/core/bitstreams/5bf721b7-da73-49e0-8bea-e2235e25aa77/content#page=98), PhD thesis, University of Victoria, 2013 | Conjecture 7.10, p. 82, §7.2 (PDF p. 98), explicitly referring to Conjecture 3 |

The paragraph following Conjecture 3 reports numerical evidence for the least threshold $m+d+4$ when $d\ge1$. The [main theorem](../Tatami/Final.lean) establishes stabilization at this height. The [extremal construction](Sharp.md) determines the first admissible height of stabilization and treats the distinction between the two conventions for a threshold when the stable count vanishes. Erickson's Problem 7.9 asks the broader enumeration question for rectangles with more than one monomer and fewer than the maximum number, subject to parity.

## Known cases and rectangular data

**Squares.** Erickson and Schurch proved the square case in work presented at [IWOCA 2011](https://doi.org/10.1007/978-3-642-25011-8_18) and published as [*Monomer-dimer tatami tilings of square regions*](https://doi.org/10.1016/j.jda.2012.04.002), *Journal of Discrete Algorithms* **16** (2012), 258–269. For $n>m$ and $n\equiv m\pmod2$, their formula gives

$$T(n,n,m)=(3m+2)2^m.$$

The authors identify this as the case $d=0$ of Conjecture 3 just after [Theorem 1, p. 3](https://arxiv.org/pdf/1110.5103#page=3). They discuss an extension to rectangles with unequal sides in [§4, p. 21](https://arxiv.org/pdf/1110.5103#page=21). The general statement appears among the research problems in Erickson's 2013 thesis.

**Two monomers.** [Table A.3 of the thesis, p. 93](https://dspace.library.uvic.ca/server/api/core/bitstreams/5bf721b7-da73-49e0-8bea-e2235e25aa77/content#page=109) gives counts for side lengths up to 14. Along the diagonal $c=r+1$ the first two counts of interest are 60 for $5\times6$ and 58 for $6\times7$, followed by seven consecutive counts of 50, from $7\times8$ through $13\times14$. The [gallery](../examples/Gallery.html) gives all 168 tilings of the first three rectangles. The [separation argument](Proof.md#step-5) explains the disappearance of the two-turn tilings, and the [corner count](Count.md#formula) accounts for the constant contribution of 50.

For $m=2$, Table A.3 contains 20 admissible entries in the ranges $n>2$ for squares and $n\ge d+6$ for $d\ge1$. The [generating function](Consequences.md) agrees with all 20 entries.

| Side difference $d$ | Heights $n$ in Table A.3 | Count at each height | Coefficient of $z^2$ |
|---:|---|---:|---:|
| 0 | 4, 6, 8, 10, 12, 14 | 32 | 32 |
| 1 | 7, 8, 9, 10, 11, 12, 13 | 50 | 50 |
| 2 | 8, 10, 12 | 36 | 36 |
| 3 | 9, 10, 11 | 18 | 18 |
| 4 | 10 | 16 | 16 |

The first five entries of row $m=2$ in the output of [`stable.py`](../scripts/stable.py) reproduce the last column. See the [reproduction notes](Reproduce.md#examples).

## A consequence of the one-monomer formula

Artiom Alhazov, Kenichi Morita and Chuzo Iwamoto give a generating function for rectangles with one monomer in [*A Note on Tatami Tilings*, §7, p. 7](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1691-01.pdf#page=7), [*RIMS Kôkyûroku* **1691**](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/1691.html) (2010), 1–7. [Theorem 3.16 of Erickson's thesis, pp. 30–31](https://dspace.library.uvic.ca/server/api/core/bitstreams/5bf721b7-da73-49e0-8bea-e2235e25aa77/content#page=47) records the formula and its coefficient range. The following extraction yields stabilization for $m=1$.

Admissibility requires both sides to be odd, so $n$ is odd and $d$ is even. For odd $n\ge5$ and $c\ge n$, the formula in our notation is

```math
T(n,c,1)=[z^c]\frac{
\begin{gathered}
2z+4z^{n-2}+6z^n\\
{}-4z^{2n-3}-8z^{2n-1}-4z^{2n+1}
\end{gathered}
}{(1-z^{n-1}-z^{n+1})^2}.
```

Set $c=n+d$. If $n>d+3$, then $c<2n-3$. Below degree $2n-3$ the reciprocal of the denominator contributes $1+2z^{n-1}+2z^{n+1}$. Multiplication gives the terms $10z^n+4z^{n+2}$ in the range $[n,2n-3)$, with terms outside this interval discarded. Consequently

```math
T(n,n+d,1)=
\begin{cases}
10 & d=0,\\
4 & d=2,\\
0 & d\ge4\text{ even}.
\end{cases}
```

For even $d\ge2$, the preceding admissible height $n=d+3$ gives $c=2n-3$. At that degree the additional contribution is

$$
4z^{n-2}\cdot2z^{n-1}-4z^{2n-3}=4z^{2n-3}.
$$

The count thus exceeds its stable value by four, and the first admissible height of stabilization is $d+5$.

For instance, when $d=4$ and $m=1$ there are four tilings of the $7\times11$ rectangle. The $8\times12$ rectangle has even area and hence no tilings with one monomer. The count remains zero thereafter. Thus $n_0=8$ satisfies the original equality, while the first admissible threshold is 9. The [general threshold theorem](Sharp.md) gives the corresponding result for arbitrary $m$.

## Related literature

The fixed parameters in Conjecture 3 distinguish it from several other enumeration problems.

| Source | Parameters and result |
|---|---|
| [2013 preprint](https://arxiv.org/abs/1304.0070) and [2014 preprint](https://arxiv.org/abs/1403.4776) | Squares with the maximum number of monomers, including generation of tilings and refinement by the number of vertical dominoes. Here $m$ grows with $n$. |
| [Kimura and Higuchi, preprint](https://arxiv.org/abs/1509.05983) and [2016 journal article](https://doi.org/10.1142/S012918311650128X) | Monte Carlo estimates for rectangles and other regions, including growth at fixed aspect ratio. |
| [Aggarwal, Koley and Ram, 2026 preprint, p. 2](https://arxiv.org/pdf/2604.21852#page=2) | Cites the 2011 result on rational generating functions at fixed height. Both sides grow in Conjecture 3. |
| [Erickson, research note of 24 November 2026](https://alejandroerickson.com/2026/11/24/proving-my-leftover-phd-conjectures-with-ai-and-lean.html) | Reports work with AI and Lean on polynomials enumerating vertical dominoes in squares with $n$ monomers. The thesis discusses these polynomials after Conjecture 7.10. |

The literature review of 12 December 2026 covered journal and conference papers, theses, preprints, author pages and citations to the original paper through [Crossref](https://api.crossref.org/works/10.37236/596), [OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.37236/596) and [Semantic Scholar](https://www.semanticscholar.org/paper/e546388a508d6def484fcd80c99c7c5cbd31b97b). Within this corpus we found no subsequent proof or counterexample for the general rectangular statement and no general formula for the stable count.

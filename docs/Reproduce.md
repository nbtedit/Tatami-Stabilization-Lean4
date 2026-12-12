# Enumeration and figures

[Overview](../README.md) · [Proof in Lean](Formalization.md#check) · [Sources](Background.md) · [Gallery](../examples/Gallery.html)

With two monomers and side difference one, the number of tilings falls from 60 to 58 to 50 as the height increases from 5 to 7. In all three cases exactly 50 tilings have a single turn. The change in the total comes entirely from tilings with two turns.

![One tiling of each of three rectangles. Orange squares are monomers and dark dots mark turn centers.](../images/rooms.svg)

| Rectangle | One turn | Two turns | Total |
|---|---:|---:|---:|
| $5\times6$ | 50 | 10 | 60 |
| $6\times7$ | 50 | 8 | 58 |
| $7\times8$ | 50 | 0 | 50 |

The three totals appear in [Erickson's 2013 dissertation, p. 93, Table A.3](https://dspace.library.uvic.ca/server/api/core/bitstreams/5bf721b7-da73-49e0-8bea-e2235e25aa77/content#page=109). The [one-turn theorem](Proof.md#step-5) and [corner sum](Count.md#formula) explain why the count stays at 50 from height 7 onward. The [offline gallery](../examples/Gallery.html) contains all 168 tilings in the table. Download the HTML file and open it in a browser.

<a id="examples" name="examples"></a>

## Worked examples

The scripts use the Python standard library and were tested with Python 3.12. Run them from the repository root with assertions enabled.

~~~sh
python scripts/check_chapters.py
~~~

[check_chapters.py](../scripts/check_chapters.py) obtains each tiling by [filling the first vacant cell](../scripts/enumerate_tatami.py) and checking the tatami condition at each interior vertex. On a board with one turn, the script locates the two consecutive nonempty gaps of equal direction and reads the dividing value from the last positive and first negative signs on their common layer. The key $(a,b,h)$ retains the orientation even when the center is a monomer.

| Example | Comparison |
|---|---|
| [One turn](Tracks.md) and [two turns](Proof.md#step-4) | The $7\times8$ and $6\times7$ examples belong to sets of 50 and 58 tilings, respectively. The script checks the original gap directions and empty gaps in each diagram. |
| [Adjacent heights](Count.md#step-6-3) | For each of $7\times8$ and $8\times9$, the script reconstructs every group from its corner data and compares the set of tilings with the enumerated set. The map $a\mapsto1-a$ preserves all 24 group sizes. |
| [Fixed center $(7,3)$](Tracks.md#directions) | On the $11\times12$ rectangle, the vertical turn gives 16 tilings with four monomers. The horizontal turn gives four tilings with six monomers. |

For the two adjacent heights, ten groups have size one, eight have size two and six have size four. Thus $10+8\cdot2+6\cdot4=50$ at both heights.

## Extended enumeration

~~~sh
python scripts/stable.py
python scripts/verify.py
python scripts/verify.py --slow
python scripts/verify.py --show 2 1
~~~

[stable.py](../scripts/stable.py) computes stable counts by convolution. [verify.py](../scripts/verify.py) reconstructs the tilings from tracks and isolated strips. It verifies the pairings, monomer count and local tatami condition, checks for duplicate outputs and compares the complete set of one-turn tilings against direct enumeration. The last command displays the [two-turn construction](Sharp.md) for $m=2,d=1$.

The extended comparison takes $1\le m\le5$ and $0\le d\le5$. For each pair it considers five consecutive heights starting at $m+d+2+(d\bmod2)$ and keeps admissible heights at most 12. A separate check of the two-turn construction takes $1\le m,d\le24$ with at least one of $m,d$ even.

~~~text
Exact set comparison: 62 rooms, 10651 tilings
Two-turn witnesses: 432
~~~

The first total counts all tilings of the enumerated rectangles, including the two-turn examples below the stabilization bound.

## Regenerating the figures

The [shared figure style](../scripts/figure_style.py) defines the dark background, tile colors and typography for the SVGs and the offline gallery. Each SVG embeds its own styling. The gallery also works offline.

~~~sh
python scripts/gallery.py
python scripts/preview.py
python scripts/diagrams.py
python scripts/corner_figures.py
python scripts/route_figures.py
~~~

The enumerator stores rows from bottom to top. In a board string, `>`, `<`, `v` and `^` point to the partner on the right, left, above and below, respectively. The symbol `o` denotes a monomer.

| Source | Output |
|---|---|
| [gallery.py](../scripts/gallery.py), [preview.py](../scripts/preview.py) | [Gallery](../examples/Gallery.html), [three rectangles](../images/rooms.svg) |
| [diagrams.py](../scripts/diagrams.py) | [Pairings and arrows](../images/matching.svg), [junctions](../images/junctions.svg), [layers](../images/diagonals.svg), [four tilings](../images/choices.svg) |
| [corner_figures.py](../scripts/corner_figures.py) | [Local rule](../images/local-rule.svg), [normalization](../images/normalize.svg), [angle bisectors](../images/bisectors.svg) |
| [route_figures.py](../scripts/route_figures.py) | [Track partitions](../images/partitions.svg), [five cells in two partitions](../images/routes.svg), [shared layer](../images/join.svg), [compatibility at two turns](../images/overlap.svg) |

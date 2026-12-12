# Tilings with a prescribed turn

[Track partitions](Proof.md#step-2) · [Corner count](Count.md#step-6-1) · [Gallery](../examples/Gallery.html)

Of the 50 tilings of a $7\times8$ rectangle with two monomers, exactly four have a vertical turn at $P=(4,2)$. One choice reverses an isolated strip at the lower left. The other moves the monomer at the lower right to the opposite end of a track. These two operations commute.

![Tilings A to D differ in the three cells at each lower corner and agree on the gray region](../images/choices.svg)

## The two track partitions

In tiling A the cell coordinates $(X,Y)$ start at $(1,1)$ in the lower left. The arrows point to partners, and a circle marks a monomer.

~~~text
7   → ← → ← → ← → ←
6   ↓ → ← → ← → ← ↓
5   ↑ ↓ → ← → ← ↓ ↑
4   ↓ ↑ ↓ → ← ↓ ↑ ↓
3   ↑ ↓ ↑ ↓ ↓ ↑ ↓ ↑
2   ↓ ↑ ↓ ↑ ↑ ↓ ↑ ○
1   ↑ ○ ↑ → ← ↑ → ←

    1 2 3 4 5 6 7 8
~~~

The vertical dominoes in columns 4 and 5, rows 2 and 3, meet at the turn center $P$. The turn layer is $u=4+2=6$, the dividing value is $v=4-2=2$, and the direction is $h=0$.

Write $p=X+Y-1$ and $q=X-Y$. Track $t$ consists of the cells on $q=t$ and $q=t+1$, in order of increasing $p$. The turn separates two regions sharing layer 6. The incoming region uses tracks of odd index since $\alpha=(u-1+h)\bmod2=1$. The outgoing region uses tracks of even index.

![The same cells on track −2 in the even partition and on tracks −1 and −3 in the odd partition](../images/routes.svg)

The left panel highlights the part of track $-2$ between the left wall and layer 6. Its five cells

$$
(1,2),\ (1,3),\ (2,3),\ (2,4),\ (3,4)
$$

carry the arrows $\downarrow,\uparrow,\downarrow,\uparrow,\downarrow$. All five partners lie outside the highlighted segment. In the partition determined by the incoming gaps, the same cells belong in turn to tracks $-1,-3,-1,-3,-1$. Each partner now lies on the same track as its cell. The [full partition diagram](Proof.md#step-2) shows this for all nine dominoes internal to the region.

## Two independent choices

**Lower right.** Track 6 consists of $(7,1),(8,1),(8,2)$ on layers 7, 8 and 9. It lies entirely beyond the turn and belongs to the even partition there. Its horizontal and vertical edges provide the two possible matchings, leaving $(8,2)$ and $(7,1)$ respectively as monomers.

~~~text
    ○           ↓
  → ←         ○ ↑
~~~

**Lower left.** Gap 2 is empty. The cells $(1,1),(2,1),(1,2)$ on the first two layers form an isolated strip. Its two orientations give

~~~text
  ↓           ○
  ↑ ○         → ←
~~~

Normalization selects the vertical orientation on the left. In this orientation the monomer at $(2,1)$ is the first cell of track 1. That track reaches the turn, which fixes its matching by [equation (3)](Proof.md#step-3). The choice at this corner belongs to the orientation of the strip before normalization. Restoring it recovers either of the two patterns above.

For $d=1$, $a=v=2$, $b=w-u=2$ and $e=s=h=0$, the [corner rule (6)](Count.md#step-6-1) selects exactly two indices $r$.

| Corner | $(c,j)$ | Selected $r$ | Source of the choice |
|---|---|---|---|
| Lower left | $(2,0)$ | 2 | Isolated strip on layers 1 and 2 |
| Upper right | $(-1,0)$ | — | — |
| Lower right | $(2,0)$ | 2 | Whole track 6 |
| Upper left | $(-1,0)$ | — | — |

Each selected index exceeds 1. By [reconstruction](Count.md#step-6-2), the prescribed turn therefore contributes $2^2=4$ tilings, distinguished by their monomer positions.

| Tiling | Lower left | Lower right |
|---|---|---|
| A | $(2,1)$ | $(8,2)$ |
| B | $(1,2)$ | $(8,2)$ |
| C | $(2,1)$ | $(7,1)$ |
| D | $(1,2)$ | $(7,1)$ |

The following enumeration from the repository root recovers the four pairs directly from the local tatami condition.

~~~python
import sys
sys.path.insert(0, "scripts")
from enumerate_tatami import features, tiles

boards = list(tiles(7, 8, 2))
group = [z for z in boards if features(z, 8) == (("V", 4, 2),)]
assert len(boards) == 50 and len(group) == 4
for z in group:
    print(sorted((i % 8 + 1, i // 8 + 1) for i, c in enumerate(z) if c == "o"))
~~~

<a id="directions" name="directions"></a>

## Dependence on the turn direction

In the $11\times12$ rectangle, fix the center $P=(7,3)$ of the [bisector diagram](../images/bisectors.svg). Here $u=10$, $v=4$ and $(a,d-a,b,d-b)=(4,-3,2,-1)$. The center is a grid vertex, so $e=0$ and $s=h$. Changing the direction of the turn changes the parity selected at all four corners.

| Turn direction | VV | HH |
|---|---:|---:|
| Lower left $r$ | 4, 2 | 3, 1 |
| Upper right $r$ | 2 | 3, 1 |
| Lower right $r$ | 2 | 1 |
| Upper left $r$ | — | 1 |
| Monomers | 4 | 6 |
| Binary choices | 4 | 2 |
| Tilings | 16 | 4 |

For VV, the lower-left boundary condition and the turn prescribe opposite values of $\beta$ on tracks $0,1,2,3$. The incoming partition selects tracks 1 and 3, whose first cells lie on layers 2 and 4. The corresponding empty gaps isolate layers 1 and 2 as one strip of three cells, and layers 3 and 4 as a second strip of seven cells. Both strips admit either orientation.

For HH, the incoming partition selects tracks 0 and 2, giving $r=1,3$ at the lower left. Every other corner also contributes $r=1$. Four of the six monomers thus occupy corner cells and have fixed positions. The two remaining monomers give four tilings. The two columns describe different values of $m$.

[Direct enumeration](../scripts/check_chapters.py) verifies both families. The Lean arguments for reading and reconstructing the tracks appear in [Tracks.lean](../Tatami/Tracks.lean) and [TrackBuild.lean](../Tatami/TrackBuild.lean). [Strips.lean](../Tatami/Strips.lean) identifies the reversible strips.

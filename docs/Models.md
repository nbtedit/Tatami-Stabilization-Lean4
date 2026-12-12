# Pairings, arrows and diagonal layers

[Stabilization theorem](../README.md) · [Proof](Proof.md#step-1) · [Lean correspondence](Formalization.md#steps)

A tatami tiling has two useful descriptions. A pairing of the cells gives a finite set of objects to count. Arrows to the paired cells turn the condition at each interior vertex into an ordering along a diagonal. The following $4\times5$ tiling illustrates the passage between them.

![One tiling with nine dominoes and two monomers, with its partner labels and arrows](../images/matching.svg)

## The partner map

Write $f(z)$ for the partner of cell $z$. A domino exchanges its two cells, and a monomer fixes its cell. Thus $f$ is an involution,

$$f(f(z))=z,$$

and each nonfixed cell shares an edge with its image. Conversely, the orbits of any such involution partition the grid into monomers and dominoes. In the middle panel the two cells labelled B form a single orbit of length two. S and T are the two fixed points. The letters identify the orbits within the illustration and carry no weight in the count.

In the [finite model](../Challenge.lean) cells have zero-based row and column indices $(i,j)$, with the bottom row first. The arrow diagram uses one-based column and row coordinates $(X,Y)=(j+1,i+1)$. At each cell draw an arrow to its partner, or a dot at a fixed point.

| Cell | $(i,j)$ | $(X,Y)$ | Arrow |
|---|---|---|---|
| Left B | $(0,1)$ | $(2,1)$ | $\rightarrow$ |
| Right B | $(0,2)$ | $(3,1)$ | $\leftarrow$ |
| Lower D | $(1,1)$ | $(2,2)$ | $\uparrow$ |
| Upper D | $(2,1)$ | $(2,3)$ | $\downarrow$ |
| S | $(0,4)$ | $(5,1)$ | $\cdot$ |

The four cells incident to an interior vertex belong to four distinct tiles exactly when none of the four edges of the corresponding $2\times2$ block joins a pair. Thus the tatami condition requires a complete domino in every such block.

![The central vertex of a two-by-two block with zero, one or two complete dominoes](../images/junctions.svg)

The arrow at each cell recovers its partner uniquely. In Lean the arrow function also takes arguments outside the rectangle. Assigning the value `single` to all exterior positions gives a unique extension, and the monomer count ranges over the rectangle itself. [`Tatami.Matching.equiv` and `Tatami.Matching.count`](../Tatami/Matching.lean) establish the bijection and equality of counts.

## The diagonal order

A cell with center $(x,y)=(X-\tfrac12,Y-\tfrac12)$ has diagonal coordinates

```math
\begin{aligned}
p&=x+y=X+Y-1=i+j+1,\\
q&=x-y=X-Y=j-i.
\end{aligned}
```

On layer $p$, read the cells in order of increasing $q$, from upper left to lower right. Each step increases $q$ by two. An arrow pointing right or down increases $q$ and receives the sign $+$. An arrow pointing left or up receives the sign $-$. A monomer receives $0$.

![Layer 4 and the ordered lists of arrows, signs and gap directions for the same tiling](../images/diagonals.svg)

The highlighted layer contains G, D, E and C in that order. Their arrows give

$$
\downarrow\quad\downarrow\quad\uparrow\quad\uparrow
\qquad\longmapsto\qquad +\quad+\quad-\quad- .
$$

Consecutive cells on a layer are the upper-left and lower-right corners of a $2\times2$ block. A domino lies inside this block precisely when the first cell has sign $+$ or the second has sign $-$. Once a zero or a minus occurs, every subsequent sign must therefore be a minus. This is the ordering proved by [`Diagonal.local_iff` and `Diagonal.ordered`](../Tatami/Diagonal.lean).

Gap $p$ lies between layers $p$ and $p+1$. In the figure the successive gaps have directions

$$
\mathrm V,\ \mathrm H,\ \mathrm V,\ \mathrm V,\ \mathrm H,\ \mathrm V,\ \varnothing .
$$

G and D cross gap 3 vertically. E and C cross gap 4 vertically as well. These consecutive vertical crossings give a **turn** at layer $u=4$. The last plus and first minus have $q=-1$ and $q=1$, so the dividing value is $v=0$. The turn center $((u+v)/2,(u-v)/2)=(2,2)$ is the common vertex of the four cells covered by D and E. At the far corner gap 7 is empty, leaving T alone on layer 8.

[The proof](Proof.md#step-1) extends this description to arbitrary rectangles. The [figure generator](../scripts/diagrams.py) selects the illustrated tiling by direct enumeration.

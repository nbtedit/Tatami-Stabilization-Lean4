# Stabilization of rectangular tatami tilings

**Abstract.** We prove Conjecture 3 of Erickson, Ruskey, Woodcock and Schurch. For fixed $m\ge1$ and $d\ge0$, the number of tatami tilings of an $n\times(n+d)$ rectangle with $m$ monomers is constant on the admissible heights $n\ge m+d+4$. We partition each region of alternating domino directions into parallel zigzag paths. At a turn, where the partition changes, a single point determines the matching along the shared diagonal. Consecutive turns are at least $n-1$ units apart horizontally, and a tiling with exactly two turns requires at least $n-d-3$ monomers. These bounds force a unique turn in the stated range. Summing over its position, orientation and the choices at the four corners gives a formula invariant under enlargement.

A **tatami tiling** of a rectangular grid consists of unit squares (monomers) and $1\times2$ or $2\times1$ rectangles (dominoes), with no four tiles meeting at a point. Equivalently, every $2\times2$ block contains a domino. Write $T(n,w,m)$ for the number of tilings with exactly $m$ monomers. We distinguish positions on the grid and regard tiles of the same shape as indistinguishable.

**Stabilization theorem.** Fix integers $d\ge0$ and $m\ge1$. A height $n$ is *admissible* if $n(n+d)\equiv m\pmod2$. Put $N=m+d+4$. For every admissible $n\ge N$,

$$
T(n,n+d,m)=T(N,N+d,m).
$$

This gives the threshold required by [Conjecture 3, §4.1, p. 19](https://www.combinatorics.org/Volume_18/PDF/v18i1p109.pdf#page=19). The [Lean statement](../Challenge.lean) counts tilings as involutions on the cells. A fixed point represents a monomer and a transposition exchanges adjacent cells. Drawing an arrow from each cell to its partner and a dot at each fixed point gives the [arrow representation](Models.md).

Throughout the proof $w=n+d$ and $L=n+w$. We establish the structure of the tilings in §§1–5. [Section 6](Count.md) enumerates them and proves the theorem.

<a id="step-1" name="step-1"></a>

## 1. Diagonal layers and turns

Take the lower left corner as the origin. A cell in column $X$ and row $Y$, numbered from 1, has center $(x,y)=(X-\tfrac12,Y-\tfrac12)$. Set

$$p=x+y,\qquad q=x-y.$$

The cells of **layer** $p$ lie on a descending diagonal. Read in increasing $q$, they run from upper left to lower right in steps of 2. The layers are numbered $1,\ldots,L-1$. Each domino crosses one **gap**, the interval between consecutive layers $p$ and $p+1$. In the direction of increasing $p$ it crosses to the right (H) or upwards (V).

**Layer order.** Assign the sign $+$ to an arrow pointing right or down, $-$ to one pointing left or up, and $0$ to a monomer. Two consecutive cells in a layer are the upper left and lower right cells of a $2\times2$ block. A domino lies in that block precisely when the former cell has sign $+$ or the latter has sign $-$. Thus a negative sign forces every subsequent sign to be negative, and a positive sign forces every preceding sign to be positive. A zero admits only positive signs before it and negative signs after it. The tatami condition is therefore equivalent to the following order on each layer, with either run possibly empty.

```math
+\cdots+\quad(\text{optional }0)\quad-\cdots- . \qquad\text{(1)}
```

All dominoes crossing a given gap have the same direction. Indeed, if an H and a V crossed it, the H would start to the left of the V by (1). Its rightward step either reaches the same cell as the V or ends strictly to its left. The first case violates the matching condition, the second gives a negative sign before a positive sign on the next layer.

![Layer 4 of a 4 by 5 tiling, with signs and crossing directions for all eight layers](../images/diagonals.svg)

*Figure 1.* The highlighted layer reads $++--$. Gaps 3 and 4 both carry vertical dominoes. Gap 7 is empty.

**Turns.** A layer $u$ is a turn if gaps $u-1$ and $u$ are both nonempty and have the same direction. An HH turn has a run of right arrows followed by a run of left arrows. At a VV turn these are down and up arrows, respectively. Both runs are nonempty, with at most a monomer between them. Let $v$ be the midpoint of the $q$-coordinates of the last positive and first negative cells. The turn has center

```math
P=(x,y)=\left(\frac{u+v}{2},\,\frac{u-v}{2}\right),\qquad e=(u+v)\bmod2 .
```

For $e=0$ the two cells are consecutive and their dominoes form a $2\times2$ square. For $e=1$ the intervening cell is a monomer at $P$. These are the bidimer and vortex of [Erickson et al., Figs. 5–6](https://www.combinatorics.org/Volume_18/PDF/v18i1p109.pdf#page=5). In the first case the center is an interior grid vertex. In the second, the central cell has a diagonal neighbor on either side. Hence the distance from $P$ to each wall is at least $1+e/2$.

**Normalization.** Let $c_p$ count the dominoes crossing gap $p$, and let $e_p\in\lbrace 0,1\rbrace$ count the monomers on layer $p$. Counting its cells gives

```math
\begin{gathered}
c_{p-1}+c_p=\ell_p-e_p,\\
\ell_p=\min(p,n,L-p),\qquad c_0=c_{L-1}=0.
\end{gathered} \qquad\text{(2)}
```

Suppose $m<n-1$. Every gap $n-1\le p\le w$ is nonempty. To see this, put $C_0=0$ and $C_j=\ell_j-C_{j-1}$. Subtracting (2) yields

$$
C_p-c_p=\sum_{j=1}^{p}(-1)^{p-j}e_j\le\sum_{j=1}^{p}e_j .
$$

On the increasing part of the layer profile, $C_j=\lceil j/2\rceil$. On the plateau it alternates between $\lfloor n/2\rfloor$ and $\lceil n/2\rceil$. If $c_p=0$ in the indicated interval, the first $p$ layers contain at least $\lfloor n/2\rfloor$ monomers. A half-turn sends gap $p$ to gap $L-1-p$ in the same interval, giving the same bound for the remaining layers. This would imply $m\ge2\lfloor n/2\rfloor\ge n-1$.

Now suppose $1\le p<n-1$ and $c_p=0$. Since $c_{p-1}\le p-1$ and $e_p\le1$, equality in (2) forces $c_{p-1}=p-1$ and $e_p=1$. For $p=1$ the corner cell is a monomer. For $p\ge2$ the preceding layer is exhausted, so $c_{p-2}=0$ and the two layers $p-1,p$ form an **isolated strip**. Every cell of the shorter layer pairs into the longer one. Both uniform directions are possible, leaving a monomer at opposite ends of the longer layer. Both satisfy (1). Iteration partitions the corner into such strips and possibly a single corner cell. The upper right corner follows by a half-turn.

Consequently the nonempty gaps adjacent to another nonempty gap form a single interval containing $[n-1,w]$. Keep their directions. Extend the direction at each end alternately out to the corresponding corner, including the exterior gaps $0,L-1$. Give empty gaps the indicated labels and reorient each isolated strip accordingly, recording its original direction.

This normalization preserves all $c_p,e_p$ and all turns. The empty gaps locate the strips, and their recorded directions restore the original tiling. An isolated corner cell carries no choice.

**Regions.** The turn layers $u_1<\cdots<u_k$ divide the normalized board into the regions

```math
p\le u_1,\qquad u_i\le p\le u_{i+1}\quad(1\le i \lt k),\qquad p\ge u_k .
```

With no turns the board is a single region. Consecutive regions share a layer. Each gap belongs to exactly one region. Within each region the prescribed labels alternate. We call a cell off the turn layers *ordinary*.

<a id="step-2" name="step-2"></a>

## 2. The zigzag partition

For $t\in\mathbb Z$, the **track** of index $t$ consists of the cells on $q=t$ and $q=t+1$, in increasing order of $p$. Since $p+q$ is odd, successive steps go alternately right and up. Each cell lies on tracks $q-1$ and $q$. Thus the tracks of even index partition the board, as do the tracks of odd index. Restrict either partition to a region by intersecting its tracks with that region.

**Lemma 1.** The alternating gap labels of a region determine a unique choice of track parity. Each domino crossing a gap of the region lies on one of the selected tracks. On any such track segment containing an edge, the occupation of one edge determines the matching along the segment.

**Proof.** Across gap $p$ a track steps right if $p+t$ is odd and up if it is even. Compatibility with H requires $t\equiv p-1\pmod2$, and compatibility with V requires $t\equiv p\pmod2$. Incrementing $p$ and exchanging H with V leave the required parity unchanged.

At an ordinary cell with adjacent gap labels HV, the possible partners are to the left and above. Both have transverse coordinate $q-1$, so both lie on the selected track $q-1$. For VH the possible partners lie below and to the right, both on track $q$. At a wall the corresponding missing neighbor drops out. The same parity rule assigns each edge incident to a shared layer to the track of its own region.

![Two partitions of the same triangular region. The tracks of odd index contain all nine internal dominoes.](../images/partitions.svg)

*Figure 2.* The region $p\le6$ of a $7\times8$ tiling has gap labels VHVHV. The nine internal pairs lie on tracks of odd index. Two arrows continue into the next region and the open circle denotes a monomer.

Take two consecutive candidate edges on a selected track. They are adjacent sides of a $2\times2$ block. Each of the other sides has the wrong direction for its gap. The tatami condition requires at least one of the candidate edges, and their common cell permits at most one. Hence consecutive occupation indicators satisfy $z_i+z_{i+1}=1$. Since horizontal and vertical edges alternate, the quantity

```math
\beta=\begin{cases}
z_i & \text{on a horizontal edge},\\
1-z_i & \text{on a vertical edge}
\end{cases}
```

is constant along the segment. Thus $\beta=1$ selects the horizontal edges and $\beta=0$ the vertical ones. $\square$

**Endpoints.** For the full track in the rectangle, the cell inequalities $1\le p+q\le 2w-1$ and $1\le p-q\le 2n-1$ give the first and last layers

$$
A(t)=\max(-t,t+1),\qquad Z(t)=\min(2n+t,2w-t-1).
$$

Indeed, for each $A\le p\le Z$ the unique choice is $q=t$ if $p+t$ is odd, and $q=t+1$ otherwise. The track has cells in $[A,Z]$ and edges in $[A,Z)$. Its nonempty ranges are

| Index $t$ | $A$ | $Z$ | Number of cells |
|---|---:|---:|---:|
| $-k,\ 1\le k\le n$ | $k$ | $2n-k$ | $2(n-k)+1$ |
| $0\le t<d$ | $t+1$ | $2n+t$ | $2n$ |
| $d+k-1,\ 1\le k\le n$ | $d+k$ | $L-k$ | $2(n-k)+1$ |

Write $[E]$ for the indicator of a statement $E$. At a natural endpoint off a turn layer, the incident edge, if present, is the sole possible match. The first edge is vertical for $t<0$ and horizontal for $t\ge0$. The last edge is horizontal for $t<d$ and vertical for $t\ge d$. The required bits at the two ends are therefore $[t\ge0]$ and $[t<d]$, respectively.

On a selected complete track of odd length disjoint from the turn layers, the two requirements are opposite. Exactly one endpoint is a monomer. Either endpoint may be chosen if the track has more than one cell. A singleton contributes one monomer and no bit. A segment consisting of a single cell on a turn layer is governed by the joining rule below.

<a id="step-3" name="step-3"></a>

## 3. The matching across a turn

Write $h=1$ for an HH turn and $h=0$ for VV. At a turn $(u,v)$, gaps $u-1$ and $u$ have the same direction. Lemma 1 therefore gives opposite track parities in the incoming and outgoing regions,

$$
\alpha=(u-1+h)\bmod2,\qquad 1-\alpha .
$$

The two regions share every cell of layer $u$. A single integer $v$ determines how this entire layer is divided between them.

**Lemma 2.** On the selected tracks, the bits on the incoming and outgoing edges of a turn, wherever those edges exist, are

```math
\boxed{\beta_{\mathrm{in}}=[t\ge v],\qquad \beta_{\mathrm{out}}=[t \lt v].} \qquad\text{(3)}
```

**Proof.** The layer signs and the common direction prescribe the following partners.

| Turn | $q<v$ | $q=v$ if present | $q>v$ |
|---|---|---|---|
| HH | Right, outgoing | Monomer | Left, incoming |
| VV | Down, incoming | Monomer | Up, outgoing |

A horizontal step runs from $q=t$ to $q=t+1$. At an HH turn an outgoing edge is used for $t<v$, and an incoming edge for $t+1>v$, equivalently $t\ge v$. A vertical step runs from $q=t+1$ to $q=t$. At a VV turn an outgoing edge is used for $t+1>v$, and an incoming edge for $t<v$. On vertical edges $\beta$ records nonoccupation, giving the same formulas. $\square$

![Incoming and outgoing edges for a vertical and a horizontal turn at the same center](../images/join.svg)

*Figure 3.* The horizontal coordinate is $q$. The dark row represents layer $u=6$, with $v=2$ between the cells labeled 1 and 3. Solid edges are occupied. Track $t=2$ is outgoing in the upper diagram and incoming in the lower one.

**Gluing.** Conversely, prescribe the regions and their alternating gap directions, exchanging track parity at each turn. Assume that the centers satisfy the wall bounds of §1. Assign one bit to each segment containing an edge, subject to (3) at each turn. A segment joining two turns must receive the same value at both ends. This compatibility condition suffices to glue the matchings.

An ordinary cell is incident to at most one occupied edge by alternation. At a turn the table assigns each cell off the center to exactly one side. For $q<v$ the cell is above and to the left of the center, so both its right and lower neighbors exist by the wall bounds. The case $q>v$ is symmetric. The bounds also ensure a cell on each side of the division. A one-cell segment at the shared layer needs no separate assignment.

Place a monomer at each unmatched cell. A $2\times2$ block whose two gaps belong to the same region has two consecutive sides on a selected track, exactly one of them occupied. In a block straddling a turn, the two cells on the shared layer satisfy (1) by the table. Thus the resulting tiling satisfies the tatami condition.

<a id="step-4" name="step-4"></a>

## 4. Separation of consecutive turns

**Lemma 3.** Let $P_i=(x_i,y_i)$ be the centers of consecutive turns, with $u_1<u_2$. Then $x_2-x_1\ge n-1$.

A track spans the intervening region precisely when $A(t)\le u_1$ and $Z(t)\ge u_2$. These two conditions give the integer intervals

$$
I=[-u_1,u_1-1],\qquad J=[u_2-2n,2w-u_2-1].
$$

For each $t\in I\cap J$ of the selected parity, the outgoing bit at the first turn must equal the incoming bit at the second. Hence

```math
[t \lt v_1]=[t\ge v_2]. \qquad\text{(4)}
```

![Two turns in a 6 by 7 rectangle and the interval test for tracks spanning the intervening region](../images/overlap.svg)

*Figure 4.* The VV turns at $(1,4)$ and $(6,2)$ have $(u_i,v_i)=(5,-3),(8,4)$. Here $I=[-5,4]$, $J=[-4,5]$, and the gaps VHV select $-3,-1,1,3$. All four tracks have bit 0. At either extreme of the intersection, $-4$ or $4$, the prescriptions disagree. Both indices are even. The centers are five units apart horizontally, although the layer indices differ by three.

**Proof of Lemma 3.** The wall bounds $2\le u_i+v_i\le2w-2$ and $2\le u_i-v_i\le2n-2$ imply

$$
[v_1-2,v_1+1]\subseteq I,\qquad [v_2-2,v_2+1]\subseteq J .
$$

Suppose $v_1\le v_2$. Indices below $v_1$ or at least $v_2$ violate (4). If the left endpoint of $J$ were at most $v_1-2$, then $v_1-2,v_1-1$ would both belong to $I\cap J$. One of these consecutive integers has the selected parity. Likewise, if the right endpoint of $I$ were at least $v_2+1$, the intersection would contain both $v_2,v_2+1$. We obtain $u_2-2n\ge v_1-1$ and $u_1-1\le v_2$.

For the reverse order $v_2\le v_1$, the pairs $v_2-2,v_2-1$ and $v_1,v_1+1$ similarly force $-u_1\ge v_2-1$ and $2w-u_2-1\le v_1$. Together these give $2(y_2-y_1)=(u_2+v_1)-(u_1+v_2)\ge 2w-2$, impossible since $1\le y_i\le n-1$ and $n\le w$. Thus

```math
\begin{gathered}
u_2\ge2n+v_1-1,\qquad v_2\ge u_1-1,\\
x_2-x_1=\frac{(u_2+v_2)-(u_1+v_1)}2\ge n-1.
\end{gathered} \qquad\text{(5)}
```

$\square$

<a id="step-5" name="step-5"></a>

## 5. The one-turn theorem

**Proposition.** If $n\ge m+d+4$, every tiling counted by $T(n,n+d,m)$ has exactly one turn.

**Proof.** Normalize the tiling as in §1. With no turn, a single track parity applies throughout. The two ranges $[-n,0)$ and $[d,w)$ each contain at least $\lfloor n/2\rfloor$ selected complete tracks of odd length. Each contributes a monomer, giving $m\ge2\lfloor n/2\rfloor\ge n-1$.

Three consecutive turns would, by Lemma 3, require width at least $1+2(n-1)+1=2n$, including the margins to the two walls. Both bounds contradict $n\ge m+d+4$.

It remains to count the monomers required by two turns. By (5) and the wall bounds,

$$
x_1+(w-x_2)\le d+1,\qquad 2n+1\le u_1+u_2\le2w-1 .
$$

Consider the following four sets of tracks, taking in each interval the parity selected in the indicated region. A reversed interval is empty.

| Region | Track indices | Monomer on each track |
|---|---|---|
| Between the turns | $[-n,-u_1)$ | One end of a complete track of odd length |
| Before the first turn | $[v_1,0)$ | The first cell |
| Between the turns | $[2w-u_2,w)$ | One end of a complete track of odd length |
| After the second turn | $[d,v_2)$ | The last cell |

In the first row $A=-t>u_1$ and $Z=2n+t<2n-u_1<u_2$. Each selected track lies entirely between the turns and has odd length, so it contributes one monomer. In the second row $A=-t\le-v_1\le u_1-2$ and $Z=2n+t\ge2n+v_1\ge u_1+2$. The incoming bit at the first turn is 1 by (3), whereas the first edge is vertical. Thus the first cell is a monomer. A half-turn sends $(u,v,t)$ to $(L-u,d-v,d-1-t)$ and gives the last two rows.

The first two intervals are disjoint since $-u_1<v_1$, and the last two are disjoint by rotation. The first two have negative indices and the last two have indices at least $d$. Every monomer counted lies on an ordinary layer, where the selected track is unique. An integer interval $[a,b)$ contains at least $(b-a-1)/2$ integers of either parity, a bound that also holds when $b\le a$. Summing and applying (5) gives

```math
\begin{aligned}
2m&\ge (n-u_1)-v_1+(u_2-w)+(v_2-d)-4\\
&=(u_2+v_2)-(u_1+v_1)-2d-4\\
&\ge2(n-d-3).
\end{aligned}
```

This would require $m\ge n-d-3\ge m+1$. Hence exactly one turn remains. $\square$

Its two incident gaps lie in the unchanged part of the tiling. The original tiling therefore determines $u$, the direction $h$, and the unique sign boundary $v$. These are the parameters of the [four-corner enumeration in §6](Count.md).

[Proof and Lean declarations](Formalization.md#steps) · [Worked example](Tracks.md) · [Project overview](../README.md)

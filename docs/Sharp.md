# The first admissible height of stabilization

[Stabilization](../README.md) · [Four-corner formula](Count.md#formula) · [Existence criterion](Existence.md)

Fix $d\ge1$ and $m\ge1$. Call $n$ *admissible* if $n(n+d)\equiv m\pmod2$. Assume that admissible heights exist, so $d$ and $m$ are not both odd. Write $S_d(m)$ for the stable count.

**Theorem.** The first admissible height from which every admissible rectangle has $S_d(m)$ tilings is

$$\boxed{N=m+d+4.}$$

The decisive rectangle is the one immediately preceding $N$ among admissible heights. Its single-turn tilings already account for the entire stable count. We construct an additional tiling whose two turns attain the minimum horizontal separation.

## A tiling at the preceding height

Put $\delta=d\bmod2$ and take

$$n=m+d+2+\delta,\qquad w=n+d.$$

When $d$ is even, admissible heights differ by two. When $d$ is odd, $m$ is even and all heights are admissible. Thus $n$ is the preceding admissible height in both cases. Since $n\ge m+d+2$, the [single-turn formula (7)](Count.md#formula) counts precisely $S_d(m)$ single-turn tilings at this height.

Set $\ell=(d+\delta)/2$ and $P=2\ell+1$. Place two vertical turns at the lattice points

$$
(x_1,y_1)=(\ell,\ell+1),\qquad
(x_2,y_2)=(\ell+n-1,n-\ell-1).
$$

Both points are interior since $1\le\ell\le d$ and $n=P+m+1\ge P+2$. Their horizontal separation is $n-1$, attaining [bound (5)](Proof.md#step-4). In the coordinates $u=x+y,\ v=x-y$, the two turns are

$$
(u_1,v_1)=(P,-1),\qquad (u_2,v_2)=(2n-2,P-1).
$$

Choose even, odd, then even track indices in the three successive regions. For a candidate edge of track $t$ across gap $p$, use the following rule. A segment with $\beta=1$ uses its horizontal edges, and one with $\beta=0$ uses its vertical edges.

| Gap $p$ | Selected indices $t$ | Condition for $\beta=1$ |
|---|---|---|
| $p<P$ | even | $t\ge0$ |
| $P\le p<2n-2$ | odd | $t<-1$ or $t\ge P-1$ |
| $p\ge2n-2$ | even | $t<d$ |

Because $P$ is odd and $2n-2$ is even, both changes of parity give vertical crossings on either side of the turn. We verify the [joining conditions (3)](Proof.md#step-3).

- At the first turn the incoming even tracks require $\beta=[t\ge-1]=[t\ge0]$. An outgoing odd track has $t\le P-1$, hence $t<P-1$ since $P-1$ is even. Its value is $[t<-1]$.
- At the second turn an incoming odd track has $t\ge u_2-2n=-2$, hence $t\ge-1$. Its value is $[t\ge P-1]$. Outgoing even tracks require $[t<P-1]=[t<d]$, since $P-1$ is the least even integer at least $d$.

In particular, the tracks spanning the middle region have odd indices in $[-2,P-1]$, so both ends prescribe $\beta=0$. The joining rule gives a legal tiling on placing a monomer in every unmatched cell.

## The monomer count

Both centers are lattice points. Any monomer must lie at a natural endpoint of a selected track. Recall the [endpoint conditions](Proof.md#step-2). For track $t$, the first and last layers are

$$
A=\max(-t,t+1),\qquad Z=\min(2n+t,2w-t-1).
$$

At an ordinary first cell the required bit for a match is $[t\ge0]$, and at an ordinary last cell it is $[t<d]$. For a singleton track these requirements are opposite, so the table counts its single monomer once.

Every track satisfies $A\le w<2n-2$ and $Z\ge n>P$. Thus the first region contains no natural last cell and the third contains no natural first cell. The table meets all endpoint requirements in those regions.

It remains to count the mismatches on odd tracks in the middle region. Its ordinary layers satisfy $P<p<2n-2$.

- A first cell is in these layers exactly when $A>P$, equivalently $t<-P$ or $t\ge P$. Both ranges have $\beta=1$, so the mismatches are the odd indices in $[-n,-P)$.
- A last cell is in these layers exactly when $Z<2n-2$, equivalently $t<-2$ or $t\ge 2d+2$. Again both ranges have $\beta=1$, so the mismatches are the odd indices in $[2d+2,w)$.

The first interval has length $m+1$ and ends just before an odd integer. The second has length $m+\delta$ and starts at an even integer. The number of monomers is therefore

$$
\left\lfloor\frac{m+1}{2}\right\rfloor+
\left\lfloor\frac{m+\delta}{2}\right\rfloor=m,
$$

where $\delta=1$ implies that $m$ is even. The two-turn tiling contributes in addition to the $S_d(m)$ single-turn tilings. Hence $T(n,w,m)>S_d(m)$ at the preceding admissible height. Together with [stabilization](../Tatami/Final.lean) at $N$, this proves the theorem. $\square$

The function `sharp` in [verify.py](../scripts/verify.py) implements the construction. [Separation.extremal_parameters](../Tatami/Separation.lean) verifies the center bounds, compatibility of the common tracks and the endpoint arithmetic in Lean.

## The threshold in the original quantifiers

[Conjecture 3](../Challenge.lean) requires admissibility of the varying height but allows any positive reference height $N_0$. Its equality uses $T(N_0,N_0+d,m)$ on the right. The preceding strict inequality forces $N_0>n$ whenever admissible heights exist.

For odd $d$ the next height is $N$. For even $d$, the intermediate height $N-1$ has the wrong area parity, hence count zero. By the [existence criterion](Existence.md), it qualifies precisely when $S_d(m)=0$, or equivalently when $m<d-2$. Thus the least positive reference height is $N-1$ in this case and $N$ in all other cases with admissible heights. For example, with $m=1,d=4$, the $7\times11$ rectangle has four tilings and every height from $8$ onwards has count zero. The first admissible stable height is $9$.

If $d$ and $m$ are both odd, no height is admissible and every positive reference height satisfies the implication.

# 6. Four-corner enumeration

[Sections 1–5](Proof.md) · [The Lean correspondence](Formalization.md#steps)

A single turn leaves two kinds of choices. On a selected track disjoint from the turn layer, either endpoint can carry the monomer. An isolated strip can be restored in either direction. These choices belong to different pairs of opposite corners.

![Four tilings with a common vertical turn at (4,2) and two independent binary choices](../images/choices.svg)

*Figure 5.* Four tilings of a $7\times8$ rectangle with the same vertical turn. The change from A to B reverses the lower left strip. The change from A to C moves the monomer to the other end of track 6. Both changes together give D.

Write $T_1(n,w,m)$ for the number of tilings with one turn. Throughout §§6.1–6.2 we assume $w=n+d$, $d\ge0$, $m\ge1$ and $n\ge m+d+2$. In §6.3 we apply the [one-turn theorem](Proof.md#step-5) at $n\ge m+d+4$.

<a id="step-6-1" name="step-6-1"></a>

## 6.1. The monomers of a normalized tiling

Let $P=(x,y)$ be the center of the turn. Introduce the signed offsets

$$
a=v=x-y,\qquad b=w-u=w-x-y .
$$

The four angle bisectors of the rectangle have equations $x-y=0,d$ and $x+y=w,n$. The corresponding offsets are $a,d-a,b,d-b$. The perpendicular distance to the line of offset $c$ is $|c|/\sqrt2$.

![The four angle bisectors and their signed offsets for a turn at (7,3) in an 11 by 12 rectangle](../images/bisectors.svg)

*Figure 6.* The offsets at $P=(7,3)$ in an $11\times12$ rectangle are $4,-3,2,-1$, respectively. The shaded half-planes indicate the positive sides.

As in [§3](Proof.md#step-3), let $h=1$ for HH and $h=0$ for VV. Put

```math
\begin{aligned}
e&=(u+v)\bmod2,\\
s&=(h+e)\bmod2,\\
\alpha&=(u-1+h)\bmod2.
\end{aligned}
```

The center contributes $e$ monomers. Track indices before and after the turn have parity $\alpha$ and $1-\alpha$, respectively. Thus any given index is selected on at most one side.

**Location of the turn.** We first show $d<u<2n$. If $u\le d$, the tracks with indices in $[-n,-d)$ and $[d,w)$ start strictly after the turn. Each selected track in these intervals is complete and has odd length. Together they require at least

$$
\lfloor(n-d)/2\rfloor+\lfloor n/2\rfloor\ge n-d/2-1>m
$$

monomers. A half-turn replaces $u$ by $n+w-u$ and excludes $u\ge2n$ by the same argument. Every track of even length, indexed by $0\le t<d$, therefore meets layer $u$, since its endpoints have layers $t+1$ and $2n+t$.

**Tracks incident to the turn.** Use the endpoint conditions of [§2](Proof.md#step-2) and the joining rule (3). At an ordinary endpoint, a monomer occurs precisely when the bit required for a match differs from the bit prescribed at the turn.

| Corner | Endpoint requires | Turn prescribes | Indices in conflict | Parity |
|---|---|---|---|---|
| Lower left | $[t\ge0]$ | $[t\ge a]$ | $[\min(0,a),\max(0,a))$ | $\alpha$ |
| Upper right | $[t<d]$ | $[t<a]$ | $[\min(d,a),\max(d,a))$ | $1-\alpha$ |

For every index in the first row the track satisfies $A<u\le Z$. Indeed, if $0\le t<a$, then $A=t+1\le a\le u-2$, while $2n+t>u$ and $2w-t-1\ge2w-a\ge u$. If $a\le t<0$, then $A=-t\le-a\le u-2$ and $Z=2n+t\ge2n+a\ge u$. These inequalities follow from the wall bounds and $u<2n$. Thus each conflict occurs on a segment with a genuine first edge.

Index these monomers by $r=A$. Since $\alpha\equiv a+1+s\pmod2$, the range is $1\le r\le|a|$, with $r=t+1\equiv a+s$ for $a>0$ and $r=-t\equiv a+s+1$ for $a<0$. Rotation through a half-turn sends $(u,a,t)$ to $(L-u,d-a,d-1-t)$ and preserves $h,e,s$. This gives the second row, with $A\le u<Z$, $r=L-Z$, and $a$ replaced by $d-a$.

**Tracks disjoint from the turn layer.** At the lower right put $t=w-r$, $1\le r\le n$. The track occupies the layers $[w-r+1,w+r-1]$ and has $2r-1$ cells. It misses layer $u$ precisely for $1\le r\le|b|$. For $b>0$ the track follows the turn, so $r\equiv w-(1-\alpha)\equiv b+h$. For $b<0$ it precedes the turn, so $r\equiv w-\alpha\equiv b+h+1$. Rotation gives the upper left indices $t=-n+r-1$ with $b$ replaced by $d-b=u-n$. The bound $d<u<2n$ ensures that both ranges fit in the rectangle.

**The corner rule.** Assign the following pair $(c,j)$ to each corner.

| Lower left | Upper right | Lower right | Upper left |
|---|---|---|---|
| $(a,s)$ | $(d-a,s)$ | $(b,h)$ | $(d-b,h)$ |

In each corner the monomers are indexed by the integers

```math
1\le r\le |c|,\qquad r\equiv c+j+[c \lt 0]\pmod2. \qquad\text{(6)}
```

Indeed, every ordinary monomer has a unique selected track. Tracks meeting the turn belong to opposite parities on its two sides. Tracks disjoint from the turn layer have odd length and fall into the disjoint ranges $t<0$ and $t\ge d$. Each listed track contributes one ordinary monomer, including a singleton. This accounts for all monomers except the possible one at the center.

The indices in (6) run down by twos from $c-j$ for $c>0$, and from $-c-1+j$ for $c<0$. There are none for $c=0$. Set

```math
\begin{aligned}
k_j(c)&=\max(c-j,j-1-c),\\
M_j(c)&=\left\lceil k_j(c)/2\right\rceil,\\
D_j(c)&=\left\lfloor k_j(c)/2\right\rfloor.
\end{aligned}
```

The number of indices is $M_j(c)$, of which $D_j(c)$ exceed 1. Summing over the four corners, counted with multiplicity, gives the necessary condition

$$m=e+\sum M_j(c).$$

<a id="step-6-2" name="step-6-2"></a>

## 6.2. Reconstruction and the four-corner formula

<a id="formula" name="formula"></a>

**Enumeration theorem.** For $n\ge m+d+2$ the number of one-turn tilings is

```math
\boxed{\displaystyle
T_1(n,n+d,m)=
\sum_{\substack{a,b\in\mathbb Z,\ h\in\lbrace 0,1\rbrace\\ e+\sum M_j(c)=m}}
2^{\sum D_j(c)} .} \qquad\text{(7)}
```

Here $u=w-b$, $v=a$, $e=(u+v)\bmod2$, and the inner sums use the four pairs in §6.1.

**Proof.** Fix any triple $(a,b,h)$ satisfying the monomer count. We show that it determines a valid center and that each index $r>1$ in (6) contributes one independent binary choice.

**The center bounds.** Opposite corners have the same $j$. Combining $2M_j(c)\ge c-j$ with $2M_j(d-c)\ge j-1-(d-c)$ and then interchanging the two bounds gives

$$
2\bigl(M_j(c)+M_j(d-c)\bigr)\ge |2c-d|-1.
$$

Write $x=(u+v)/2$, $y=(u-v)/2$, $\xi=2x-w$ and $\eta=2y-n$. Applying the estimate to both pairs gives

```math
\begin{aligned}
2(m-e+1)&\ge |2a-d|+|2b-d|\\
&=|\xi-\eta|+|\xi+\eta|\\
&=2\max(|\xi|,|\eta|).
\end{aligned}
```

Thus the turn lies in a square of side $m-e+1$ concentric with the rectangle. In particular $2x,2(w-x)\ge2d+1+e$ and $2y,2(n-y)\ge d+1+e$ since $n\ge m+d+2$. All four quantities have parity $e$. Rounding gives

```math
\begin{aligned}
d+1+e/2&\le x\le n-1-e/2,\\
1+e/2&\le y\le n-1-e/2.
\end{aligned} \qquad\text{(8)}
```

These inequalities imply both the wall bounds of §1 and $d<u<2n$.

**The normalized tiling.** Use parities $\alpha$ and $1-\alpha$ on the two sides of layer $u$. Equation (3) fixes the bit on each segment meeting the turn and containing an edge. A segment consisting of a single cell on the turn layer follows the joining rule of [§3](Proof.md#step-3). Each selected track disjoint from that layer has $2r-1$ cells. For $r>1$, either end may receive the monomer, after which the other cells pair consecutively. A singleton is a monomer. This gives $D_h(b)+D_h(d-b)$ binary choices.

The gluing argument of [§3](Proof.md#step-3) produces a tiling from any assignment of these bits. In particular, at an HH turn the incoming and outgoing conditions at a shared cell are $q-1\ge a$ and $q<a$, respectively. At a VV turn the two conditions exchange roles. They are mutually exclusive and exhaust all $q\ne a$. The prescribed direction occurs on both sides of the turn by (8). Every other pair of adjacent nonempty gaps consists of one horizontal gap and one vertical gap. The count in §6.1 therefore gives exactly $m$ monomers, and the occupation of the first edge of each complete track with at least two cells recovers its bit.

**The isolated strips.** It remains to determine which strips can be restored independently of the complete-track choices. At the lower left, a track has an edge across gap $1\le p<n$ precisely when $-p\le t<p$. Select the parity prescribed for this gap. From (8),

$$
u\ge |a|+2,\qquad 2n-u\ge |a|+2 .
$$

Consequently every index in $[-|a|-2,|a|+1]$ satisfies $A\le u\le Z$, so its selected edges have bits fixed by (3).

For $p\le |a|+1$ the gap precedes the turn, and all candidates have $\beta=[t\ge a]$. If $p+\alpha$ is odd, the edges are horizontal. The largest selected index is $p-1$, so all bits vanish exactly when $p\le a$. If $p+\alpha$ is even, the edges are vertical. The smallest selected index is $-p$, so all bits equal 1 exactly when $p\le-a$.

For $p\ge |a|+2$, one of $a-2,a-1$ and one of $a,a+1$ have the selected parity. Both lie in $[-p,p)$, and (3) assigns them different bits whether the gap precedes or follows the turn. Hence the gap is nonempty. We have proved

```math
c_p=0\quad\Longleftrightarrow\quad
\begin{cases}
p\le a & \text{if }p+\alpha\text{ is odd},\\
p\le-a & \text{if }p+\alpha\text{ is even}.
\end{cases}
```

Substitution of $\alpha\equiv a+1+s\pmod2$ identifies these empty gaps with the lower left indices $r=p$ in (6). An empty gap at $r=1$ isolates a single corner cell. For $r>1$, gap $r-2$ is also empty, and layers $r-1,r$ form an isolated strip across the occupied gap $r-1$. A half-turn replaces $p$ by $L-1-p$, $a$ by $d-a$, and $\alpha$ by $(d+\alpha)\bmod2$. It gives the upper right strips. Section 1 excludes empty gaps in the middle.

Thus the remaining $D_s(a)+D_s(d-a)$ choices are the orientations of the strips. Their positions depend on the triple alone. Reorienting them preserves the empty gaps, the turn and the monomer count. From the finished tiling one reads the turn, locates the strips by their bounding gaps and records their orientations. Normalizing then recovers the complete-track choices. These operations invert the construction, giving exactly $2^{\sum D_j(c)}$ tilings for the triple. Summation proves (7). $\square$

In Figure 5 the triple is $(a,b,h)=(2,2,0)$, with $d=1$ and $e=s=0$. The two lower corners each contribute the index 2. Neither upper corner contributes an index. The term for this triple is therefore $2^2=4$.

<a id="step-6-3" name="step-6-3"></a>

## 6.3. Invariance under enlargement

**Proof of the stabilization theorem.** For $n\ge m+d+4$, [§5](Proof.md#step-5) gives $T(n,n+d,m)=T_1(n,n+d,m)$. Thus (7) counts all tilings. The sum is finite since $M_j(c)\le m$ implies $|c|\le2m+1$. Its sole dependence on height is through

$$e=(n+d-b+a)\bmod2.$$

For even $d$, all admissible heights have the parity of $m$. The same triples therefore contribute the same weights at every admissible height.

For odd $d$ and even $m$, every height is admissible. An increase in height by one reverses the parity at the center. Exchanging the two opposite corners reverses it a second time. More precisely, the map

$$
(n,a,b,h)\longmapsto(n+1,d-a,b,h)
$$

changes $n+d-b+a$ by the even integer $1+d-2a$. Both $e$ and $s$ are preserved, while the lower left and upper right entries of the corner table are exchanged. This involution on the parameter $a$ matches the summands at consecutive heights with their weights intact.

If both $d$ and $m$ are odd there is no admissible height. In all other cases $N=m+d+4$ is itself admissible. Applying the comparison at $n$ and $N$ gives

$$
T(n,n+d,m)=T(N,N+d,m)
$$

for every admissible $n\ge N$, as asserted. $\square$

[Lean formalization](Formalization.md#steps) · [Worked examples](Tracks.md) · [Project overview](../README.md)

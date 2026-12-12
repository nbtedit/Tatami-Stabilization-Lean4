# A rational generating function for the stable counts

[Stabilization](../README.md) · [Four-corner formula](Count.md#formula) · [Existence criterion](Existence.md) · [Sharp threshold](Sharp.md)

Fix the difference $d\ge 0$ between the side lengths. A height $n$ is *admissible* for $m$ monomers if $n(n+d)\equiv m\pmod 2$. For $m\ge 1$, write $S_d(m)$ for the common value of $T(n,n+d,m)$ at admissible heights $n\ge m+d+4$. Set $S_d(m)=0$ when there are no admissible heights.

The two pairs of opposite corners contribute independently once the direction of the turn and the presence of a central monomer are fixed. Each pair contributes one of two series. With $j\in\lbrace 0,1\rbrace$, put

```math
\begin{aligned}
k_j(c)&=\max(c-j,j-1-c),\\
M_j(c)&=\lceil k_j(c)/2\rceil,\\
D_j(c)&=\lfloor k_j(c)/2\rfloor,\\
F_j(c)&=2^{D_j(c)}z^{M_j(c)},\\
P_j&=\sum_{c\in\mathbb Z} F_j(c)F_j(d-c).
\end{aligned}
```

Here $z$ marks a monomer and a factor of two marks a binary choice. The bound $|c|\le 2M_j(c)+1$ makes every coefficient a finite sum.

**Theorem.** For every $m\ge1$,

```math
\boxed{\begin{aligned}
S_d(m)&=[z^m]\,R_d(z),\\
R_d(z)&=\frac{P_0^2+P_1^2+2zP_0P_1}{1+(d\bmod 2)}.
\end{aligned}}
```

*Proof.* In [equation (7)](Count.md#formula), let $h$ encode the direction of the turn and let $e$ indicate a monomer at its center. The two pairs of opposite corners have indices $(h+e)\bmod 2$ and $h$. Temporarily allow either value of $e$ at each $(a,b,h)$. Summing over the directions gives $P_0^2+P_1^2$ for $e=0$ and $2zP_0P_1$ for $e=1$. It remains to impose the condition

$$e\equiv n+d-b+a\pmod 2.$$

For odd $d$, the involution $a\mapsto d-a$ interchanges the two corners of the first pair. It preserves the weight and reverses the parity on the right. Exactly one member of each pair contributes, giving the divisor $2$. The resulting series has even powers of $z$ throughout, as the evaluation below shows.

For $d=2k$, the corner functions satisfy

$$M_j(c)+M_j(2k-c)\equiv c+k\pmod2.$$

Indeed, for $0\le c\le 2k$ the sum is $k$ if $c$ is even and $k+1-2j$ if $c$ is odd. For $c<0$ it is $k-c$, and reflection covers $c>2k$. Thus a term of degree $m$ has $m\equiv a+b+e\pmod2$. Admissibility gives $n\equiv m\pmod2$, so every term already satisfies the center condition. $\square$

## Evaluation of the two series

Write $Q=2z$ and define

$$G_r=\sum_{c\in\mathbb Z}F_0(c)F_0(r-1-c).$$

The identities $F_1(c)=F_0(c-1)$ and $F_0(-1-c)=F_0(c)$ give $P_0=G_{d+1}$, $P_1=G_{d-1}$, and $G_{-r}=G_r$. For $k\ge0$,

```math
\begin{aligned}
G_{2k}&=Q^k\left(k+\frac{2(1+z^2)}{1-Q^2}\right),\\
G_{2k+1}&=Q^k\left(k(1+Q/4)+\frac{1}{1-Q}\right).
\end{aligned}
```

To evaluate $G_r$ for $r\ge0$, split the sum into $0\le c<r$ and two equal tails. Each tail is $\sum_{i\ge0}F_0(i)F_0(i+r)$. Since $F_0(2i)=Q^i$ and $F_0(2i+1)=zQ^i$ for $i\ge0$, separating the even and odd indices gives

| $r$ | $0\le c<r$ | One tail |
|---|---:|---:|
| $2k$ | $kQ^k$ | $Q^k(1+z^2)/(1-Q^2)$ |
| $2k+1$ | $Q^k(k+1+kQ/4)$ | $Q^k z/(1-Q)$ |

Adding both tails yields the displayed rational functions. In particular, when $d=2k+1$, $P_0$ has degrees congruent to $k+1$ and $P_1$ has degrees congruent to $k$ modulo two. All three terms of $R_d$ then have even degree.

**Rectangles of side difference one.** For $d=1$,

$$P_0=6z+20z^3+\cdots,\qquad P_1=2+10z^2+\cdots.$$

At two monomers the three terms contribute $(36+40+24)/2=50$ tilings. The [coefficient calculation](../scripts/stable.py) uses integer convolution.

**Squares.** For $d=0$, both series equal $G_1=1/(1-2z)$. Hence

$$
R_0(z)=\frac{2(1+z)}{(1-2z)^2},\qquad
S_0(m)=(3m+2)2^m .
$$

This recovers the [square formula of Erickson and Schurch](https://arxiv.org/pdf/1110.5103#page=3) throughout its range $n>m$, $n\equiv m\pmod2$. Indeed, $n\ge m+2$ suffices for the single-turn count. A tiling with no turn needs at least $n-1$ monomers, and [the separation bound](Proof.md#step-4) would require width at least $n+1$ for two or more turns.

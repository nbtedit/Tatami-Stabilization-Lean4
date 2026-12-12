# Existence of tilings in the stable range

[Stabilization](../README.md) · [Generating function](Consequences.md) · [Sharp threshold](Sharp.md)

**Theorem.** Let $d\ge1$, $m\ge1$ and $n\ge m+d+4$. An $n\times(n+d)$ rectangle admits a tatami tiling with exactly $m$ monomers if and only if

$$
\boxed{n(n+d)\equiv m\pmod2 \quad\text{and}\quad m\ge d-2+(d\bmod2).}
$$

Equivalently, among the admissible heights, side differences $2k-1$ and $2k$ have the same lower bound $2k-2$ on the number of monomers.

*Proof.* The dominoes cover an even number of cells, so the parity condition is necessary. Assume it holds. By the [generating function](Consequences.md), the number of tilings is

```math
\begin{gathered}
[z^m]\,\frac{P_0^2+P_1^2+2zP_0P_1}{1+(d\bmod 2)},\\
P_0=G_{d+1},\qquad P_1=G_{d-1}.
\end{gathered}
```

All coefficients are nonnegative. The evaluation of $G_r$ gives the following sets of exponents with positive coefficient, with $k\ge1$ in each row.

| Side difference | Exponents in $P_1$ | Exponents in $P_0$ |
|---|---|---|
| $d=2k-1$ | $k-1,k+1,k+3,\ldots$ | $k,k+2,k+4,\ldots$ |
| $d=2k$ | $k-1,k,k+1,\ldots$ | $k,k+1,k+2,\ldots$ |

In both cases the lowest degree of $P_1^2$ is $2k-2$. The other two terms begin at degree $2k$. For odd $d$, admissibility forces $m$ even, and $P_1^2$ contains every even degree from $2k-2$ onwards. For even $d$, it contains every degree from $2k-2$ onwards. Thus $P_1^2$ alone supplies a positive coefficient at every admissible degree above or equal to the stated bound. $\square$

For **two monomers**, the largest possible side difference in the stable range is $4$. With difference $5$ the required number rises to $4$ monomers. For **squares**, the positive count $(3m+2)2^m$ at every admissible height $n>m$ follows from the [square specialization](Consequences.md).

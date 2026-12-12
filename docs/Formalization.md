# The Lean proof of Conjecture 3

[Overview](../README.md) · [Proof dependencies](#map) · [Correspondence with the paper](#steps) · [Verification](#check)

The central result of the formalization is a bijection. For $n\ge m+d+4$, [`Encoding.equivalence`](../Tatami/Bijection.lean) identifies the tilings of an $n\times(n+d)$ rectangle with a finite set of corner data. Its cardinality is the sum in (7). The proof of stabilization then reduces to a change of variables in that sum.

## Statement

[Challenge.lean](../Challenge.lean) defines `Cell r c` as `Fin r × Fin c`. A tiling is an involution on the cells. Its $m$ fixed points are monomers, and its two-cycles pair cells sharing a side. The tatami condition requires at least one such pair in each $2\times2$ block. The function `T` counts all maps satisfying `IsTiling`, with positions distinguished.

Four examples follow by `decide`. The values $T(1,1,1)=1$ and $T(1,2,1)=0$ check the monomer count and parity. The values $T(2,2,2)=4$ and $T(2,2,4)=0$ distinguish the four placements of a domino and exclude a junction of four monomers.

The statement follows [Erickson, Ruskey, Woodcock and Schurch, §4.1, Conjecture 3](https://www.combinatorics.org/Volume_18/PDF/v18i1p109.pdf#page=19).

~~~lean
def Conjecture3 : Prop :=
  ∀ d m : ℕ, 1 ≤ m →
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ n : ℕ, N ≤ n → (n * (n + d)) % 2 = m % 2 →
        T n (n + d) m = T N (N + d) m
~~~

Call $n$ *admissible* if $n(n+d)\equiv m\pmod2$. [Final.lean](../Tatami/Final.lean) supplies the witness $N=m+d+4$. [Solution.lean](../Solution.lean) restates the quantifiers explicitly and proves this statement by applying `Tatami.conjecture3`.

<a id="map" name="map"></a>

## Proof dependencies

The numbers refer to the twelve parts of the argument below. Declaration names omit the common prefix `Tatami.`.

~~~text
conjecture3
└─ stabilizes                                  N = m + d + 4
   ├─ reference_parity                         admissibility of N
   ├─ Stable.independent                  12   equality of the two sums
   └─ Encoding.count                      11   count at n and at N
      ├─ Matching.equiv                    1   pairings and arrows
      ├─ Encoding.equivalence             10   tilings and corner data
      │  ├─ Encoding.partition             9   center and orientation
      │  │  ├─ Core.exists_shows           5   unique turn parameters
      │  │  │  ├─ Diagonal.uniform         2   direction in each gap
      │  │  │  ├─ Core.extend_schedule     3   reversible normalization
      │  │  │  └─ Phase.single_phase       4   exactly one change of parity
      │  │  └─ Tracks.Normal.count         7   monomer count
      │  └─ Encoding.Key.encode           10   choices for a fixed center and orientation
      │     ├─ Normalize.phase_restore     3   original strip directions
      │     ├─ Tracks.unique, realize      6   free tracks
      │     └─ Strips.choices              8   number of independent choices
      └─ Assembly.code_card               11   cardinality of the corner data
~~~

<a id="steps" name="steps"></a>

## Correspondence with the paper

[CheckOutline.lean](../scripts/CheckOutline.lean) lists the declarations in the order of the six steps. In the Lean editor each name links to its definition or proof.

| Step | Principal declarations | Parts |
|---|---|---|
| [1. Regions and turns](Proof.md#step-1) | [`Matching.equiv`](../Tatami/Matching.lean), [`Diagonal.uniform`](../Tatami/Diagonal.lean), [`Core.extend_schedule`](../Tatami/Canonical.lean) | 1–3 |
| [2. Track partitions](Proof.md#step-2) | [`Diagonal.Active`, `conserved`](../Tatami/Diagonal.lean), [`Bridge.first`, `last`](../Tatami/Bridge.lean) | 4 |
| [3. Joining adjacent regions](Proof.md#step-3) | [`Diagonal.before_turn`, `after_turn`](../Tatami/Diagonal.lean) | 4 |
| [4. Separation](Proof.md#step-4) | [`Phase.Schedule.together`](../Tatami/Phase.lean), [`Separation.separated`](../Tatami/Separation.lean) | 4 |
| [5. Uniqueness of the turn](Proof.md#step-5) | [`Phase.single_phase`](../Tatami/Phase.lean), [`Core.shows_unique`](../Tatami/Canonical.lean) | 4–5 |
| [6.1. Extracting the data](Count.md#step-6-1) | [`Tracks.Normal.count`](../Tatami/TrackCharge.lean), [`Encoding.hasKey`](../Tatami/Parameters.lean) | 6, 7, 9 |
| [6.2. Reconstruction](Count.md#step-6-2) | [`Stable.fit`](../Tatami/Stable.lean), [`Tracks.realize`](../Tatami/TrackBuild.lean), [`Strips.choices`](../Tatami/Strips.lean), [`Encoding.equivalence`](../Tatami/Bijection.lean) | 6, 8–10 |
| [6.3. Stabilization](Count.md#step-6-3) | [`Encoding.count`](../Tatami/Bijection.lean), [`Stable.independent`](../Tatami/Stable.lean), [`stabilizes`](../Tatami/Final.lean) | 11–12 |

### From a tiling to a unique turn

**1. Pairings and arrows.** A cell with zero-based row and column $(i,j)$ has arrow coordinates $(X,Y)=(j+1,i+1)$. Thus $X+Y=p+1$ on layer $p$, and $q=X-Y$. The order of dimensions is `Board w n` for arrows and `T n w m` for the count. In [Matching.lean](../Tatami/Matching.lean), `Canonical` assigns `single` to every point outside the rectangle. `Bridge.singles` counts monomers inside it. The identities `mate_board` and `board_mate` give the [two inverse maps](Models.md), and `Matching.count` holds for all dimensions.

**2. Order on each layer.** In [Diagonal.lean](../Tatami/Diagonal.lean), `local_iff` translates the tatami condition into a disjunction on the signs at opposite corners of a block. The lemmas `ordered`, `shape` and `unique_single` give (1). By `uniform`, all dominoes crossing a gap have the same orientation. `Horizontal` excludes upward crossings and `Vertical` excludes rightward crossings, so an empty gap satisfies both predicates.

When two consecutive nonempty gaps have the same direction, [`Phase.mixed_turn`](../Tatami/Phase.lean) finds both signs on their shared layer. The lemmas `pivot` and `turn_exists` yield a dividing value $v$ and the boundary inequalities `Separation.Interior`. In `Turn B u v` the positive cells of layer $u$ are exactly those with $q<v$, and the negative cells are those with $q>v$.

**3. Normalization.** [`Layers.balance`](../Tatami/Layers.lean) gives (2). For $m<n-1$, `middle` excludes empty gaps in $n-1\le p\le w$, and `early` and `late` locate successive empty gaps at either end. [`Core.bounds`](../Tatami/Core.lean) shows that the nonempty gaps with a nonempty neighbor form an interval. `Core.extend` extends the track parity $f(p)$ at each end of this interval out to the corresponding corner. Gap $p$ has direction H for $p+f(p)$ odd and V for $p+f(p)$ even.

[`Normalize.reorient`](../Tatami/Normalize.lean) reorients the isolated strips. The lemmas `count_eq`, `mono_eq`, `card_eq` and `flip_iff` preserve the crossing counts, monomer counts by layer, total monomer count and set of flippable strips. `phase_restore` recovers the tiling from the saved strip directions. In the resulting [`Phase.Schedule`](../Tatami/Phase.lean), a change $f(u-1)\ne f(u)$ occurs between two nonempty gaps of the same direction. The regions in the paper share their boundary layers. Lean expresses their directions on disjoint intervals of gaps $u_i\le p<u_{i+1}$.

**4. Track parity and separation.** On an interval of alternating directions, [`Diagonal.Active B p t`](../Tatami/Diagonal.lean) specifies the direction of gap $p$ by the parity of $p+t$. At an ordinary cell, HV allows a partner to the left or above, both on track $q-1$. VH allows a partner below or to the right, both on track $q$. For successive edges of the selected track, `horiz_vert` and `vert_horiz` show that exactly one is occupied. The proposition `TrackBit B p t` represents $\beta=1$ on an existing candidate edge, meaning that a horizontal edge is occupied or a vertical edge is vacant. `bit_step` and `conserved` propagate this bit along the segment.

[`Separation.birth` and `death`](../Tatami/Separation.lean) give the first and last layers $A,Z$. The cells span $[A,Z]$ and the candidate edges span $[A,Z)$. If an ordinary endpoint is paired, [`Bridge.first` and `last`](../Tatami/Bridge.lean) give the existence of its incident edge and the respective conditions $\beta=[t\ge0]$ and $\beta=[t<d]$. The lemma `whole` combines the two requirements. A complete track of length one contributes a monomer. A segment consisting of one cell on a turn layer follows the rule for that layer. Neither case contributes a free bit.

At a turn, [`before_turn` and `after_turn`](../Tatami/Diagonal.lean) give (3) for the incident candidate edges. The incoming bit is $[t\ge v]$ and the outgoing bit is $[t<v]$. The two sides select opposite parities, so at $t=v$ the selected edge has bit 1 on the incoming side or bit 0 on the outgoing side. The direction hypothesis on the opposite side uses `t+1` to express the change of parity.

The lemma `overlap` equates the outgoing and incoming bits along a track spanning consecutive turns, giving (4). [`Phase.Schedule.together`](../Tatami/Phase.lean) yields [`Separation.Conserves`](../Tatami/Separation.lean), quantified over the selected parity in $I\cap J$. The proof of `overlap_limits` uses pairs of consecutive forbidden indices at the two ends. The identity $u+v=2x$ then converts `separated` into the horizontal bound (5), $x_2-x_1\ge n-1$. The inequality `boundary_budget` gives $x_1+(w-x_2)\le d+1$.

[`Phase.single_phase`](../Tatami/Phase.lean) applies `firstJump` successively to distinguish the following cases. Each inequality contradicts $n\ge m+d+4$.

| Number of turns | Necessary condition | Source |
|---|---|---|
| Zero | $m\ge n-1$ | [`Bridge.no_turn`](../Tatami/Bridge.lean) |
| At least three | $w\ge2n$ | [`Separation.three_require_double_width`](../Tatami/Separation.lean) |
| Exactly two | $m\ge 2n-w-3=n-d-3$ | [`Separation.charged_lower`](../Tatami/Separation.lean), [`Bridge.two_turns`](../Tatami/Bridge.lean) |

In the first case the paper counts $2\lfloor n/2\rfloor$ forced monomers and uses the resulting lower bound $n-1$. In the last case `charged_lower` counts the union of four sets of track indices. The lemma `two_turns` proves that every such index labels an actual monomer. Each monomer has a single label.

**5. Recovery of the turn.** In [Canonical.lean](../Tatami/Canonical.lean), `Core.exists_shows` yields parameters $(u,v,\alpha)$ for which reorienting the isolated strips produces a board satisfying `Tracks.Normal`. The lemmas `busy` and `locked` show that the two gaps adjacent to the turn are nonempty and fixed by normalization. Thus `read_back` recovers the dividing value and the incoming direction on the original board, and `shows_unique` gives uniqueness of all three parameters.

### From the turn to the corner sum

| Notation | Lean expression | Interpretation |
|---|---|---|
| $\alpha$ | `r` in `Tracks.Normal B u v r` | Track parity before the turn. The corner index $r$ in (6) is a separate variable. |
| $h,s$ | [`Tracks.axis u r`, `Tracks.sign v r`](../Tatami/TrackBands.lean) | $h=(u+\alpha+1)\bmod2$ is 1 for HH and 0 for VV. The other pair of corners uses $s=(v+\alpha+1)\bmod2$. |
| $a,b,e$ | `Encoding.Key.a`, `Encoding.Key.b`, `Stable.center n d a b` | $a=v$, $b=w-u$, and $e=(u+v)\bmod2$ counts the central monomer. |
| $M_j(c),D_j(c)$ | [`Stable.M c j`, `Stable.F c j`](../Tatami/Stable.lean) | Monomers and independent choices at a corner. `cost` adds $e$ to the four monomer counts. `flips` sums the four choice counts. |

**6. Free tracks.** In [Tracks.lean](../Tatami/Tracks.lean), `Normal.actualBit` determines $\beta$ on every selected candidate edge. The bit is fixed by (3) on a segment meeting the turn. A track satisfies `Free` if it lies strictly on one side of the turn, has the parity selected on that side and satisfies $A<Z$. By `unique`, the bits on the free tracks determine all arrows of the normalized tiling.

**7. Monomer count.** Given a normalized tiling with one turn and $n\ge m+d+2$, [`Normal.middle`](../Tatami/Middle.lean) proves $d<u<2n$. Every track of even length therefore meets the turn layer. In [TrackCharge.lean](../Tatami/TrackCharge.lean), `Normal.miss` characterizes an ordinary monomer by a conflict between an endpoint condition and the track bit. `Normal.center` handles the shared layer. The function `record` assigns each ordinary monomer its track index and reserves the label $w$ for the central monomer.

[TrackBands.lean](../Tatami/TrackBands.lean) implements (6) by counting integers of a specified parity in intervals. The sets `front` and `rear` describe conflicts at the lower left and upper right. The sets `right` and `left` describe complete tracks at the other two corners, including singletons for `z=0` and excluding them for `z=1`. The lemmas `Normal.tag_mem`, `Normal.tag_inj` and `Normal.tag_surj` give a bijection between monomers and labels. Combined with `card_charges`, this yields `Normal.count`, the identity $m=e+\sum M_j(c)$.

**8. Isolated strips.** Given the center bounds (8), [`Strips.quiet_mark`, `early_iff` and `late_iff`](../Tatami/Strips.lean) locate the empty gaps. At the lower left, an index $r>1$ in (6) marks the empty gap $r$. The strip that can turn lies across the occupied gap $r-1$. The theorem `flip_iff_of_large` identifies all such positions with `stripSet`, independently of the choices on the free tracks. The lemma `choices` counts $\sum D_j(c)$ independent choices across the strips and free tracks.

**9. Admissible parameters.** [`Encoding.Key`](../Tatami/Parameters.lean) consists of integers $(a,b,h)$ with $0\le h\le1$ satisfying the monomer count. The results in parts 5 and 7 give `hasKey` and `Key.unique`. Conversely, [`Stable.pair_bound` and `fit`](../Tatami/Stable.lean) imply (8) from the monomer count alone. The local variables `X` and `Y` in `fit` denote $2x=u+v$ and $2y=u-v$. Thus `Key.interior` and `Key.middle` give the boundary and layer conditions for reconstruction.

**10. Bijection.** In [Bijection.lean](../Tatami/Bijection.lean), `Encoding.partition` groups tilings by key. For a fixed key, `Key.labels` records the original track parity at each flippable gap and the free track bits after normalization. At gap $p$ the parity is $(p+[\mathrm H])\bmod2$, so it determines the strip direction.

- **Injectivity.** Equal labels give equal normalized boards by part 6. Restoring the strip directions by part 3 gives the same original board. This is `Key.labels_injective`.
- **Surjectivity.** In [TrackBuild.lean](../Tatami/TrackBuild.lean), `turnPos` and `turnNeg` fix the shared layer, `disjoint_signs` and `targets` ensure consistent pairings, and `covered` verifies the tatami condition. The theorem `realize` constructs the normalized board for arbitrary free track bits. `Key.size` gives its monomer count. By parts 3 and 8, assigning the prescribed strip directions preserves that count and recovers all labels. This is `Key.labels_surjective`.

The resulting `Encoding.equivalence` combines the bijections for all keys. The use of `Fintype.equivOfCardEq` in `Key.encode` identifies the two families of Boolean labels with a bit string of the same cardinality. The proof leaves the bit order unspecified.

**11. Enumeration.** By [`Stable.finite_range`](../Tatami/Stable.lean), both $a$ and $b$ lie in $[-2m-1,d+2m+1]$. The theorem [`Assembly.code_card`](../Tatami/Assembly.lean) sums over that finite range. Combining it with parts 1 and 10 gives [`Encoding.count`](../Tatami/Bijection.lean), equation (7) for all tilings under the height bound alone.

~~~lean
theorem count (large : m+d+4 ≤ n) :
    T n (n+d) m = Stable.total n d m :=
  Assembly.count_of_equiv (equivalence large)
~~~

**12. Invariance.** In [Stable.lean](../Tatami/Stable.lean), `same_parity` compares heights of equal parity. If two admissible heights have opposite parity, $d$ must be odd. The lemma `reflect` preserves each summand under $(n,a)\mapsto(n+1,d-a)$, and `odd_step` applies that change of variables to the finite sum. The theorem `independent` combines the two cases.

In [Final.lean](../Tatami/Final.lean), `reference_parity` shows that the existence of an admissible height implies the admissibility of $N=m+d+4$. When $d,m$ are both odd there is no admissible height. Applying part 11 at $n$ and $N$, [`Assembly.stable_between`](../Tatami/Assembly.lean) transfers equality of the two sums to equality of tiling counts. This proves `stabilizes` and hence `conjecture3`.

### Scope of the results

Normalization requires $m<n-1$. For a board already in normal form, the height bound $n\ge m+d+2$ suffices for `Normal.middle` and, with the interior conditions, `Strips.flip_iff_of_large`. The same bound suffices for `Stable.fit`. The [counting argument](Count.md#formula) gives the count of one-turn tilings in this wider range. In Lean, `Core.exists_shows`, `Encoding.equivalence` and `Encoding.count` establish the result for **all tilings** once $n\ge m+d+4$.

The [generating function](Consequences.md), [existence criterion](Existence.md) and [first admissible height of stabilization](Sharp.md) are separate results with written proofs.

<a id="check" name="check"></a>

## Verification

The [toolchain](../lean-toolchain) pins Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). The [Lake manifest](../lake-manifest.json) pins Mathlib v4.36.0 (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). With elan installed, run these commands from the repository root. The first build requires network access to fetch dependencies and their cache.

~~~sh
lean --version
lake exe cache get
lake build
lake env lean Solution.lean
~~~

The default build includes the statement, 20 proof modules, [Tatami.lean](../Tatami.lean) and [Solution.lean](../Solution.lean). The PowerShell alternative is [scripts/check.ps1](../scripts/check.ps1), with `-FetchCache` to fetch the Mathlib cache. To inspect the types of the 122 declarations in [proof order](../scripts/CheckOutline.lean), run

~~~sh
lake env lean scripts/CheckOutline.lean
~~~

**Axioms.** `Solution.lean` prints the dependencies of 41 results. The last three entries in the verification on Windows on 13 December 2026 were

~~~text
'Tatami.Encoding.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tatami.stabilizes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tatami.conjecture3' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

**External checking.** With PowerShell 7.4 or later and the checker binaries in the pinned toolchain, run

~~~sh
pwsh -File scripts/replay.ps1
~~~

[The replay script](../scripts/replay.ps1) builds the project and exports `Tatami.conjecture3` and its transitive dependencies with `leanexport`. It passes the same export to con-ron in `--verified` mode and to Nanoda with the three axioms above on its allowlist. Both accepted the proof. The following excerpts retain each checker's declaration count.

~~~text
con-ron: accepted 6789 declarations (--verified)
theorem Tatami.conjecture3 : Tatami.Conjecture3 := _
Checked 7329 declarations with no errors
~~~

The underscore in Nanoda's output abbreviates the checked proof term. The [finite enumeration and figures](Reproduce.md) can be reproduced independently of the Lean build.

---
name: A compact countable set meeting every nonempty clopen set
kind: general
status: lean
lean: TopologyByExample.eq_univ_of_compact_countable_hits_clopen
concerns:
  properties: [second-countable, normal, t2, totally-disconnected, compact, countable]
---
## Statement

Let $X$ be a [second countable](../properties/second-countable.md),
[normal](../properties/normal.md), [Hausdorff](../properties/t2.md),
[totally disconnected](../properties/totally-disconnected.md) space. If a compact
countable subset $F$ meets every nonempty clopen subset of $X$, then $F=X$.

## Proof

Let $A$ and $B$ be disjoint closed subsets of $X$ such that $X\setminus(A\cup B)$
is countable. By Urysohn's lemma there is a continuous $f:X\to[0,1]$ equal to
$0$ on $A$ and $1$ on $B$. Choose $t\in(0,1)$ outside the image of the countable
complement. Since $f$ never takes the value $t$, the open set
$f^{-1}([0,t))=f^{-1}([0,t])$ is also closed. It contains $A$ and misses $B$.

Suppose $x\in X\setminus F$. The set $F$ is closed by compactness and Hausdorffness.
If $X$ is countable, the preceding argument with $A=\{x\}$ and $B=F$ gives a
nonempty clopen set missing $F$, contrary to the hypothesis. Now suppose $X$ is
uncountable. The set $P$ of
points all of whose neighbourhoods are uncountable is closed. Its complement is
countable, since it is the union of the countable members of a countable base.
Thus $P$ is nonempty. A point isolated in $P$ would have a countable
neighbourhood in $X$, so $P$ has no isolated point.

If a clopen set $W$ meets $P$, then $W\cap P$ contains at least two points. By
total disconnectedness it splits into two nonempty relatively clopen sets.
Since $W\cap P$ is clopen in $P$, each part is clopen in $P$ as well. Either
part and its complement in $P$ are disjoint closed subsets of $X$ with countable
complement of their union. The first paragraph therefore extends the chosen part
to a clopen set of $X$ with that trace on $P$. Cutting $W$ by this set gives two
clopen subsets of $W$, each meeting $P$.

Since $X$ is nonempty, $F$ meets $X$ and is nonempty. List its points as
$f_0,f_1,\ldots$, allowing repetitions. Starting with $W_0=X$, choose at each
cut a part $W_{n+1}\subseteq W_n$ that misses $f_n$ and still meets $P$.
The sets $F\cap W_n$ are decreasing nonempty closed subsets of the compact
space $F$. Their intersection is nonempty, though each point of $F$ is excluded
at some stage. This contradiction proves $F=X$. $\blacksquare$

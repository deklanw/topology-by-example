---
name: A countable overlap in a closed cover by two totally disconnected sets is noncompact
kind: general
status: lean
lean: TopologyByExample.not_isCompact_inter_closed_totallyDisconnected_cover
concerns:
  properties: [connected, totally-disconnected, metrizable, second-countable, countable, compact]
---
## Statement

Let $X$ be a [connected](../properties/connected.md),
[second countable](../properties/second-countable.md),
[metrizable](../properties/metrizable.md) space with at least two points.
Suppose $X=A\cup B$, where $A$ and $B$ are closed and
[totally disconnected](../properties/totally-disconnected.md). If $A\cap B$ is
countable, then $A\cap B$ is noncompact.

## Proof

Both $A$ and $B$ are proper subsets of $X$, since a connected totally
disconnected space has at most one point. Put $F=A\cap B$. A relatively
clopen set $W$ in $A$ disjoint from $F$ is closed in $X$, as $A$ is closed.
Its complement $(A\setminus W)\cup B$ is also closed, so $W$ is clopen in $X$.
Since $A$ is proper, $B$ is nonempty. Hence $W$ misses some point of $X$.
By connectedness, $W$ must be empty.

Thus $F$ meets every nonempty clopen subset of $A$. The metrizable subspace
$A$ is normal and Hausdorff, and inherits second countability. Since $A$ is
totally disconnected and $F$ is countable, if $F$ were compact then the
[clopen transversal theorem](compact-countable-clopen-transversal.md)
would give $F=A$. This would force $X=B$, contrary to the fact that $B$
is proper. $\blacksquare$

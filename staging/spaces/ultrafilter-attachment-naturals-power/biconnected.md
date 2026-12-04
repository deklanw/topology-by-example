---
value: true
status: lean
lean: TopologyByExample.UltrafilterCap.power_biconnected
---
## Proof

Let $S$ be connected with $S\cap A\notin F$. Then $A\setminus S\in F$. For each $n\in S\cap A$, the set $(A\setminus S)\cup\{n\}$ is open in $X$ and meets $S$ only at $n$. The singleton $\{n\}$ is also closed, so if $S$ meets $A$ it is a singleton. If $S$ lies in $D$, each coordinate projection of $S$ into the discrete naturals is connected and therefore has at most one point. This also forces $S$ to have at most one point.

It follows that any two connected subsets with at least two points have traces in $F$ and meet. Since $X$ is [hyperconnected](hyperconnected.md), it is connected and cannot be partitioned into two nondegenerate connected sets. $\blacksquare$

---
name: Ultrafilter attachment to the continuum power of the naturals
aliases: []
construction: base
conditions:
  - {condition: nonempty, status: lean, lean: instance}
  - {condition: nontrivial, status: lean, lean: instance}
lean:
  type: TopologyByExample.UltrafilterCap.power
  module: TopologyByExample.Spaces.UltrafilterAttachment
forms:
  subject: the ultrafilter attachment to the continuum power of the naturals
---
## Definition

Let $D$ be the [continuum power of the discrete natural numbers](../naturals-continuum-power/index.md), and fix a free ultrafilter $F$ on $A=\mathbb N$. On $X=A\sqcup D$, declare a nonempty set $U$ open when $U\cap A\in F$ and $U\cap D$ is open in $D$. The empty set is open as well.

The intersection of two nonempty open sets has natural-number trace in $F$, since $F$ contains intersections of its members. Every nonempty union of open sets has natural-number trace containing a member of $F$, and its trace on $D$ is open. These rules give a topology on $X$.

## Description

The subspace $A$ carries the [free ultrafilter topology](../free-ultrafilter-topology/index.md). It meets every nonempty open set and makes $X$ [hyperconnected](hyperconnected.md). More strongly, every connected subset with at least two points contains a member of $F$, which makes $X$ [biconnected](biconnected.md). The space is [T₁](t1.md). Its closed subspace $D$ prevents [countable metacompactness](countably-metacompact.md).

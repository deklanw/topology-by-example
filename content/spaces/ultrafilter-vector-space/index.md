---
name: Ultrafilter space of finite vectors
aliases: []
construction: base
conditions:
  - {condition: nonempty, status: lean, lean: instance}
  - {condition: nontrivial, status: lean, lean: instance}
lean:
  type: TopologyByExample.UltrafilterVectors.Space
  module: TopologyByExample.Spaces.UltrafilterVectors
forms:
  subject: the ultrafilter space of finite vectors
---
## Definition

Fix a free ultrafilter $F$ on $\mathbb N$. The ordinary points are the finitely supported vectors $x:\mathbb N\to\mathbb N$. Adjoin one point $p_k$, called a *pole*, for each coordinate $k\in\mathbb N$.

For $s\in F$, the basic neighbourhood $B(x,s)$ consists of the vectors agreeing with $x$ outside $s$. At $p_k$, a basic neighbourhood consists of $p_k$ and all vectors $y$ such that $y(k)>n$ and $y(k)>y(i)$ for every $i\notin s$ with $i\ne k$, where $s\in F$ and $n\in\mathbb N$.

## Description

The space is [countable](countable.md) and [Hausdorff](t2.md). The closure of every nonempty open set contains $p_k$ for a set of indices $k$ belonging to $F$. This prevents [Urysohn separation](urysohn.md). Every nondegenerate connected subset contains poles for a set of indices in $F$, which gives [biconnectedness](biconnected.md). The complement of each point is connected, so there is [no dispersion point](has-dispersion-point.md).

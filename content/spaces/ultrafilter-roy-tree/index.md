---
name: Ultrafilter tree of Roy lattices
aliases: []
construction: base
conditions:
  - {condition: nonempty, status: lean, lean: instance}
  - {condition: nontrivial, status: lean, lean: instance}
lean:
  type: TopologyByExample.UltrafilterRoyTree.Space
  module: TopologyByExample.Spaces.UltrafilterRoyTree
forms:
  subject: the ultrafilter tree of Roy lattices
---
## Definition

Let $P$ be [Roy's lattice subspace](../roy-lattice-subspace/index.md), the ordinary part of [Roy's lattice space](../roy-lattice-space/index.md). Fix a point $b$ on its lowest level and a free ultrafilter $F$ on $\mathbb N$. A *tail* of $P$ consists of all points on sufficiently high levels.

Start with a root. For each node $v$, each $k\in\mathbb N$ and each $r\in P\setminus\{b\}$ form a child $(v,k,r)$. Take the nodes of all finite depths and adjoin poles $p_k$ for $k\in\mathbb N$. Define $i_{v,k}:P\to X$ by $i_{v,k}(b)=p_k$ and $i_{v,k}(r)=(v,k,r)$ elsewhere.

A set $U$ is open if $i_{v,k}^{-1}(U)$ is open in $P$ for every $v,k$, and each node $v\in U$ satisfies the following condition. For a set of labels $k$ belonging to $F$, the preimage $i_{v,k}^{-1}(U)$ contains a tail. The tail may depend on $k$.

## Description

The tree is [countable](countable.md), [Urysohn](urysohn.md) and [biconnected](biconnected.md). Removing any point leaves a connected subspace with at least two points, so it has [no dispersion point](has-dispersion-point.md). Every continuous real-valued function is [constant](../../theorems/connected-countable-implies-strongly-connected.md).

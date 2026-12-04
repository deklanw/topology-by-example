---
name: Ultrafilter corkscrew tree
aliases: []
construction: base
conditions:
  - {condition: nonempty, status: lean, lean: instance}
  - {condition: nontrivial, status: lean, lean: instance}
lean:
  type: TopologyByExample.UltrafilterCorkTree.Space
  module: TopologyByExample.Spaces.UltrafilterCorkscrewTreeExample
forms:
  subject: the ultrafilter corkscrew tree
---
## Definition

Fix a free ultrafilter $F$ on $\mathbb N$. Write $T$ for the [Tychonoff corkscrew](../tychonoff-corkscrew/index.md) and $a^-,a^+$ for its negative and positive ends.

Start with a root node. For each node $w$, each $n\in\mathbb N$ and each $c\in T\setminus\{a^+\}$, form a new child $(w,n,c)$. Take all nodes of finite depth and adjoin points $b_n$ for $n\in\mathbb N$, called *poles*. Define $i_{w,n}:T\to X$ to send $a^+$ to $b_n$ and every other $c$ to $(w,n,c)$. Thus all corkscrews with label $n$ share their positive end.

A set $U\subseteq X$ is open when each $i_{w,n}^{-1}(U)$ is open in $T$ and every node $w\in U$ satisfies $\{n:i_{w,n}(a^-)\in U\}\in F$.

## Description

The tree is [regular](regular.md) and [T₁](t1.md). Its [continuous real functions are constant](strongly-connected.md). Every nondegenerate connected subset contains poles whose labels form a member of $F$, so the tree is [biconnected](biconnected.md). Yet [deleting any one point](has-dispersion-point.md) leaves a connected space with at least two points. Each pole is shared by a closed subspace, and these subspaces account for [countable metacompactness](countably-metacompact.md).

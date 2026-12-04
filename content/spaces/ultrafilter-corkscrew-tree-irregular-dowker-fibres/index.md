---
name: Ultrafilter corkscrew tree with irregular lattice and Dowker fibres
aliases: []
construction: base
conditions:
  - {condition: nonempty, status: lean, lean: instance}
  - {condition: nontrivial, status: lean, lean: instance}
lean:
  type: TopologyByExample.UltrafilterCorkTree.IrregularRudinResolution
  module: TopologyByExample.Spaces.UltrafilterCorkscrewTreeIrregularDowkerFibres
forms:
  subject: the ultrafilter corkscrew tree with irregular lattice and Dowker fibres
---
## Definition

Let $B$ be the [ultrafilter corkscrew tree](../ultrafilter-corkscrew-tree/index.md), let $P$ be its closed set of poles, and put $U=B\setminus P$. Let $D$ be the topological sum of the [irregular lattice](../irregular-lattice/index.md) and [Rudin’s Dowker space](../rudin-dowker-space/index.md). Replace each point of $U$ by a copy of $D$, retaining each point of $P$. The underlying set is $X=(U\times D)\sqcup P$. The projection $q:X\to B$ sends $(u,d)$ to $u$ and fixes each pole.

Use the product topology on $U\times D$, which is open in $X$. At a pole $p$, the sets $q^{-1}(V)$ for open neighbourhoods $V$ of $p$ in $B$ form a neighbourhood base.

## Description

This gives a [Urysohn](urysohn.md) space that [fails regularity](regular.md). The poles belong to every constant section of the projection, which forces [continuous real functions to be constant](strongly-connected.md). The space is [biconnected](biconnected.md), has [no dispersion point](has-dispersion-point.md), and contains a closed subspace that [obstructs countable metacompactness](countably-metacompact.md).

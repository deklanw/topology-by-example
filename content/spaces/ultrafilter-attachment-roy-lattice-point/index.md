---
name: Ultrafilter attachment to Roy’s lattice subspace and a point
aliases: []
construction: base
conditions:
  - {condition: nonempty, status: lean, lean: instance}
  - {condition: nontrivial, status: lean, lean: instance}
lean:
  type: TopologyByExample.UltrafilterCap.royPoint
  module: TopologyByExample.Spaces.UltrafilterAttachmentExamples
forms:
  subject: the ultrafilter attachment to Roy’s lattice subspace and a point
---
## Definition

Let $P$ be [Roy’s lattice subspace](../roy-lattice-subspace/index.md), with its lines numbered from $1$. Let $H$ be the union of all its lines except line $2$. Let $R$ consist of a single point. Form the topological sum $D=P\sqcup R$ and put $K=H\cup R$.

Fix a free ultrafilter $F$ on $A=\mathbb N$. On $X=A\sqcup D$, a set $U$ is open when $U\cap D$ is open in $D$ and, whenever $U$ meets $A\cup K$, its trace $U\cap A$ belongs to $F$.

## Description

The space is [biconnected](biconnected.md) and has [no dispersion point](has-dispersion-point.md). Its natural-number points prevent [Hausdorff separation](t2.md). Every continuous real function is [constant](strongly-connected.md), although the second line prevents [local connectedness](locally-connected.md). The space is [countably metacompact](countably-metacompact.md).

---
value: true
status: lean
lean: TopologyByExample.UltrafilterCorkTree.countablyMetacompactSpace
---
Fix a label $n$. The summation map from the topological sum of one copy of $T$ for every node $w$ to $X$ acts on the $w$th copy by $i_{w,n}$. It is continuous and closed. Indeed, on a corkscrew of the same label, the trace of the image of a closed set is its own closed trace, possibly with $a^+$ added. On a corkscrew of another label the trace is empty. At any node, all negative ends with labels different from $n$ miss the image, which gives the open-complement condition there.

Each [corkscrew is countably metacompact](../tychonoff-corkscrew/countably-metacompact.md), and so is their topological sum, by refining covers separately in the summands. This property passes to the range of a continuous closed map $q$. To see this, pull back a decreasing sequence of closed sets $C_j$ with empty intersection and take open supersets $G_j\supseteq q^{-1}(C_j)$ with empty intersection. In the range of $q$, the complements of $q(X'\setminus G_j)$ are open supersets of $C_j$ with empty intersection, where $X'$ is the domain. The open-superset criterion gives countable metacompactness.

The ranges over all labels, together with the root singleton, give a [countable closed cover by countably metacompact subspaces](../../theorems/countably-metacompact-countable-closed-cover.md). $\blacksquare$

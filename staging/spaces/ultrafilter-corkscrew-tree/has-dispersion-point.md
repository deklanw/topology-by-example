---
value: false
status: lean
lean: TopologyByExample.UltrafilterCorkTree.not_hasDispersionPoint
---
Fix $p\in X$ and a continuous $f:X\setminus\{p\}\to\mathbb R$. At each surviving node $w$, at most one of the disjoint corkscrews $i_{w,n}(T)$ contains $p$. For all other labels their two ends have the same $f$-value. Assign an arbitrary real value to the missing pole if $p$ is a pole. The pole values then tend along $F$ to $f(w)$ for every surviving node, since the negative ends converge to $w$. The surviving nodes therefore have a common value.

Each surviving pole $b_n$ terminates a whole corkscrew avoiding $p$. If $p$ is another pole, use the corkscrew at the root. If $p$ is a node, use the corkscrew at $p$ itself, whose nodes are children of $p$. The negative end gives the common value also at $b_n$. Hence the punctured space is strongly connected and therefore connected. At least two poles survive, so the punctured space is not totally disconnected. $\blacksquare$

---
value: true
status: lean
lean: instance
---
Let $C$ be connected and put $A=\{k:p_k\in C\}$. Suppose $A\notin F$. If $C$ consists entirely of poles, it lies in a discrete subspace and has at most one point. Otherwise take an ordinary point $x\in C$. For $s\in F$ disjoint from $A$, the boundary of $B(x,s)$ consists of the poles indexed by $s$. A vector outside the box has a neighbourhood fixing a coordinate where it disagrees with $x$ outside $s$. When $k\notin s$, the neighbourhood of $p_k$ requiring $y(k)>x(k)$ also misses the box. The poles indexed by $s$ belong to its closure by the [closure calculation](urysohn.md). Hence $C\cap B(x,s)$ is clopen in $C$ and contains $x$, so $C\subseteq B(x,s)$. Taking $s=\mathbb N\setminus(A\cup\{i\})$ for each coordinate $i$ forces $C=\{x\}$. Thus the pole indices of each nondegenerate connected subset belong to $F$, and any two such subsets contain a common pole.

For connectedness of the whole space, a separation into nonempty open sets would give two disjoint closed sets each containing poles for a member of $F$, by the [closure calculation](urysohn.md). $\blacksquare$

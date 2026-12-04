---
value: true
status: lean
lean: instance
---
The [argument with intact lattices](has-dispersion-point.md) also gives connectedness of the whole tree. Let $C$ be a subset of the tree, put $A=\{k:p_k\in C\}$, and suppose $A\notin F$. Fix two distinct points in $C$. On the open subspace of nodes and poles indexed by $A$, construct a continuous map to the discrete two-point space which distinguishes these two points.

Take the exceptional labels to be $A$ together with the finitely many labels of the chosen points. On the lattices with those labels use clopen partitions of $P$ to interpolate the prescribed values at the chosen points and the bottom point, agreeing at each surviving pole. On all other lattices assign every child its parent's value. Their poles are absent from the subspace, and their labels form a member of $F$, so the tail condition holds at every node. This separates the two points in $C$. Consequently every nondegenerate connected subset contains poles for a member of $F$, and any two such subsets meet. $\blacksquare$

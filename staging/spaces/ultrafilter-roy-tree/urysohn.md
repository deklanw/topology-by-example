---
value: true
status: lean
lean: instance
---
Given distinct points $x,y$, prescribe the values $0$ at $x$ and $8$ at $y$ in the Khalimsky line. Assign $8$ to the root and each pole unless it is $x$. On the finitely many labels occurring at these points, the totally separated lattice $P$ admits continuous maps interpolating the prescribed values and the value assigned to its bottom point $b$. Indeed, disjoint clopen sets can separate any finite collection of points of $P$.

For each other label, assign the values recursively down the tree. Start at the designated pole value on the lowest level of $P$. Move towards the parent value along consecutive integers of the Khalimsky line, then keep the parent value on all later levels. Repeat the initial value for one level if necessary so that each step preserves the specialization order between adjacent levels. The resulting map is continuous on each lattice and eventually equals the parent value for all but finitely many labels at each parent. It therefore gives a continuous map on the tree. The points $0$ and $8$ in the Khalimsky line have neighbourhoods with disjoint closures, whose inverse images separate the original points. $\blacksquare$

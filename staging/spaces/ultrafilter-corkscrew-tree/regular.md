---
value: true
status: lean
lean: instance
---
Fix $p\in U$ with $U$ open. In each corkscrew write $U_{w,n}=i_{w,n}^{-1}(U)$. If the corkscrew contains $p$, choose an open neighbourhood $S_{w,n}$ of its preimage whose closure lies in $U_{w,n}$ and misses $a^+$ unless $p=b_n$. Take $S_{w,n}=\varnothing$ when the corkscrew misses $p$. Also choose an open $E_{w,n}$ with closure inside $U_{w,n}\setminus\{a^+\}$, containing $a^-$ whenever $a^-\in U_{w,n}$ and empty otherwise. These choices use [regularity of the corkscrew](../tychonoff-corkscrew/regular.md).

Construct a set $V$ by finite depths. Include the root or a pole precisely when it equals $p$. Include $(w,n,c)$ when $c\in S_{w,n}$, or when $w\in V$ and $c\in E_{w,n}$. Construct $K$ by the same recursion with $\overline{S_{w,n}}$ and $\overline{E_{w,n}}$. Induction gives $p\in V\subseteq K\subseteq U$. On each corkscrew the trace of $V$ is $S_{w,n}$, with $E_{w,n}$ added when $w\in V$. These traces agree at their common positive end. Every $w\in V$ lies in $U$, so its trace condition for $U$ puts negative ends in $V$ for an $F$-large set of labels. Hence $V$ is open.

The corkscrew traces of $K$ are closed by the same formula. At a node outside $K$, only $\overline{S_{w,n}}$ can contribute negative ends to $K$. This set is empty for all but at most one label, since the corkscrews at $w$ are pairwise disjoint. The complement of $K$ is consequently open. Thus $K$ is a closed neighbourhood of $p$ contained in $U$. $\blacksquare$

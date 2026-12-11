# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Global coalition numbers of specified unicyclic graph families

## Original statement

    Let $G$ belong to any of the twenty unicyclic graph families specified below, and let $a$ be the central vertex designated by that family in Figures 3–5. Write $n=|V(G)|$ and let $N_G(a)$ be the open neighborhood of $a$. Conjecture 56 asserts that every such graph satisfies
    $$
    \operatorname{GC}(G)=n-|N_G(a)|+1.
    $$
    
    A set is globally dominating if it dominates both $G$ and its complement on the same vertices. A set dominates a graph if each vertex outside the set has a neighbor in the set. Two disjoint sets are global coalition partners if each fails to be globally dominating and their union is globally dominating. A global coalition partition is a partition of the vertex set into nonempty blocks such that each block has a distinct partner in the same partition. The global coalition number $\operatorname{GC}(G)$ is the maximum number of blocks in such a partition.

## Source or original work

    Marcin Anholcer, Nazli Besharati, Doost Ali Mojdeh and Mohammad Reza Samadzadeh, Global coalitions in graphs, arXiv:2509.15386v4 (25 October 2026). Section 7, Conjecture 56, page 29. The families and the designated centers are specified in Section 5 and Figures 3–5.

## Definitions and assumptions

    All graphs are finite, simple and undirected. Start with the indicated cycle and the off-cycle vertex $a$ when specified. Attach direct leaves exactly at the vertices in the listed support set, with an independently arbitrary positive number at each. A strong child of $a$ is an additional off-cycle vertex joined to $a$ and to its own independently arbitrary positive number of leaves. The strong children and all leaves are distinct. The cycle edges and specified attachment edges are the entire edge set. Write $k$ for the number of strong children.
    
    - On the five-cycle $(a,b,c,d,e)$, take $k\ge 1$. In order, the direct-leaf support sets for $U_{5_5},\ldots,U_{5_{10}}$ are $\varnothing,\{a\},\{e\},\{a,e\},\{b,e\},\{a,b,e\}$.
    - On the four-cycle $(a,b,c,d)$, the family $U_{4_4}$ has $k=0$ and support set $\{a,b,d\}$. The families $U_{4_7},\ldots,U_{4_{10}}$ have $k\ge 1$ and support sets $\{d\},\{a,d\},\{b,d\},\{a,b,d\}$, respectively.
    - On the triangle $(a,b,c)$, the families $U_{3_7},U_{3_8},U_{3_9}$ have $k\ge 1$ and support sets $\{a,c\},\{b,c\},\{a,b,c\}$, respectively.
    - For the remaining triangle families, $a$ is outside the triangle and is joined to the triangle vertex $t$. The allowed $(k,\text{support set})$ in each family is given below.
    
    | Family | Strong children | Direct-leaf support set |
    | --- | --- | --- |
    | $U_{3_{11}}$ | $k=1$ | $\{a\}$ |
    | $U_{3_{12}}$ | $k\ge 2$ | $\varnothing$ |
    | $U_{3_{13}}$ | $k\ge 2$ | $\{a\}$ |
    | $U_{3_{15}}$ | $k=1$ | $\{a,t\}$ |
    | $U_{3_{16}}$ | $k\ge 2$ | $\{t\}$ |
    | $U_{3_{17}}$ | $k\ge 2$ | $\{a,t\}$ |

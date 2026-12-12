# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Real roots of clique polynomials of biconnected flat graphs

## Original statement

    Let $G=(V,E)$ be a finite simple undirected graph. Assume that $G$ is two-vertex-connected, contains no $K_5$, and that every edge belongs to at most two triangles. Write $c_k(G)$ for the number of $k$-vertex cliques, with $c_0(G)=1$, and let $\omega(G)$ be the size of a largest clique. The ordinary clique polynomial is
    $$C(G,x)=\sum_{k=0}^{\omega(G)}c_k(G)x^k.$$
    Prove or disprove that for every such graph $G$, every $z\in\mathbb{C}$ satisfying $C(G,z)=0$ lies in $\mathbb{R}$.

## Source or original work

    Hossein Teimoori Faal, Sums of Polynomials and Clique Roots, 2021 preprint. Section Four, Conjecture Four dot Two, page five.

## Definitions and assumptions

    Two-vertex-connected means that $G$ has at least three vertices, is connected, and remains connected after deleting any single vertex and its incident edges. For each edge $\{u,v\}\in E$, the number of vertices adjacent to both $u$ and $v$ is at most two.

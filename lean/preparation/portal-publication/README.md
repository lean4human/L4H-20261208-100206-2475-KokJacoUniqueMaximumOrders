# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kok’s Conjecture 2.4 on orders of linear Jaco graphs with a unique maximum-degree vertex

## Original statement

    Does the finite linear Jaco graph $J_n(x)$ of order $n\ge 3$ have exactly one vertex of maximum degree if and only if $n=2\lfloor t\varphi\rfloor+(t-1)$ for some integer $t\ge 3$, where $\varphi=(1+\sqrt{5})/2$? The right-hand side uses the terms of OEIS A035336 beginning at index $3$. The conjecture states as a consequence that these terms are $p$-graphical among finite linear Jaco graphs, with $p(G)=|V(G)|$ for graphs with a unique maximum-degree vertex.

## Source or original work

    Johan Kok, Integer sequences with conjectured relation with certain graph parameters of the family of linear Jaco graphs, arXiv:2507.16500v1, 22 July 2025, §2.2, Conjecture 2.4, printed page 5.

## Definitions and assumptions

    Use the finite simple undirected graph on $v_1,\ldots,v_n$. The construction starts with the path $v_1v_2v_3$ and isolated remaining vertices. In increasing order $i=3,\ldots,n-1$, join $v_i$ to the longest available initial segment $v_{i+1},v_{i+2},\ldots$ with resulting degree at most $i$. Equivalently, set $r_i=2i-\#\{j:1\le j<i,\ i\le r_j\}$ and join $v_i$ to $v_j$ for $1\le i<j\le n$ and $j\le r_i$. Maximum degree is the ordinary undirected degree. The first two OEIS terms have indices $1,2$ and values $2,7$. The source restricts the parameter to $t\ge 3$.

# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Lee–Vindas-Meléndez–Wang Conjecture 5.3 on Ehrhart coefficients under a generalized snake suffix swap

## Original statement

    For any generalized snake word $w=\varepsilon a_1\cdots a_n$ with $n\ge 0$ and each $a_j\in\{L,R\}$, let $P(w)$ be its generalized snake poset. Write $L(w;t)$ for the Ehrhart polynomial of its order polytope $\mathcal O(P(w))$. Thus $L(w;t)$ counts lattice points in $t\mathcal O(P(w))$ at each nonnegative integer $t$.
    
    Number the positions in $w$ from left to right, with $\varepsilon$ at position $1$. For $1\le i\le n+1$, let $\varphi_i(w)$ swap $L$ and $R$ at every position at least $i$, leaving $\varepsilon$ fixed. Is it true that for every such $w$ and $i$ and every positive integer $k$,
    $$[t^k]L(\varphi_i(w);t)\le [t^k]L(w;t)?$$

## Source or original work

    Eon Lee, Andrés R. Vindas-Meléndez, and Zhi Wang, “Generalized Snake Posets, Order Polytopes, and Lattice-Point Enumeration,” arXiv:2411.18695v2 (27 February 2026). §5, Conjecture 5.3, printed and PDF p. 29. Definition 4.17 (p. 26) gives the swap and its indexing. Definitions 2.1–2.2 (p. 3) and §§2.2–2.3 (pp. 5–6) give the words, posets, and polynomials.

## Definitions and assumptions

    In Definition 2.2, the starting poset $P(\varepsilon)$ has covers $1\prec 0$, $2\prec 0$, $3\prec 1$ and $3\prec 2$. At step $j$, add the elements $2j+2$ and $2j+3$ and the covers $2j+3\prec 2j+1$, $2j+3\prec 2j+2$ and $2j+2\prec u_j$. Here $u_j=2j-1$ when $j=1$ and $a_1=L$, or when $j\ge 2$ and $a_{j-1}\ne a_j$. In all other cases $u_j=2j$. The order polytope consists of the points in $[0,1]^{2n+4}$ satisfying $x_a\le x_b$ for every cover $a\prec b$. The swap is allowed at every listed position, irrespective of the adjacent letters.

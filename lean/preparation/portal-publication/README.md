# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Genkin's unique multiset-sum conjecture for groups with cyclic Sylow 2-subgroups

## Original statement

    Let $n\ge 2$ be an integer and let $G$ be a finite abelian group, written additively, whose Sylow $2$-subgroup is cyclic. Suppose that $g=(g_0,\ldots,g_{n-1})$ is a family in $G$ with unique multiset sums (UMS) in the sense of Definition 1.
    
    Explicitly, for every vector of nonnegative integer multiplicities $k=(k_0,\ldots,k_{n-1})\in\mathbb{Z}_{\ge 0}^n$ satisfying
    $$
    \sum_{i=0}^{n-1} k_i=n,\qquad
    \sum_{i=0}^{n-1} k_i g_i=\sum_{i=0}^{n-1}g_i,
    $$
    we have $k_i=1$ for every $i$.
    
    Prove that
    $$
    |G|\ge 2^n-2^{\lfloor\log_2 n\rfloor}.
    $$

## Source or original work

    Vadim Genkin, Unique multiset sums in finite abelian groups: odd order, gluing, and the small cases, arXiv:2612.19109v1 (1 December 2026). Manuscript dated November 2026. Section 9, Conjecture 24, printed p. 10. Definition 1, printed p. 1.

## Definitions and assumptions

    The integer $n$ is at least two. The group $G$ is finite and abelian, with a cyclic Sylow $2$-subgroup, which may be trivial if $G$ has odd order. The indexed family $g$ has exactly $n$ entries and satisfies the displayed natural-multiplicity UMS condition. Here $\lfloor\log_2 n\rfloor$ is the greatest nonnegative integer $r$ with $2^r\le n$.

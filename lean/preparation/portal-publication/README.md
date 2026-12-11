# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The limiting ratio for triangular lattice colorings

## Original statement

    Determine the exact value of $\lim_{n\to\infty} f(n)/n$. The formal target is $\lim_{n\to\infty} f(n)/n=0$.

## Source or original work

    Gaston A. Brouwer, Jonathan Joe, Abby A. Noble, and Matt Noble. Problems on the Triangular Lattice. arXiv:2405.12321v1, 20 May 2024. DOI 10.48550/arXiv.2405.12321. The second sentence of Question 3 on page 8 in Section 2.

## Definitions and assumptions

    For each positive integer $n$, take the following patch of the unit triangular lattice in the Euclidean plane.
    
    $$T_n=\left\{\left(i+\frac{j}{2},\frac{\sqrt{3}\,j}{2}\right)\,\middle|\, i,j\in\mathbb{Z}_{\ge 0},\ i+j<n\right\}.$$
    
    A coloring with a palette of $k$ colors assigns one of those colors to each point. Unused colors are allowed. A proper coloring uses at least two colors on every triple of distinct points that forms an equilateral triangle, including every orientation and side length. Let $f(n)$ be the least $k$ admitting a proper coloring of $T_n$.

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

## Source attribution

Authors: Gaston A. Brouwer, Jonathan Joe, Abby A. Noble, Matt Noble

Location: The second sentence of Question 3 on page 8 in Section 2.

Brouwer, Joe, Noble and Noble posed the exact limit question and obtained an upper bound of one third. They credit Braxton Carrigan and also cite the Lyall–Magyar student research program for the underlying minimum-color question.

Previous manuscript commit: `bc6f80884536a7bf9f149b7914ab2ee2ad8a95c1`

## 中文题名

三角格最少着色数与行数之比的极限

## 中文题面

确定 $\lim_{n\to\infty} f(n)/n$ 的精确值。形式化目标是证明 $\lim_{n\to\infty} f(n)/n=0$。

## Mathematical value

The minimum palette size grows without bound, as shown in the paper. A zero limiting ratio would establish sublinear growth in the number of rows.

## 中文价值说明

论文证明最少着色数随行数增大而无界增长。若该比值极限为零，则最少着色数相对于行数是次线性增长的。

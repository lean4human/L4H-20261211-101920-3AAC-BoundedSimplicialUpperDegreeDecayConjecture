# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Dorogovtsev and Krapivsky’s upper-degree decay conjecture for dimension-capped simplicial complexes

## Original statement

    For every positive integer $m$, let $C_m(n)$ be the generation-$n$ complex of the dimension-capped deterministic model $\mathrm{DSC}(m)$ defined below. For each nonnegative integer $k$, let $D_m(k,n)$ count the $(m-1)$-simplices of upper degree exactly $k$ in $C_m(n)$, and let $N_{m-1}(n)$ count all $(m-1)$-simplices in that complex. The upper degree of a simplex of dimension $m-1$ is the number of $m$-simplices that contain it. Set
    $$p_m(k,n)=\frac{D_m(k,n)}{N_{m-1}(n)}.$$
    
    Prove the conjecture that for every such $m$ the limit $p_m(k)=\lim_{n\to\infty}p_m(k,n)$ exists for each fixed $k\ge0$, and that there is a finite real constant $A_m>0$ such that
    $$\lim_{k\to\infty}p_m(k)\,[g_+(m)]^k=A_m,$$
    where $g_+(m)$ is the leading eigenvalue of the face-count matrix below. The order of limits is first generation at fixed upper degree, then upper degree in the limiting distribution.

## Source or original work

    S. N. Dorogovtsev and P. L. Krapivsky, Deterministic simplicial complexes, arXiv preprint, 2025. Section Three, subsection B, paragraph immediately after Equation One Hundred Six, page eleven.

## Definitions and assumptions

    Start with a single vertex at generation zero. At each synchronous step retain all existing nonempty faces. For every old simplex of dimension less than $m$, give it a fresh vertex of its own and adjoin that vertex to each subset of the simplex, including the empty subset. Each such union is a face of the next generation. The fresh labels are distinct across steps and parent faces, and distinct from the initial vertex. For any early generation with $N_{m-1}(n)=0$, set $p_m(k,n)=0$. These generations do not affect the limit.
    
    For $0\le i,j<m$ the face-count matrix of the recurrence on dimensions zero through $m-1$ has entries
    $$B_m(i,j)=\delta_{ij}+\binom{j+1}{i},$$
    where $\delta_{ij}$ is one for equal indices and zero otherwise, and the binomial coefficient is zero when $i>j+1$. The number $g_+(m)>1$ is the largest real eigenvalue of $B_m$.

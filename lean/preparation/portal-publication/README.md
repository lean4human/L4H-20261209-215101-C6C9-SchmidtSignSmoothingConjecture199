# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Schmidt’s Conjecture 1.99 on magic sign-smoothing transformations of Dirichlet inverses

## Original statement

    Schmidt's Conjecture 1.99 asserts that both $B_1$ and $B_2$ are bounded in each of the following two cases. Write $a=\operatorname{sgn}(f(1))$.
    
    - **(C.1)–(C.2).** If $f(n)$ has constant sign on the positive integers, the predicted eventual signs of $s_1[g]$ and $s_2[g]$ are $-a$ and $a$, respectively.
    - **(C.3)–(C.4).** If $f$ takes both strictly positive and strictly negative values, the predicted eventual signs of $s_1[g]$ and $s_2[g]$ are $a$ and $-a$, respectively.
    
    For each clause the thesis gives this sign through $\operatorname{sgn}(f(M_i[g]))$. When $B_i$ is nonempty and bounded, $M_i[g]=\max B_i$, and the corresponding equality at $f(M_i[g])$ is included. When $B_i$ is empty there is no positive cutoff at which to evaluate $f$, and only the eventual-sign assertion is used.

## Source or original work

    Maxie Dion Schmidt, Factorization Theorems and Canonical Representations for Generating Functions of Special Sums, PhD dissertation, Georgia Institute of Technology, 2022. arXiv:2209.12287v1 (25 September 2022). Appendix A.1, Definitions 1.96–1.98 and Conjecture 1.99 (C.1)–(C.4), printed pp. 90–91 (PDF pp. 107–108). Dirichlet inversion is defined in §2.3.3, Definition 2.29, printed p. 33 (PDF p. 50).

## Definitions and assumptions

    Let $f: \mathbb{Z}_{>0}\to\mathbb{R}$ be nonconstant and invertible under Dirichlet convolution. Write $g=f^{-1}$ for its Dirichlet inverse, so $f*g=g*f=\varepsilon$, where $\varepsilon(1)=1$ and $\varepsilon(n)=0$ for $n>1$. The real-valued convention makes the signs in the conjecture meaningful. The hypothesis sentence in the thesis imposes no multiplicativity or growth condition.
    
    For $n\ge 0$, define
    $$
    p_1(n)=[q^n]\prod_{m\ge1}(1+q^m),\qquad
    p_2(n)=[q^n]\prod_{m\ge1}(1+q^m)^{-1}.
    $$
    These are coefficients of formal power series. Put
    $$
    s_1[g](n)=\sum_{j=1}^{n}g(j)p_1(n-j),\qquad
    s_2[g](n)=(-1)^n\sum_{j=1}^{n}g(j)p_2(n-j).
    $$
    For $i=1,2$, let $B_i$ be the set of positive cutoffs $N$ for which $\operatorname{sgn}(s_i[g](n))$ is not constant over $n\ge N$. This is the set whose supremum is $M_i[g]$ in Definition 1.98. Use $\operatorname{sgn}(0)=0$.

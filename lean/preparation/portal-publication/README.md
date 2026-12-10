# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gawron–Ulas Conjecture 3.5 on periodic signs of weighted composition sums

## Original statement

    For every such $m$ and $k$, the least positive eventual period of $(\varepsilon_{m,k}(n))_{n\ge 0}$ is $2p$. That is, $2p$ is the least positive integer $d$ for which there exists a nonnegative integer $N$ such that $\varepsilon_{m,k}(n+d)=\varepsilon_{m,k}(n)$ for every $n\ge N$.
    
    If $k\ge 2p$, there is a nonnegative integer $a$ such that, for every nonnegative integer $j$,
    $$
    \varepsilon_{m,k}(a+j)=
    \begin{cases}
    1,&j\bmod 2p<p,\\
    -1,&j\bmod 2p\ge p.
    \end{cases}
    $$
    The starting index $a$ allows for a cyclic shift of the two blocks of length $p$.

## Source or original work

    Filip Gawron and Maciej Ulas, “Signs behaviour of sums of weighted numbers of compositions”, arXiv:2401.17386v1 (30 January 2024). §3, Remark 3.4 and Conjecture 3.5, p. 8. The composition count and weighted sum are defined in §1, pp. 1–2.

## Definitions and assumptions

    Let $m$ be a positive even integer, put $A=\{1,\ldots,m\}$ and $p=m+1$, and let $k$ be a nonnegative integer. For nonnegative integers $i,n$, let $c_A(i,n)$ count the ordered lists of exactly $i$ parts from $A$ whose sum is $n$. Parts may repeat, and the empty list counts once for $i=n=0$. With $0^0=1$, define
    $$
    S_{A,k}(n)=\sum_{i=0}^{n}(-1)^i i^k c_A(i,n),
    \qquad
    \varepsilon_{m,k}(n)=\operatorname{sgn}\bigl((-1)^n S_{A,k}(n)\bigr),
    $$
    where $\operatorname{sgn}(0)=0$.

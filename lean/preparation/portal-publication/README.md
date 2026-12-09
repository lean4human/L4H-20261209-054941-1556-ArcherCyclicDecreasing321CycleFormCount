# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Counting decreasing-pattern avoiders with a 321-avoiding standard cycle form

## Original statement

    For positive integers $n,k$, let $A_n(\delta_k;321)$ consist of the single cycles $\pi$ on $\{1,\ldots,n\}$ for which the one-line word $\pi(1)\cdots\pi(n)$ avoids $\delta_k=k(k-1)\cdots 1$ and the standard cycle word
    $$
    C(\pi)=(1,\pi(1),\ldots,\pi^{n-1}(1))
    $$
    avoids $321$. Determine $a_{n,k}=|A_n(\delta_k;321)|$.
    
    Prove the following exact enumeration. With $m=n-1$, it is
    $$
    a_{n,k}=
    \begin{cases}
    1 & n=1,\ k=2,\\
    0 & k\le 2,\ (n,k)\ne(1,2),\\
    S_{m,k} & 3\le k\le 5,\\
    \dfrac{1}{m+1}\binom{2m}{m} & k\ge 6.
    \end{cases}
    $$
    Here $S_{m,k}$ is the finite sum below. Take subsets $P,V\subseteq\{1,\ldots,m\}$ of equal size with increasing listings $p_1<\cdots<p_s$ and $v_1<\cdots<v_s$, satisfying $p_i<v_i$ for every $i$. Form $w_0,\ldots,w_m$ by setting $w_0=0$, $w_{p_i}=v_i$, and filling the positions outside $P$ in increasing order with the values outside $V$ in increasing order. Let
    $$
    E_{P,V}=\{(w_j,w_{j+1}):0\le j\le m\},\qquad w_{m+1}=0.
    $$
    For $e\in E_{P,V}$ put $D_1(e)=1$ and, for $r\ge 1$, define
    $$
    D_{r+1}(x,y)=\sum_{\substack{(u,v)\in E_{P,V}\\u<x,\ v>y}}D_r(u,v).
    $$
    Then
    $$
    S_{m,k}=\sum_{(P,V)}\mathbf{1}\!\left[\sum_{e\in E_{P,V}}D_k(e)=0\right],
    $$
    where the outer sum runs over the matched subset pairs just described and $\mathbf{1}[\cdot]$ is the indicator.

## Source or original work

    Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, and Millie Jeske, Pattern-restricted cyclic permutations with a pattern-restricted cycle form, arXiv:2408.15000v1 (27 August 2024). Section 4, p. 15, first open question. The definitions are in Sections 1 and 2.

## Definitions and assumptions

    A pattern occurrence uses a subsequence in strictly increasing positions with the stated relative order. The cycle starts at $1$ and follows $\pi$ until every label has appeared once. For $n=1$ the identity is a single cycle. In the finite sum, subtracting $1$ from each cycle label puts $0$ at the root. The division in the Catalan term is exact.

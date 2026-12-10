# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The Chen–Chow conjecture for membranes as printed in arXiv v1

## Original statement

    Let $d\ge 2$ and $k\ge 0$ be integers. Consider a real array $a_{w,\tau}$ indexed by every word $w$ of length $\ell\le k$ on $\{1,\ldots,d\}$ and every permutation $\tau\in\Sigma_\ell$. Write $e$ for the empty word paired with its unique permutation.
    
    Assume the two-parameter shuffle identities as printed in Definition 2.6 and Theorem 2.10 of arXiv:2610.16724v1. For every ordered pair $(u,\alpha),(v,\beta)$ of positive lengths $m,n$ with $m+n\le k$, require
    $$
    a_{u,\alpha}a_{v,\beta}
    =\sum_{\pi,\lambda\in\operatorname{Sh}(m,n)}
    a_{(uv)\circ\pi^{-1},\,\lambda\circ(\alpha\triangleright\beta)^{-1}\circ\pi^{-1}}.
    $$
    Here $uv$ is the concatenated word viewed as a function of positions, $\alpha\triangleright\beta$ acts by $\alpha$ and $\beta$ on the first and second blocks, and each shuffle preserves the order within both blocks. When either input is $e$, the right-hand side is the coordinate indexed by the other input. In particular $a_e^2=a_e$.
    
    Must there exist a membrane $X:[0,1]^2\to\mathbb R^d$ that is biaffine on each closed rectangle of some finite uniform rectangular grid, and whose $k$-truncated signature equals $a$? The grid has a positive number of subdivisions on each axis. The signature has coordinate $1$ at $e$, and at every nonempty $(w,\tau)$ its coordinate is
    $$
    \int_{\Delta_\ell\times\Delta_\ell}
    \prod_{i=1}^{\ell}(\partial_s\partial_t X_{w_i})(s_i,t_{\tau(i)})\,
    d\mathbf s\,d\mathbf t,
    \qquad
    \Delta_\ell=\{z\in[0,1]^\ell\mid z_1\le\cdots\le z_\ell\}.
    $$

## Source or original work

    Carlos Améndola, Gabriel Riffo and Leonard Schmitz. Universal Varieties for Signatures of Membranes. arXiv:2610.16724v1, 12 October 2026. DOI 10.48550/arXiv.2610.16724. Conjecture 6.10, p. 32.

## Definitions and assumptions

    Integers $d\ge 2$ and $k\ge 0$. The array is real. Require the printed shuffle identities for every ordered pair with total length at most $k$, including pairs involving the empty word.

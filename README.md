# Selected-sum norm bound for projective measurements of arbitrary rank

## Original statement

Let $k,n\geq2$ and $d>0$. Take any $k$ projective measurements with $n$ labelled outcomes on $\mathbb C^d$. For $S_j=\sum_xP_{j_x|x}$ set $M=\max_{j\in[n]^k}\|S_j\|_{\mathrm{op}}$. Let $\lambda_{k,n}$ be the largest real root of $\mu_{k,n}(z)=(1-n^{-1}\frac{d}{dz})^k z^n$. Then $M\geq\lambda_{k,n}$. If the tuple satisfies the spectral condition in Definition 2, then $M=\lambda_{k,n}$. That condition requires some integer $r>0$ with $d=nr$, rank $r$ for every effect, and $\det(zI-S_j)=\mu_{k,n}(z)^r$ for every $j$.

## Source or original work

Designolle and Farkas, version one, arbitrary-rank extension of Theorem 9 in the selected-sum subsection.

## Definitions and assumptions

Take projective measurements on a nonzero finite-dimensional complex space, with at least two settings and two outcomes. The effects may have unequal rank or be zero.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Optimality of the selected-sum upper bound

https://arxiv.org/pdf/2609.20728v1

Paper 6b2dcbd3c99e03ca523e0382 / 3 / section-v1

SHA-256: 994a5b8a97ae47294fe0d9a658f06f30f3deef9a3f11cbe1e397eb414844f904

p. 7, Section V.A, paragraph after Theorem 9, arbitrary outcome rank

remain valid at arbitrary outcome rank

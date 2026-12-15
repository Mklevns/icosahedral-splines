# [R] The centred icosahedral star: jump model and degree propagation

This is the mathematical part of an earlier computational referee supplement for the **centred** star (c = 0). The working notes cite it as [R]. Its reproduction section is omitted: that section and its certificates depend on the `ecc-prover` verifier, which is not public. The independent computations in `../computations/` (in particular `star_audit.py`) and the Lean files in `../lean/` replace it.

## Proposition

Let $P$ consist of the twelve points obtained by cyclically permuting $(0,\pm1,\pm\varphi)$ with independent signs, where $\varphi=(1+\sqrt5)/2$. Cone every triangular face of their convex hull to the origin. On this closed tetrahedral vertex star $\Delta$, with no boundary conditions, the dimension of the space of $C^1$ splines of total degree at most $d$ is

$$
\dim S^1_d(\Delta)=30\binom{d+1}{3}-10\binom{d+3}{3}+36d+11
\qquad (d\ge 2).
$$

The values for $d=2,3,4,5$ are $13,39,105,231$. For $d=0,1$ there are only global polynomials. The quadratic quotient by global polynomials is the natural three-dimensional representation of the full icosahedral group, with inversion acting by minus the identity. All dimensions hold over $K=\mathbb Q(\sqrt5)$ and over $\mathbb R$ by extension of scalars.

## 1. The exact jump model

Write $R=K[x,y,z]$, $R_m$ for its homogeneous part of degree $m$, and $h_m=\binom{m+2}{2}$ for $m\ge0$, zero otherwise. The link has 12 vertices, 30 edges and 20 triangular faces. Adjacent vertices have dot product $\varphi$. Orient each edge by increasing vertex index. Put $n_{ij}=p_i\times p_j$, $L_{ij}(x)=n_{ij}\cdot x$. For one pair of adjacent tetrahedra, equality of values and first derivatives across the shared radial face is equivalent to divisibility of the difference by $L_{ij}^2$. This follows by taking the normal linear form as the first coordinate and comparing its constant and linear coefficients.

Choose an orientation of the link sphere. Each oriented primal edge specifies a dual edge by the orientation of the sphere. A homogeneous jump of degree $m$ on this dual edge is $L_{ij}^2 q_{ij}$ with $q_{ij}\in R_{m-2}$. Denote the signed incidence map by

$$
D_m:\bigoplus_{ij} R_{m-2}\longrightarrow\bigoplus_i R_m,
\qquad
(D_m q)_i=\sum_{j\sim i}\epsilon_{ij}L_{ij}^2 q_{\{i,j\}},
$$

where $\epsilon_{ij}=+1$ at the smaller endpoint and $-1$ at the larger. Reversing every sign leaves the kernel unchanged. The equations say the sums around the dual two-cells vanish. Since the link is a sphere, these boundaries span all dual graph cycles over $K$. One can therefore choose one polynomial and integrate jumps along paths to all remaining tetrahedra. Uniqueness is up to one global polynomial. Along lower-dimensional faces the connected stars propagate equal jets. All interior face forms are homogeneous, so the degrees split. Thus

$$
\dim S^1_d=\binom{d+3}{3}+\sum_{m=2}^d \dim\ker D_m.
$$

This argument also applies if the twelve link vertices are moved independently by positive radial rescalings while preserving the fan. Each shared plane stays unchanged. The geometric group action on the bounded mesh can disappear even when the dimension remains the same.

## 2. The exceptional quadratic modes

For $a\in K^3$ take $q_{ij}=n_{ij}\cdot a$ with $i<j$. At vertex $i$ the incidence sign makes the formula use $p_i\times p_j$ for every neighbor $j$. These five normals form a regular pentagon centered at zero in the orthogonal plane. The sum of their third tensor powers vanishes. Indeed a cubic restricted to a circle has only angular frequencies $\pm1,\pm3$, and all four sum to zero over the five equispaced angles. Contracting with $a,x,x$ proves $D_2q=0$. The normals span three-space, so this is an injection. The script also checks the three columns and their independence algebraically.

For $g\in I_h$, the coefficient of an edge maps to its image with the product of $\det g$ and the sign of reordering the endpoints. The determinant accounts for orientation of the link. At each vertex use $\det g$ times the pullback action on quadrics in the two normal variables. The identity $(gu)\times(gv)=\det(g)g(u\times v)$ makes $a\mapsto q$ equivariant for the natural action. The system in `ico_degree2.json` uses three coordinates per vertex, in the basis $u^2,uv,v^2$ for two independent linear forms perpendicular to the ray. It keeps all 30 edges and 12 vertex blocks. The excess in the natural representation is one, giving three dimensions. The coordinates in the scripts use $1,\varphi$ internally and $1,\sqrt5$ in the verifier.

The full monomial matrix has 72 rows and 30 columns. Its indicated 27 by 27 minor is 10 modulo 11 under $\varphi\mapsto 4$, or $\sqrt5\mapsto7$. Hence the rank is at least 27. Together with the three modes, this proves equality and identifies the quotient representation.

## 3. Why the cubic rank suffices

Let $J_i=(L_{ij}^2:j\sim i)\subset R$ and $J=\sum_iJ_i$. The distinct normal directions at each ray give at least three distinct projective points in a two-dimensional space. Their squares span the whole space of binary quadrics by the Vandermonde determinant. In suitable coordinates $J_i=(u,v)^2$, so $\dim(J_i)_m=h_m-3$ for $m\ge2$. The only omitted monomials are $w^m,uw^{m-1},vw^{m-1}$.

Also $J=(x,y,z)^2$. To see this, a linear functional on all quadrics annihilating every $(J_i)_2$ gives a quadratic form on coefficient vectors by evaluation on squares. It vanishes on every plane $p_i^\perp$. A nonzero quadratic cannot have three distinct planes as factors. Polarization then proves the assertion.

Put $B=\ker(\bigoplus_i J_i\xrightarrow{\sum} J)$. The image of the graded jump map $D$ lies in $B$ and

$$
\dim B_m=12(h_m-3)-h_m=11h_m-36\quad(m\ge 2).
$$

In degree three this is 74. The specified 74 by 74 minor of the 120 by 90 matrix is 1 modulo 11 at the same root. Consequently $\operatorname{im}D_3=B_3$.

It remains to exclude relations appearing for the first time in higher degrees. Let $F$ be the free graded module on bases of all twelve $(J_i)_2$, with generators in degree two. The free map $F\to J$ factors through the surjection $F\to\bigoplus J_i$. A constant change of basis reduces the images of the 36 generators to the six degree-two monomials and 30 zeros. Its kernel is generated by degree-two relations for the zeros and degree-three relations between the six monomials. For the latter assertion, split any relation by target monomial $M$. The degree-two divisors of $M$ are connected by single-variable exchanges, since one can replace any excess factor by a missing factor of the desired divisor. Each exchange yields a relation in degree three multiplied by a monomial. Such differences span all coefficient vectors with sum zero over the divisors of $M$.

The kernel of $F\to J$ surjects onto $B$, so $B$ is generated in degrees two and three. In particular $B_m=R_{m-3}B_3$ for $m\ge3$. Since $\operatorname{im} D$ is a graded submodule containing $B_3$, equality holds in every degree at least three. This proves

$$
\dim\ker D_m=30\binom m2-11\binom{m+2}{2}+36\quad(m\ge3).
$$

The first three such values are 16, 51, 105. Adding the three degree-two modes and the global polynomials gives the proposition. The same calculations show that $B/\operatorname{im}D$ has dimension three, concentrated in degree two.

## 4. Interpreting the comparison runs

`star_audit.py` uses sparse elimination over the exact quadratic field, without modular reduction. The Alfeld and Worsey–Farin examples have the barycenter of a regular tetrahedron as center. The latter uses all four face centroids. The octahedron uses the signed coordinate unit vectors. The other center tested is $(1,3,7)/100$ in the same coordinates. A displaced center is a control, with no claim that it realizes generic rank.

For the original face quotient, the degree-$m$ homogeneous trace on piece polynomials is the number of fixed tetrahedra times the trace $t_m$ on $R_m$. The trace on constraints is the signed count of fixed internal faces times $t_m-t_{m-2}$. Swapping adjacent tetrahedra negates the jump. A preserved plane has normal eigenvalue $\pm1$, so its square contributes no sign. The script computes $t_m$ via the generating series $1/\det(I-tg)$, then takes character inner products. The full-core raw bound sums positive differences, each weighted by its character degree. The net bound first subtracts the global polynomial representation. Taking positive parts degree by degree gives a different, often sharper bound. No such sums are implicit in a one-character ECC certificate.

For the octahedron an independent formula is $\sum_{k=0}^3\binom3k\binom{d-2k+3}{3}$ with out-of-range binomials taken as zero. Expand the eight piece polynomials in the eight products of indicators of positive coordinate half-spaces. Each indicator coefficient for a subset must be divisible by every corresponding squared coordinate, hence by their product. Conversely these conditions suffice.

For context, compare [DiPasquale and Villamizar, Theorems 1.2 and 1.3](https://arxiv.org/abs/2005.13043), [Schenck on Alfeld splits](https://www.sciencedirect.com/science/article/pii/S0021904514000288) and [Guzmán, Lischke and Neilan, Theorem 4.8](https://www.ams.org/mcom/2022-91-338/S0025-5718-2022-03746-7/S0025-5718-2022-03746-7.pdf). The comparison establishes explicit computations. It does not establish that these values have never appeared elsewhere.

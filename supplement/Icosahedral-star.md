# The displaced icosahedral star in every degree

A proof supplement for the 14 December 2026 draft *Quadratic C¹ splines on the icosahedral vertex star with a displaced centre*. This is a mathematical argument with one small, independently reproducible determinant calculation. It makes no claim of publication priority or Lean verification.

## Theorem

Let $P$ consist of the twelve points obtained by cyclically permuting $(0,\pm1,\pm\varphi)$ with independent signs, $\varphi=(1+\sqrt5)/2$. Cone the twenty triangular faces of $I=\operatorname{conv}P$ to any $c\in I^\circ$. For unrestricted scalar $C^1$ splines of total degree at most $d$ on the resulting partition,

$$
\operatorname{rank} D_2(c)=27,\qquad \operatorname{rank}D_3(c)=74,
$$

$$
\boxed{\dim S^1_d(\Delta_c)=30\binom{d+1}{3}-10\binom{d+3}{3}+36d+11\quad(d\ge2).}
$$

In degrees 0 and 1 the dimensions are 1 and 4. In degrees 2 through 5 they are 13, 39, 105 and 231. The result extends to every admissible projective image by the weighted pullback of Lemma 1 in the draft. We work over the reals, so the centre may have arbitrary real coordinates.

## 1. Geometry and homogeneous pieces

Translate the origin to $c$, write $v_i=p_i-c$, and identify vectors and covectors by the ordinary dot product. Write $R=\mathbb R[X_1,X_2,X_3]$ and $R_m$ for its homogeneous degree-$m$ part, of dimension $h_m=\binom{m+2}{2}$. Each triangle $f=ijk$ provides a basis $v_i,v_j,v_k$. Its positive volume factor is $d_f=|\det(v_i,v_j,v_k)|$. All shared face planes pass through the translated origin, so smoothness splits by homogeneous degree.

Write $\mathcal S_m$ for the homogeneous spline space. The jump across a radial face is $L_{ij}^2q_{ij}$ for $L_{ij}=(v_i\times v_j)\cdot X$ and $q_{ij}\in R_{m-2}$. Signed sums around each vertex of the link give $D_m$. The dual two-cell boundaries generate the cycle space because the link is a sphere. Thus compatible jumps integrate to piece polynomials uniquely up to one global polynomial. In particular
$$
\dim\mathcal S_m=h_m+\dim\ker D_m,\qquad
\dim S^1_d=\sum_{m=0}^d\dim\mathcal S_m.
$$

The key fact is $p_i\cdot p_j=\varphi$ on every edge. The five neighbors of $i$ lie in the plane $p_i\cdot x=\varphi$ and form a regular pentagon. Set
$$
H_i=\varphi-p_i\cdot c,\qquad Z=\{i:H_i=0\}.
$$

**Exceptional-set lemma.** $Z$ lies in a single triangular face, allowing the empty set. To prove this, antipodes cannot both be exceptional. If $i,j$ are nonadjacent and nonantipodal then $p_i\cdot p_j=-\varphi$. The maximum of $(p_i+p_j)\cdot x$ on $I$ is at most $2\varphi$. At the two selected vertices its value is $2$, and at each other vertex both terms are at most $\varphi$. The inequality is strict at an interior point. Thus the exceptional vertices form a clique. The neighbors of each vertex induce a pentagon, so every clique is contained in a face. The position vectors of a face are independent since the origin lies strictly inside $I$.

## 2. Quadratics via vertex gradients

Polarize each quadratic as $B_f(X,X)$ with $B_f$ symmetric bilinear. The vector $g_i$ representing $B_f(v_i,-)$ is independent of the incident face by $C^1$ matching and connectedness of the incident triangles. The complete compatibility system is
$$
g_i\cdot v_j=g_j\cdot v_i\quad(ij\in E). \tag{1}
$$
Indeed these equalities make the three specified rows in each face basis symmetric and hence determine a unique $B_f$. Along the common span of $v_i,v_j$, the two gradients agree by linearity. Euler's identity also gives equality of the values.

### Explicit modes, including exceptional centres

Choose $b\in\mathbb R^3$ and scalars $a_i$ satisfying
$$
H_i a_i=b\cdot p_i,\qquad g_i=b+a_i p_i. \tag{2}
$$
Then $g_i\cdot v_j=b\cdot(p_i+p_j-c)$ on every edge. At an exceptional vertex require $b\perp p_i$ and leave $a_i$ free. Since the exceptional $p_i$ are independent, the parameter space always has dimension $(3-|Z|)+|Z|=3$.

These parameters inject into the quotient by global quadratics. If $g_i=A(p_i-c)$ for a symmetric $A$, subtracting the equations for each antipodal pair shows that each of the six axes is an eigenline of $A$. Distinct axes are never orthogonal, so $A=\lambda I_3$. Then $b+\lambda c=(\lambda-a_i)p_i$ for all $i$, forcing $b=-\lambda c$ and $a_i=\lambda$. Equation (2) gives $\lambda\varphi=0$. All parameters vanish.

This construction gives actual spline representatives by inverting a three-by-three basis on each triangle. Where all $H_i$ are nonzero it is a rational formula in $c$. It makes no assertion about the smallest degree of polynomial generators in edge coordinates.

**What happens on the exceptional planes.** If $H_i=0$, set $b=0$, $a_i=1$ and all other $a_j=0$. The resulting spline is
$$
s_i(X)=\tfrac12\max(0,p_i\cdot X)^2,\qquad X=x-c.
$$
Indeed $p_i\cdot v_i=2$, every neighbor pairs to zero, and the other six vertices pair negatively. Thus the five tetrahedra incident to $p_i$ carry the positive piece and all others the zero piece. Its jumps lie on the five edges of the neighbor pentagon, whose radial faces are coplanar. At a triple intersection the three modes are exactly three such truncated powers. At ordinary centres, equation (2) instead gives the modes using three independent choices of $b$.

### Completeness without symbolic minors

A row dependence of (1) is an antisymmetric weight $w_{ij}=-w_{ji}$ on edges with
$$
\sum_{j\sim i}w_{ij}v_j=0.
$$
Let $s_i=\sum_jw_{ij}$. Dotting with $p_i$ gives $H_i s_i=0$. Also $\sum_i s_i=0$ by antisymmetry. Summing $\sum_j w_{ij}p_j=s_i c$ over $i$ now gives $\sum_i s_i p_i=0$. The exceptional-set lemma forces every $s_i=0$. Thus every dependence satisfies the fixed equations $\sum_jw_{ij}p_j=0$. Conversely those fixed equations imply $s_i=0$ by dotting with $p_i$ and therefore hold at every centre.

Write $p'_i$ for $p_i$ with $\varphi$ replaced by $1-\varphi$. Only the fixed vertex coordinates are conjugated. Directly
$$
\sum_{i=0}^{11}p_i(p'_i)^T=0,\qquad
\sum_{j\sim i}p_j(p'_j)^T=-p_i(p'_i)^T.
$$
The first identity uses independent signs and $\varphi(1-\varphi)=-1$. The second follows by pairing antipodes, since the neighbors select one point from each other antipodal pair.

At each vertex, the solutions of $\sum_{j\sim i} w_{ij}p_j=0$ form a two-dimensional space, since any three neighbors span three-space. By the second identity the solutions are precisely $w_{ij}=u_i\cdot p'_j$ with $u_i\perp p'_i$. This parametrization is injective because the conjugate neighbors also span. Antisymmetry says
$$
u_i\cdot p'_j+u_j\cdot p'_i=0.
$$
On one triangle define $A p'_i=u_i$ at all three vertices. Their vectors form a basis by conjugating the nonzero determinant. The three edge equations and three diagonal conditions make $A$ skew-symmetric. Along a neighboring triangle the same $A$ works, since the difference at its new vertex is orthogonal to all three vectors of that triangle. Propagate through the connected dual graph. Conversely any skew $A$ works. Hence (1) has exactly three independent row dependencies.

There are 36 unknowns and 30 equations, giving $\dim\mathcal S_2=36-27=9$. Modulo the six global quadrics this leaves exactly the three modes (2). Therefore $\operatorname{rank}D_2=30-3=27$. The weights $w$ are dependencies of the gradient system. They need not coincide coordinate by coordinate with the jump variables $q$.

## 3. Cubics via a fixed determinant

Write each cubic as $T_f(X,X,X)$ for a symmetric trilinear form $T_f$. Assign the 36 coordinates of $g_i=T_f(v_i,v_i,-)$ at the vertices and one scalar $t_f=T_f(v_i,v_j,v_k)$ per face. These 56 parameters specify the ten entries on each triangle, nine with a repeated index and one with three different indices. On edge $ij$, matching gradients requires only equality of $T_f(v_i,v_j,-)$ across the edge. Its values on $v_i,v_j$ already agree, leaving one scalar equation per edge.

Order each edge's two other vertices $k,l$ so that $f=ijk$, $f'=ijl$, $\det(v_i,v_j,v_k)=d_f$ and $\det(v_i,v_j,v_l)=-d_{f'}$. Expand $v_l$ in the first basis by Cramer's rule and require $T_f(v_i,v_j,v_l)=t_{f'}$. With $z_f=t_f/d_f$ the equation is
$$
z_f+z_{f'}=
\frac{C_i g_i\cdot v_j+C_j g_j\cdot v_i}{d_f d_{f'}}, \tag{3}
$$
where $C_i=\det(v_l,v_j,v_k)$ and $C_j=\det(v_i,v_l,v_k)$. In particular the two $z$ coefficients have the **same sign**.

To check that $C_i$ depends only on $i$, order the five neighbors around $i$ by the outward orientation of the faces. The triple $l,j,k$ is predecessor, current, successor in that order. Around $j$ the analogous triple is $k,i,l$, cyclically equivalent to $i,l,k$. This order is unchanged as $c$ moves inside. Three successive vertices of a regular pentagon have the same oriented triangle area at every position around it. The determinant is that signed double area times signed distance from $c$ to the pentagon plane. Thus $C_i$ is constant across incident edges for fixed $c$ and vanishes precisely where $H_i=0$.

Suppose a row dependence gives weight $w_{ij}=w_{ji}$ to (3). Comparing the coefficients of $z_f$ and of $g_i$ gives
$$
\sum_{e\subset f}w_e=0,\qquad C_i\sum_{j\sim i}u_{ij}v_j=0,\qquad
u_{ij}=\frac{w_{ij}}{d_f d_{f'}}=u_{ji}. \tag{4}
$$
For $i\notin Z$, dot the vector equation with $p_i$ to get $\sum_j u_{ij}=0$, hence $\sum_j u_{ij}p_j=0$.

Choose a triangle $F\supseteq Z$. Keep the equations at the nine vertices outside $F$. They involve exactly the 27 edges other than the three in $F$. This gives the **fixed** square matrix
$$
M_F[(i,a),\{j,k\}]=
\begin{cases}
(p_k)_a&i=j,\\
(p_j)_a&i=k,\\
0&\text{otherwise}.
\end{cases} \tag{5}
$$

Use lexicographic edges and rows $(i,a)$, $a=0,1,2$. Generate vertices by taking $(s,t)$ in $(-1,-1),(-1,1),(1,-1),(1,1)$ in that order and successively left-rotating $(0,s,t\varphi)$ by $0,1,2$ positions. For $F=(0,1,2)$ the determinant is
$$
8\,536\,064+13\,811\,712\varphi\equiv6\pmod{11},\quad\varphi\mapsto4.
$$
It suffices to verify the residue. The map is valid since $4^2-4-1=11$. Face transitivity carries (5) to any other face by invertible row changes and permutations. The accompanying checker also computes all twenty determinants.

Consequently $w$ vanishes off $F$. Each edge of $F$ belongs to another triangle whose two other weights vanish. The first condition in (4) kills that last weight. Thus (3) has 30 independent rows at every interior centre. We obtain
$$
\dim\mathcal S_3=56-30=26,\qquad
\dim\ker D_3=26-10=16,\qquad
\operatorname{rank}D_3=90-16=74.
$$

## 4. Propagation to every degree

At vertex $i$ the five neighbor directions in the quotient by the ray $v_i$ form the rays of a complete fan with five distinct oriented directions. Indeed the face determinants maintain a consistent nonzero sign for consecutive directions as $c$ moves from 0. Their positive successive angles stay strictly between 0 and $\pi$ and their sum stays $2\pi$ by continuity. Hence at least three distinct unoriented lines occur. Their squared forms span the binary quadrics by Vandermonde independence. Thus $J_i=(L_{ij}^2:j\sim i)$ is the square of a two-variable linear ideal, with $\dim(J_i)_m=h_m-3$ for $m\ge2$.

The sum $J=\sum_iJ_i$ is the full square of the homogeneous maximal ideal. Indeed a linear functional on quadrics annihilating that sum gives a quadratic in the coefficients of a linear form by evaluation on its square. It vanishes on at least three distinct planes $v_i^\perp$, hence is zero. Polarization proves the assertion.

Let $B=\ker(\bigoplus J_i\to J)$ for the sum map. In degree $m\ge2$ we have $\dim B_m=11h_m-36$. The image of $D$ lies in $B$. Since $\dim B_3=74$, the cubic calculation proves equality in degree three.

To see why this suffices, take a free module on bases of the twelve spaces $(J_i)_2$ in degree two. Its map to $J$ factors through a surjection onto $\bigoplus J_i$. The kernel of the composite thus surjects onto $B$. After a constant change of generators the composite sends six generators to the six quadratic monomials and 30 to zero. Its kernel is generated in degrees two and three. Indeed, among the quadratic divisors of any monomial one can pass from one divisor to any other by single-factor exchanges, each giving a multiple of a cubic relation. Differences along such exchanges generate all relations in that multidegree. Therefore $B_m=R_{m-3}B_3$ for $m\ge3$ and the graded image of $D$ equals $B$ in those degrees.

It follows that $\dim\ker D_m=30\binom m2-11h_m+36$ for $m\ge3$. Summing and adding the three extra quadratics proves the theorem.

## 5. A uniform conic test

Suppose $(p_i-c)^TA(p_i-c)=0$ for all $i$, with $A$ symmetric. Subtraction for opposite vertices gives $Ac=0$. Thus $p_i^TAp_i=0$ for all $i$. Independent sign flips force each off-diagonal entry to vanish. The three remaining cyclic equations are $a+\varphi^2 b=b+\varphi^2 d=d+\varphi^2 a=0$, which force $a=b=d=0$. This excludes a common conic, including a degenerate one, for every interior centre. It does not exclude special subconfigurations or other projective conditions.

## 6. Scope and references

Whiteley's [1990 draft, §6, Propositions 15–16 and Corollary 17](https://www.researchgate.net/profile/Walter-Whiteley/publication/271516580_The_Geometry_of_Bivariate_Ci-Splines/links/54ca793c0cf22f98631b01ad/The-Geometry-of-Bivariate-Ci-Splines.pdf) treats cell spheres and generic independence. His [1996 chapter, Theorem 11.3.2](https://www.researchgate.net/profile/Walter-Whiteley/publication/239568905_Some_matroids_from_discrete_applied_geometry/links/0f317534f23e15589f000000/Some-matroids-from-discrete-applied-geometry.pdf) proves projective invariance of cofactor spaces. [Nixon, Schulze and Whiteley, §11.2, Proposition 12](https://www.mdpi.com/2076-3417/11/24/11946) gives the generic count. The matrix of (1) is Kalai's hyperconnectivity matrix restricted to the graph, as defined in [Crespo Ruiz and Santos, §1](https://escholarship.org/content/qt7n514431/qt7n514431_noSplash_b6eed3ec5708c28d18d4282289f8a9bb.pdf). It is distinct from the ordinary Euclidean rigidity matrix. A generic matroid comparison gives no automatic transfer at these special coordinates.

The fixed determinant is the only numerical lemma in this proof. The standard-library script checks it by exact Bareiss elimination and independently by modular elimination. The ECC JSON proves injectivity of (5) at one face. The reduction from splines to that matrix and the all-centres quantifier are mathematical arguments given here, outside the JSON. This proof does not require the draft's syzygy-generator degrees or orbit-intersection computations.

Run these commands in the unpacked folder with Python 3.10 or later. The second command uses the repository's schema 0.1 verifier at commit 9c13feb.

```sh
python check.py
python /path/to/ecc-prover/verifiers/verify_cert.py fixed27.json
```

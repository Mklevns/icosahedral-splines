# C¹ splines on the icosahedral vertex star with a displaced centre

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25240992.svg)](https://doi.org/10.5281/zenodo.25240992)

Cone the 20 faces of the regular icosahedron to **any** interior point c. The space of C¹ piecewise polynomials of degree ≤ d on the resulting 20 tetrahedra then has dimension

  30·C(d+1, 3) − 10·C(d+3, 3) + 36d + 11   (d ≥ 2),

independently of c: 13, 39, 105, 231, … For a generic vertex star the quadratic count would be 10. So the icosahedral star carries three extra quadratic modes, and they persist on an open set of centre positions. The same holds after any admissible projective map.

**Start with [`NOTE.md`](NOTE.md)**: the statement, an explicit formula for the three modes, the proof outline, what is machine-checked, and the literature.

## Verification status

| Claim | How it is checked |
|---|---|
| Exceptional-set lemma | Lean (`lean/IcoExceptional.lean`) |
| Quadratic gradient system has rank 27 at every interior centre | Lean (`lean/IcoConjugate.lean`, `finrank_solC`) |
| The fixed 27 × 27 determinant is nonzero for all 20 faces | Lean (`lean/IcoFixed27.lean`) |
| Cubic edge system has rank 30 at every interior centre (Cramer step) | Lean (`lean/IcoCubic.lean`, `cubic_independent`) |
| C¹ splines ↔ the gradient and trilinear systems: homogeneous splines have dimension 9 (deg 2) and 26 (deg 3) | Lean (`lean/IcoReduction.lean`, `finrank_Spl2`, `finrank_Spl3`) |
| Homogeneous decomposition: dim S¹₂(Δ_c) = 13 and dim S¹₃(Δ_c) = 39 | Lean (`lean/IcoTotal.lean`, `finrank_S1le2`, `finrank_S1le3`) |
| Propagation to all degrees | Paper argument; exact ranks of D₄ and D₅ agree at four centres (`computations/`) |
| rank D₂ = 27, jump formulation, every interior centre | Independent exact proof in Singular (`computations/`, `notes/WRITEUP.md` §3) |

Lean 4.36.0 with Mathlib (pinned). Axioms: `propext`, `Classical.choice`, `Quot.sound` only. There is no `sorry` and no `native_decide`.

## Layout

| Path | Contents |
|---|---|
| `NOTE.md` | The short note |
| `lean/` | Standalone Lake project with seven modules: shared definitions, the exceptional-set lemma, the fixed determinant, the quadratic rank, the cubic Cramer step, the spline-to-system reductions, and the dimensions 13 and 39; see `lean/README.md` |
| `supplement/` | The all-centres proof supplement and its standalone checker |
| `computations/` | Exact computations over Q(φ): Singular scripts with outputs, and Python (`verify_allcentres.py`, `star_audit.py`, …) |
| `notes/` | Dated working notes: the longer write-up, status table and literature check. `R-centred-star.md` covers the centred case |

## Checking

```sh
cd lean && lake exe cache get && lake build        # Lean, about 2.5 min on top of the Mathlib cache
python3 -I computations/verify_allcentres.py        # exact re-check of the supplement's lemmas, about 1 s
python3 -I computations/gale_check.py               # the Gale-duality identities of NOTE §2a
python3 supplement/check.py                         # the supplement's own checker (standard library only)
```

The Singular scripts need Singular 4.x; `computations/README.md` lists what each one does.

## Authorship and AI assistance

Author: Mklevns. The work was done with AI assistance:
- the computations, the Lean formalisation and the notes with Anthropic's Claude;
- the all-centres argument in `supplement/` with OpenAI's ChatGPT. It was then checked independently by separate exact code and by the Lean proofs.

Claims not machine-checked are marked as paper arguments. Expert review is welcome; please open an issue.

## Licence and citation

Code (Lean, Python, Singular): Apache-2.0 (`LICENSE`). Text (`*.md`): CC-BY-4.0 (`LICENSE-docs`). Cite as: Mklevns, *C¹ splines on the icosahedral vertex star with a displaced centre: proofs, computations and Lean formalisation*, Zenodo, [doi:10.5281/zenodo.25240992](https://doi.org/10.5281/zenodo.25240992) (concept DOI, all versions; v1.0.3 is [doi:10.5281/zenodo.25247815](https://doi.org/10.5281/zenodo.25247815), v1.0.2 is [doi:10.5281/zenodo.25243799](https://doi.org/10.5281/zenodo.25243799), v1.0.1 is [doi:10.5281/zenodo.25240993](https://doi.org/10.5281/zenodo.25240993)). See `CITATION.cff` for details.

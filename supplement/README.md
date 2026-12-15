# All-centres proof supplement

`Icosahedral-star.md` proves the dimension formula for every interior centre. `check.py` (standard library only) checks its one numerical lemma, the fixed 27 × 27 determinant, and reproduces `fixed27.json`. That file is a certificate in the schema of the (currently private) `ecc-prover` verifier.

**Provenance.** The supplement was produced with OpenAI's ChatGPT and supplied by the author. It is kept verbatim, except that the final paragraph's command refers to the `ecc-prover` verifier, which is not public.

**Independent checks:**
- every lemma, by separate exact code (`../computations/verify_allcentres.py`);
- the exceptional-set lemma, §2's dependency count, the fixed determinant and §3's Cramer step, in Lean (`../lean/`).

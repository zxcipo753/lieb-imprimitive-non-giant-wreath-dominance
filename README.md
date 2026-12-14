# Unconditional Permanental Dominance for Imprimitive Groups with Non-Giant Primitive Tops

**Peiwei Wu** ([ORCID](https://orcid.org/0009-0008-3096-1669)) and **Qian Peng** ([ORCID](https://orcid.org/0009-0009-2486-2485), [corresponding author](mailto:qianpeng@student.unimelb.edu.au))

**v1.1.0** · December 15, 2026 · [Manuscript](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Zenodo concept DOI](https://doi.org/10.5281/zenodo.25080256)

## Result

Let $A$ be a complex positive semidefinite Gram matrix on $b$ cells of $a$ vectors. Write $P(u)$ for the Gram permanent of a list and let

$$W_{ij}=\inf_{D\succ0}\sqrt{P(D^{1/2}u^i)P(D^{-1/2}u^j)}.$$

For every $a\ge2$, $b\ge5$ and primitive $T\le S_b$ with $A_b\not\le T$, Main Theorem A gives

$$\sum_{\tau\in T}\prod_i W_{i,\tau i}\ \le\ \operatorname{per}A.$$

With positive diagonal, equality holds precisely when the spans of distinct cells are orthogonal. A zero diagonal entry forces both sides to vanish. Trace dominance on the cell kernel transfers to the whole group. A vector-state bound on a base group passes to every subgroup of the corresponding wreath product.

The proof uses a single Gaussian covariance to control the row sums needed to sample an ordered base. For six pairs, an invariant one-factorization of the complete graph accounts for the short cycles. The comparison for the full symmetric top on two or three cells is proved separately. The character criterion in Theorem 4(c) assumes the square specialization of Chollet's inequality. Main Theorem A is independent of that assumption.

## Reading guide

The following statements are used in [Reducing Lieb's permanental dominance conjecture to signed block permanents of orders two, three and four](https://doi.org/10.5281/zenodo.25213236). The present proof is independent of that reduction.

| Citation | Content | Location |
| --- | --- | --- |
| Main Theorem A | Reciprocal comparison for every non-giant primitive top | Theorem 1, (1.3) |
| Corollary A1 | Trace transfer from the block kernel | Section 1, proved in Section 2 |
| Theorem 3 | Full symmetric top on two or three cells, all $a\ge2$ | Section 1, proved in Section 8 |
| Lemma 2.1 | $R_{ij}\ge 1+a x_{ij}$ with $x_{ij}=W_{ij}^2/(P_iP_j)$ | (2.4) |
| Lemma 3.1 | General star and three-cell specialization for $u\le a$, $k>0$, $\theta=2u/[k(k+2)]\le1$ | (3.1), (3.3)–(3.4) |

Sections 4–6 contain the simultaneous estimate, the six-point argument and the group census. Section 7 distinguishes faithful permutation actions of the coordinate groups from the possibly noninjective coordinate projections. Section 9 describes the scope of the finite calculations.

## Reproduction

Use Python 3.9 or later with the standard library. For the independent catalogue comparison use GAP with PrimGrp 3.4.4. The tested versions were Python 3.9.7, GAP 4.14.0 and Tectonic 0.17.0. Run the commands from the repository root.

```sh
python3 -O -I -W error -B verification/verify_all.py
gap -q verification/check_primgrp_provenance.g
(cd paper && tectonic main.tex)
```

The Python verifier reconstructs the small inventories and checks the cycle tests, inclusions, base bounds, finite intervals, matching incidences, tail arithmetic and subsidiary numerical inequalities. It ends with `PASS`. The GAP program reads the catalogue data in the Python source and recomputes the small inventories independently. It ends with `PRIMGRP PROVENANCE AUDIT PASSED`. Both runs use the same digest convention for comparing cycle counts.

| Check | Scope |
| --- | --- |
| Degrees 5–32 | 188 actions, 186 complete cycle inventories and two matching-rank inventories |
| Degrees 33–450 | 1,669 affine actions, 203 product actions and 624 individual records |
| Simultaneous bound | 20 ordered bases, 55 action and cell-size combinations, 524 finite intervals plus the lower range of six pairs treated in the text |
| Large degrees | Initial numerical inequalities for the analytic tail from degree 451 |
| Examples | 541 Gram tests and separate checks of selected identities and kernel examples |

The catalogue supplies completeness and the action identifications. The tests on individual Gram matrices are regression checks. The proofs for arbitrary rank, the equality characterization and the representation-theoretic arguments are in the manuscript.

The material is distributed under [CC BY 4.0](LICENSE).

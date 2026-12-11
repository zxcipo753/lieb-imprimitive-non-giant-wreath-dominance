# Unconditional Permanental Dominance for Imprimitive Groups with Non-Giant Primitive Tops

**Authors:** Peiwei Wu and Qian Peng (corresponding author: `qianpeng@student.unimelb.edu.au`)

## Overview

This repository contains the manuscript (`paper/main.tex`, `paper/main.pdf`) and exact verification suite (`verification/verify_all.py`, plus the optional GAP PrimGrp provenance audit `verification/check_primgrp_provenance.g`) proving unconditional reciprocal-metric block dominance for every imprimitive wreath product with a non-giant primitive top:

- **Main Theorem A:** For every block size $a \ge 2$, every degree $b \ge 5$, every primitive permutation group $T \le S_b$ not containing $A_b$, and every $ab \times ab$ complex Hermitian positive semidefinite matrix $A$ of arbitrary rank,
  $$\sum_{\tau \in T} \prod_{i=1}^b W_{i,\tau i} \le \per A,$$
  where $W_{ij} = \inf_{D \succ 0} \sqrt{P(D^{1/2}u^i)\,P(D^{-1/2}u^j)}$ is the reciprocal-metric block weight. There is no lower cutoff on $a$, $b$, or $ab$.
- **Corollary A1 (Trace transfer):** For every subgroup $H \le S_a \wr T$ with block kernel $K = H \cap S_a^b$, block-diagonal trace dominance on $K$ transfers unconditionally to $\mathrm{PDC}(H)$ on all positive semidefinite inputs.
- **Corollary A2 (Vector states):** If $L \le S_a$ satisfies the vector-state operator bound $\mathcal{P}(L)$, then $\mathcal{P}(H)$ holds for every subgroup $H \le L \wr T$ (with arbitrary top lifts and arbitrary subdirect kernels). Combining this unconditional transfer with the companion operator-level base theorems covers all supersolvable bases, all odd-order bases (via Feit–Thompson without order-four input), and all solvable bases (including $S_4$).
- **Exact dividing line for absolute weights (Theorem 4):** At $a = 2$, $W_{ij} = W_{ij}^{\mathrm{abs}} = \per \lvert [(u_s^i)^* u_t^j]_{s,t} \rvert$ (including on singular Grams); for every $a \ge 3, b \ge 2$ there are real PSD inputs with $\per W^{\mathrm{abs}} > \per A$ (and identity-diagonal counterexamples at $a = 32$ real and every $a \ge 22$ complex). Also proves three-block dominance $\per W \le \per A$ for all $a \ge 2$ and an $O_M(\log b)$ block-size threshold for internally orthogonal directions of multiplicity at most $M$ under the full symmetric top.
- **Subdirect kernel criteria (Theorem 5):** Operator-bounded projection transfer (Goursat fibers), a representation-wise projective-commutator radical isotropy criterion on abelian inertia quotients and abelian inducing stabilizers, and a faithful-coordinate counting-measure Brascamp–Lieb subgroup-order criterion conditional on Zhang's square-Hadamard specialization `(Z)` of Chollet's inequality.
- **Catalogue-free bounds (Theorem 6):** Classification-free proofs in rank $\le 2$ ($b \ge 5$), rank $\le 3$ ($b \ge 9$), uniform fixed-rank degree thresholds for all $a \ge 2$, Jordan prime-cycle discounts ($5 \le b \le 18$), and Babai eventual bounds.

## Repository Contents

- `paper/main.tex` — LaTeX source of the manuscript (39 pages).
- `paper/main.pdf` — Compiled PDF (built with Tectonic with zero warnings and zero overfull/underfull boxes).
- `verification/verify_all.py` — Standalone exact integer/rational Python verifier (standard library only, zero `assert` statements, zero floating-point/complex literals, zero external JSON cycle-count tables).
- `verification/check_primgrp_provenance.g` — Optional GAP script explicitly listing and auditing all 188 small non-giant actions (`5 <= b <= 32`) and all 2,496 middle-range non-giant actions (`33 <= b <= 450`: 1,669 affine IDs, 203 product-action IDs, and 624 residual tuples) against GAP `PrimGrp v3.4.4`.
- `CITATION.cff`, `.zenodo.json`, `LICENSE` — Citation, archival metadata, and licensing.

## Exact Reproduction

Run the standalone Python verifier from the repository root in both standard and `-O` modes:

```sh
OMP_NUM_THREADS=1 python3 -W error -I -B verification/verify_all.py
OMP_NUM_THREADS=1 python3 -O -W error -I -B verification/verify_all.py
```

Both commands exit `0` and produce byte-identical standard output with SHA-256 digest:

```text
7e7c3ea40e8dcff48bd81daa7d0cb473838b1f162e74e11ebe0a44a9fee0ee5a
```

To independently replay the GAP `PrimGrp v3.4.4` catalogue attribution (optional, requires GAP with `PrimGrp`):

```sh
gap -q verification/check_primgrp_provenance.g
```

To rebuild the PDF manuscript:

```sh
tectonic paper/main.tex
```

## License

- Manuscript and documentation (`paper/main.tex`, `paper/main.pdf`, `README.md`): [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
- Verification code (`verification/verify_all.py`, `verification/check_primgrp_provenance.g`): [MIT License](LICENSE).

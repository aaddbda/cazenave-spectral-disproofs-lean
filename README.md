# Cazenave Spectral Graph Table — Complete 42-Row Closure (`v2.0.0`)

Wangchaohong Ke · East China University of Science and Technology, Shanghai, China  
[kewangchaohong@gmail.com](mailto:kewangchaohong@gmail.com) · [ORCID 0009-0005-2875-719X](https://orcid.org/0009-0005-2875-719X)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25622464.svg)](https://doi.org/10.5281/zenodo.25622464) · [Main paper (Rows 1, 4, 10, 15, 20, 36)](paper/cazenave_batch_disproofs.pdf) · [Cones paper (Rows 2, 3)](spectral/paper/cone.pdf) · [Paths paper (Rows 11, 22)](spectral/paper/path.pdf) · [42-row status matrix](docs/CAZENAVE_STATUS_MATRIX.md) · [Original table](https://arxiv.org/pdf/2611.03879v2#page=3)

This is version **2.0.0** of `aaddbda/cazenave-spectral-disproofs-lean` (Concept DOI [`10.5281/zenodo.25622464`](https://doi.org/10.5281/zenodo.25622464)), closing all 42 rows of Cazenave v2 Table 1 (`arXiv:2611.03879v2`) with zero undecided entries across our proofs, disproofs, corollaries, and cited literature.

## Headline Results (`v2.0.0`)

- **Rows 2 & 3 (`spectral/paper/cone.pdf`, `spectral/PathAndCone.lean`)**: general computer-assisted proof of the sharp cone bound $R \ge t + \sqrt{2}$ (equality on two equal cliques sharing a universal vertex), handling arbitrary irregular/disconnected bases with isolated vertices via 689 rational boxes and exact GMP Bareiss inertia checks through $N = 9$ (using Liu–Tang–Zhang `arXiv:2607.18031`).
- **Rows 11 & 22 (`spectral/paper/path.pdf`, `spectral/PathAndCone.lean`)**: general computer-assisted proof of $R \ge r - 1 + \log \rho$ and $2R \ge D + \log \rho$ via a two-arm induced path of length $2r - 2$, 7-layer Cauchy–Schwarz deficit summation, and exact rational checks.
- **Row 10 (`CazenaveBatchDisproofs.lean`)**: disproof via $K_{a^2}$ with two disjoint $a$-subsets joined to hubs and leaves ($a \ge 6600$, $r = 3$, $2R - \rho \le 1 + 8/\sqrt{a+1} < \log 3$). Lean constructs $n = 100{,}000{,}004$ ($a = 10{,}000$) and refutes the universal Rayleigh inequality.
- **Row 36 (`CazenaveBatchDisproofs.lean`)**: exact even-path cutoff at $n = 36{,}930$ (`even_path_iff`, `counterexample_36930`).
- **Rows 1, 4, 15, 20**: elementary reductions with Lean scalar implications and exact small-order verification.

## Conclusions by row

| Row | Result | Machine verification |
|---|---|---|
| 10 | A clique of order a², two disjoint a-subsets, two hubs and two leaves give 2R−ρ < log 3 for integer a ≥ 6600. | `counterexample_100000004` constructs the case a=10000 and refutes the Rayleigh inequality in Lean. |
| 36 | For even paths of order at least four the first failure is at 36930. | `even_path_iff` proves the exact cutoff. `counterexample_36930` includes connectivity. |
| 1 | Negative square energy and a degree classification yield R²−t ≥ n−1. | Lean checks the energy implication. Python checks n=2..5 with integers and fractions. |
| 4, 20 | Interlacing the induced path of order 2r−1 gives both bounds. | The scalar implications `row4_reduction` and `row20_reduction` use explicit hypotheses. |
| 15 | Selected entries of a nonzero minor give k ≤ (1+√ρ)R. | `row15_arcs` checks the finite sums given the two weight estimates. |
| 2, 3 | Both hold outside radius one, for cones over regular graphs and for cones over any disjoint union of cliques. | `cone_regular` checks the regular-base calculation. Section 9 gives the multiple-clique proof. General irregular bases remain open here. |
| 11, 22 | Sampled path, spider and cycle-with-tail families meet the bounds. | No general conclusion. |

The ordered sum in `row10` counts both orientations. Its coefficient is twice the Randić index minus log radius. The proof uses the clique indicator directly. The identification of the universal quadratic-form inequality with the largest eigenvalue bound uses the ordinary spectral theorem externally. For row 36, classification beyond paths invokes [Ilic](https://arxiv.org/abs/2612.21083). The graph inputs for other scalar lemmas and the external theorems cited in the note are separate mathematical arguments. The parameter scans are diagnostics. No claim of priority follows from the literature search.

## Reproduction

Use Lean and Mathlib v4.36.0. Check the archived digests first. Lake may need network access for dependencies. Use Python with assertions enabled. The reported 60-digit arithmetic is mpmath working precision. Quotient-matrix screens use NumPy for the initial pass. The inequalities in the article and exact checks do not depend on a floating-point sign decision.

```bash
set -euo pipefail
sha256sum -c SHA256SUMS.txt
python3 -m pip install mpmath==1.3.0 numpy==2.5.5 sympy==1.14.0
export OPENBLAS_NUM_THREADS=1
python3 scripts/audit.py
python3 scripts/small.py
python3 scripts/check_constants.py
python3 scripts/path36.py
python3 scripts/fan10.py
python3 scripts/cones.py
python3 scripts/families.py
lake exe cache get
lake build 2>&1 | tee receipts/lean_build.log
lake env lean verify_axioms.lean 2>&1 | tee receipts/lean_axioms.log
python3 scripts/audit.py
tectonic -X compile paper/cazenave_batch_disproofs.tex --keep-logs
```

The axiom audit covers all 30 explicit public declarations in the Lean source. The output lists only subsets of `propext`, `Classical.choice`, and `Quot.sound`. The exact proof for row 10 uses Finsets and closed-form bounds. No adjacency matrix of order 100000004 is materialized. The numerical receipt uses a four-cell equitable quotient. The path receipt includes complete zero-based adjacency lists for orders 36928, 36930 and 36932. The source code is distributed under Apache-2.0.

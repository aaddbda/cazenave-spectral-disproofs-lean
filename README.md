# Even paths and Cazenave's fourth-root bound

Wangchaohong Ke · East China University of Science and Technology, Shanghai, China  
[kewangchaohong@gmail.com](mailto:kewangchaohong@gmail.com) · [ORCID 0009-0005-2875-719X](https://orcid.org/0009-0005-2875-719X)

[Two-page note](paper/cazenave_batch_disproofs.pdf) · [Lean source](CazenaveBatchDisproofs.lean) · [Original table, row 36](https://arxiv.org/pdf/2611.03879v2#page=4)

For even n ≥ 4, the path Pₙ satisfies row 36 exactly when n ≤ 36,928. The gap between its radius and its Randić index is 3/2 − √2. The proposed correction (2/(n−2))^(1/4) decreases past that gap. With m = n−2, failure is equivalent to m(m−36928)+1024 > 0.

The Lean theorem `Cazenave.even_path_iff` checks both directions for every even path in this range, using the actual Mathlib radius, an ordered-once sum over edges and a vertex maximum. `Cazenave.path_refutes_row36` includes connectivity. `Cazenave.counterexample_36930` gives the concrete example. The paper also gives a classification for all connected graphs using [Ilic, Theorem 1.1](https://arxiv.org/pdf/2612.21083). This last step uses an external preprint. The formal proof of the path result does not invoke it.

## Reproduction

Use Lean and Mathlib v4.36.0 with Python 3 and mpmath 1.3.0. Run in this directory. Check the shipped files before regenerating any logs. Lake may need network access to obtain the pinned dependencies.

```bash
sha256sum -c SHA256SUMS.txt
python3 -m pip install mpmath==1.3.0
python3 scripts/path36.py
lake exe cache get
set -eo pipefail
lake build 2>&1 | tee receipts/lean_build.log
lake env lean verify_axioms.lean 2>&1 | tee receipts/lean_axioms.log
python3 scripts/audit.py
tectonic -X compile paper/cazenave_batch_disproofs.tex --keep-logs
```

The checks use Python assertions. Run without optimization flags. The JSON contains three complete zero-based adjacency lists. SHA-256 uses compact JSON with no whitespace. The script checks simplicity, degree counts, connectivity, distances from the endpoints and center, the Randić sum and all attained degree scores at 60 digits. The integer sign check does not depend on floating point.

| Order | Exact test | Right side minus radius |
|---:|---:|---:|
|36,928|−72,828|+1.14547 × 10⁻⁶|
|36,930|1,024|−1.61045 × 10⁻⁸|
|36,932|74,884|−1.17760 × 10⁻⁶|

Archival Zenodo Concept DOI: [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25622464.svg)](https://doi.org/10.5281/zenodo.25622464) (`10.5281/zenodo.25622464`). The computational study of other rows is separate. Apache-2.0.

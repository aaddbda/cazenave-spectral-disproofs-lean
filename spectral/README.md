# Two bounds for cones and two for paths

Wangchaohong Ke · East China University of Science and Technology, Shanghai, China  
[kewangchaohong@gmail.com](mailto:kewangchaohong@gmail.com) · [ORCID 0009-0005-2875-719X](https://orcid.org/0009-0005-2875-719X)

These computer-assisted proofs concern [Cazenave v2, Table 1](https://arxiv.org/pdf/2611.03879v2). All graphs are finite, connected, simple and undirected, of order at least two. R is the Randić index with each edge counted once. All logarithms are natural.

* [Rows 2 and 3](paper/cone.pdf) use the two leading eigenvalues of the base of a cone. The proof treats arbitrary irregular bases and isolated vertices. The key inequality is R ≥ λ₂ + √2 when the radius is one. For larger radii the two target inequalities follow from Cazenave's Theorem 31. The [negative square-energy theorem](https://arxiv.org/abs/2607.18031) is used both on the cone and on selected components of its base.
* [Rows 11 and 22](paper/path.pdf) use an induced path, its two endpoints and estimates for the excess degrees along it. In that note k denotes **maximum degree**, independently of the rank convention in the status matrix.

## Replay

Use Python 3.12 with SymPy, a 64-bit Linux system with GNU C++17 and GMP development files, and the pinned Lean and Mathlib 4.36.0 toolchain. Begin in this directory. The manifest excludes local Lake downloads and build products. Preserve the distributed files before replacing any logs.

```bash
set -euo pipefail
sha256sum -c SHA256SUMS.txt --quiet
python3 -B scripts/cone_bounds.py | cmp - receipts/cone_bounds.log
python3 -B scripts/identities.py | cmp - receipts/identities.log
g++ -std=c++17 -O3 -pthread -Wall -Wextra -Werror scripts/small_cones.cpp -lgmpxx -lgmp -o /tmp/small_cones
/tmp/small_cones | cmp - receipts/small_cones.log
python3 -B scripts/path_bounds.py | cmp - receipts/path_bounds.log
sha256sum -c SHA256SUMS.txt --quiet
lake exe cache get
lake build 2>&1 | tee receipts/lean_build.log
lake env lean verify_axioms.lean 2>&1 | tee receipts/lean_axioms.log
python3 -B scripts/audit.py
```

The cone checker accepts 689 rational boxes, with maximum depth 17. The integer cone test runs through base order 9. It uses GMP exact division in the Bareiss recurrence. The elementary square-root bounds use integer square roots or binary search. The decimal margins in `path_bounds.log` are for display. The comparisons and the margins in `path_bounds.json` use exact fractions. The minimum margin in the local deficit check is strictly positive and occurs at degree pair (276,3).

## Formal scope

`PathAndCone.lean` contains 22 exports, all listed in `verify_axioms.lean`. The build and axiom receipts are under `receipts/`. The allowed dependencies are propext, Classical.choice and Quot.sound.

* `path_edge`, `outside_edge`, `quadratic_loss`, `seven_layers`, `large_path` and `path_log_growth` prove scalar and finite-sum estimates.
* `cone_energy`, `cone_mass_bound`, `cone_secants`, `tangent_weight`, `sign_sizes`, `secant`, `cone_projection`, `projection_bound`, `cone_expansion`, `slack_term`, `cone_end` and `cone_conclusion` prove steps in the cone argument. The concluding inequality follows conditionally from the weight bounds, the projection estimate and the scalar inequalities in the paper.
* `switched_edges`, `excess_gap`, `low_vertex_bound` and `order_gap` check the counting arguments and the final integer case split in the cycle note in the full archive (cycles/paper/structure.pdf) with the edge-deficiency and finite-exclusion results as hypotheses.

External theorems, spectral decompositions, the induced-path construction, the application of the counting arguments to graphs, and the finite verifiers are outside the Lean proof. Read the two notes and replay the exact programs alongside the Lean lemmas. The project makes no claim of a full Lean formalization or independent peer review.


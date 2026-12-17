# Horizontal shear breaks the force-free barrier in solar coronal free energy, in Lean

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_solar-mhs-virial-free-energy).

Selected results from Lemma 0, Theorems 1, 2A, 2B, 2C, 3 and 4 and Corollary 3A of the paper are
proved here in Lean 4: the pressure- and gravity-immune weak identity for classical fields on a box,
the closed-form, Schur-complement and steady-flow lower bounds, pointwise and integral inequalities
for the Shor hierarchy and its isotropic-pressure equivalence, the rectangular-pixel kernels, the radial cavity profile with its first Bessel root, and
the first-order noise expansion and the χ threshold bound for Gaussian noise. All rows but one use
only Lean's standard axioms; a second form of the χ guard, for any statistic with a chi-square tail,
takes one published tail bound as a stated hypothesis.

The three-dimensional cavity field of Theorem 1, the statistical limits of Theorem 4 and the numerical
results of Sections 4–6 are not part of this directory. The [guide](WHAT_TO_READ.md) lists every
result with what it takes as given.

## How to verify

Install [Lean via elan](https://lean-lang.org/install/), Git, Bash, Python 3 and GNU coreutils. In
this directory run

```sh
bash scripts/check.sh
```

Lake uses the toolchain and dependencies pinned in this directory. The command checks the statement
hashes, builds the project and checks the axioms of each declaration in
[the map](CLAIM_MAP.tsv) against [AUDIT.md](AUDIT.md). A successful run ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](LICENSE).

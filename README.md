# Horizontal Shear Breaks the Force-Free Barrier in Solar Coronal Free Energy

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source with figures, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Horizontal Shear Breaks the Force-Free Barrier in Solar Coronal Free Energy*.

## Summary

Measuring the free magnetic energy stored in the solar corona from photospheric vector magnetograms has been stalled for four decades: unknown photospheric gas pressure and gravity push classical Chandrasekhar–Aly virial estimates below zero on raw data, while force-free extrapolations depend on ad hoc preprocessing and disagree by up to a factor of twelve. We develop a preprocessing-free convex theory of coronal free-energy lower bounds directly from the three-dimensional magnetohydrostatic equations. Detached spherical cavities show that photospheric data cannot bound coronal free energy from above without coronal priors, isolating lower bounds as the natural model-free observable. Horizontally divergence-free test fields cancel unknown gas pressure and gravity identically, yielding closed-form lower bounds, a tighter pointwise Schur-complement semidefinite program, and a boundary-pinned Maxwell-stress Shor relaxation whose isotropic slack matches thermal gas pressure. On four raw X-class active regions from Hinode and SDO/HMI, these bounds recover positive coronal energy reservoirs even where classical virial integrals turn negative.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/solar_mhs_virial_free_energy_v1.pdf` | Frozen `v1` manuscript PDF (26 pages) |
| `paper/solar_mhs_virial_free_energy.tex` | Public LaTeX source for `v1` |
| `paper/figures/` | Five vector figure PDFs |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`59` mapped declarations across `20` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`59` mapped declarations: `58` proved directly — including the unconditional Chernoff Gaussian guard — and `1` proved given a general chi-square tail bound as an explicit hypothesis, `0` custom axioms; 3D cavity field of Theorem 1, Kantorovich–Rubinstein step of Theorem 2A, statistical limits of Theorem 4, and numerical magnetogram analyses remain in paper):** We verify in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`), checked with `lake comparator` using `nanoda 0.4.32`, the pressure- and gravity-immune weak identity and lower bounds of Theorems 2A–2C for classical fields, pointwise and integral inequalities for the Shor hierarchy of Theorem 3 with selected parts of Corollary 3A and Lemma 0, the radial cavity profile of Theorem 1 with its first Bessel root, and the first-order noise expansion and `χ` threshold bound for independent standard Gaussian noise of Theorem 4. The three-dimensional cavity field of Theorem 1, the Kantorovich–Rubinstein step of Theorem 2A, the statistical limits of Theorem 4, and the numerical analyses of Sections 4–6 remain outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

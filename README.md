# Horizontal Shear Breaks the Force-Free Barrier in Solar Coronal Free Energy

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/HOFVP.MFTPZ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25567379  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25325912

## Abstract

Measuring the free magnetic energy stored in the solar corona from photospheric vector magnetograms has been stalled for four decades. Unknown photospheric gas pressure and gravity push classical Chandrasekhar–Aly virial estimates below zero on raw data, while force-free extrapolations depend on ad hoc preprocessing and disagree by up to a factor of twelve. Here we develop a preprocessing-free convex theory of coronal free-energy lower bounds directly from the three-dimensional magnetohydrostatic equations. Detached spherical cavities show that photospheric data cannot bound coronal free energy from above without coronal priors, isolating lower bounds as the natural model-free observable. Horizontally divergence-free test fields cancel unknown gas pressure and gravity identically. This gives closed-form lower bounds, a tighter pointwise Schur-complement semidefinite program, and a boundary-pinned Maxwell-stress Shor relaxation whose isotropic slack matches thermal gas pressure. On four raw X-class active regions from Hinode and SDO/HMI, these bounds recover positive coronal energy reservoirs even where classical virial integrals turn negative.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_solar-mhs-virial-free-energy/tree/main/lean . Checked with lake comparator and nanoda 0.4.32. All 51 checked statements (the parts of Lemma 0, of Theorems 1, 2A, 2B, 2C, 3 and 4, and of Corollary 3A) are proved unconditionally using only Lean's three standard axioms. In Lemma 0 (1), Lean proves the edge estimate for B_z that is Hölder continuous on the whole rectangle. In Lemma 0 (2), equation (4) is proved for volumes in which the exterior field has finite energy. Theorem 4 (3) is proved for independent Gaussian noise of the horizontal field, with no error in the vertical component. The criterion (11'), Conjecture 7.4, the numbers in Theorem 4, the remark on discretized problems and the comparison with (14) in Corollary 3A, the convergence in law in Theorem 4 (3), and all tables, benchmarks and observational results are not formalized in Lean.

Theorem numbers as in version 2 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000222&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_solar-mhs-virial-free-energy/

## Contents

- `paper/solar_mhs_virial_free_energy_v2.pdf`: the paper (v2, 26 pages).
- `paper/solar_mhs_virial_free_energy_v2.tex`: its LaTeX source.
- `paper/figures/fig1_prior_vs_this_paper.pdf, paper/figures/fig2_theory_hierarchy.pdf, paper/figures/fig3_ar10930_raw_vs_schur.pdf, paper/figures/fig4_sdo_hmi_atlas.pdf, paper/figures/fig5_controls_robustness.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- The replay archive (data and analysis programs) stays with version 1 on Zenodo: https://doi.org/10.5281/zenodo.25325913 .
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 06:18:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981402** (`2026-12-24 06:27:04 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

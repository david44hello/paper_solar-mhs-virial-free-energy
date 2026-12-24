<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000222](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000222&version=1).**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_solar-mhs-virial-free-energy/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Horizontal Shear Breaks the Force-Free Barrier in Solar Coronal Free Energy

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_solar-mhs-virial-free-energy).

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_solar-mhs-virial-free-energy/


Checked with lake comparator and nanoda 0.4.32. All 51 checked statements (the parts of Lemma 0, of Theorems 1, 2A, 2B, 2C, 3 and 4, and of Corollary 3A) are proved unconditionally using only Lean's three standard axioms. In Lemma 0 (1), Lean proves the edge estimate for B_z that is Hölder continuous on the whole rectangle. In Lemma 0 (2), equation (4) is proved for volumes in which the exterior field has finite energy. Theorem 4 (3) is proved for independent Gaussian noise of the horizontal field, with no error in the vertical component. The criterion (11'), Conjecture 7.4, the numbers in Theorem 4, the remark on discretized problems and the comparison with (14) in Corollary 3A, the convergence in law in Theorem 4 (3), and all tables, benchmarks and observational results are not formalized in Lean.

Theorem numbers as in version 2 of the paper.

This folder proves the main results of the paper: Lemma 0, Theorems 1, 2A, 2B, 2C, 3 and 4, and Corollary 3A. Together they are 51 theorems in Lean, because the results have many parts. A few sentences of Section 2, Corollary 3A and Theorem 4 and all numerical parts are not formalized; the [guide](WHAT_TO_READ.md) lists them.

- **No unproved result is assumed.** No theorem has a published result or a step of the paper as a hypothesis. The hypotheses are conditions on the objects, as in the paper: the field is in equilibrium, its photospheric values are given, the test field vanishes on the walls, and so on. Where a condition differs from version 1 of the paper, the guide says so.
- All proofs use only Lean's three standard axioms.
- The one file with open proofs is `RegistryChallenge.lean`. It states the 51 compared theorems for an independent check with `lake comparator`.

Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). `CLAIM_MAP.tsv` has one line on the scope of each statement, and [AUDIT_NOTES.md](AUDIT_NOTES.md) has further notes.

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
lake comparator --config comparator.json
```

The script scans the sources, builds the library, the challenge and the solution, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. The comparator checks that the library proves exactly the statements of the challenge.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.

# Lean 4 formalization: Horizontal Shear Breaks the Force-Free Barrier in Solar Coronal Free Energy

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_solar-mhs-virial-free-energy).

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

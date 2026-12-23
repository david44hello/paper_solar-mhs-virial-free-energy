# Horizontal Shear Breaks the Force-Free Barrier in Solar Coronal Free Energy

Lean 4 formalization of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25325912](https://doi.org/10.5281/zenodo.25325912)).

The free magnetic energy of the solar corona is the energy that a magnetic field has above the potential field with the same vertical component on the photosphere. In Lean it is defined as the energy of the field minus this potential field. That this is the difference of the two energies is not among the statements. The paper asks what a measured photospheric field says about this energy when the gas pressure and the density in the corona are unknown.

## What is proved

The main results of the paper are proved from Lean's three standard axioms and Mathlib. No published result is taken as a hypothesis. The guide in the [`lean` folder](lean/README.md) lists where a statement differs from the paper and which parts are not formalized.

1. **The potential field of a rectangular part of the photosphere** (Lemma 0). Its boundary values, a bound that grows only like a logarithm at the edge if the vertical field is Hölder continuous, the influence of the flux outside the rectangle, and closed formulas for rectangular pixels.
2. **No upper bound** (Theorem 1). To an equilibrium with a continuous field, a continuous positive pressure, finite magnetic energy, finite free energy and a field-free ball above the photosphere, in which the pressure is large enough, one can add a magnetic cavity in this ball. The photospheric field stays the same. If a uniform pressure may be added too, the free energy can be as large as one likes.
3. **Lower bounds for any pressure and gravity** (Theorems 2A, 2B and 2C). For an equilibrium with finite magnetic energy in the box and a pressure that is integrable there, a horizontal test field whose stream function is twice continuously differentiable and vanishes with its gradient on the side walls and the top of the box gives an identity in which pressure and gravity do not occur. Take the potential field that belongs to the flux in the rectangle alone, and the energy of the difference between the field and this potential field in a box above the rectangle. This energy has two lower bounds: one in closed form, and one from a semidefinite program (a convex problem with matrix inequalities), whose best value is never smaller. For a steady flow with nonnegative density, finite magnetic and kinetic energy, integrable pressure, a locally integrable mass flux and no horizontal momentum flux through the rectangle, the second one is a lower bound only for the sum of this energy and twice the norm of the strain of the test field times the kinetic energy in the box. This norm is less than 1. A bound for the free energy of the whole corona follows only after the influence of the flux outside is subtracted (equation (4)). For equilibria that do not depend on one horizontal direction, with finite energy per unit length, no net torque and a potential field of positive energy, there is also a bound for the free energy per unit length, by a transport distance.
4. **The relaxation** (Theorem 3 and Corollary 3A). The equations of the equilibrium are replaced by weaker convex conditions, in which a matrix takes the place of the products of the field components. For exact boundary values the infimum of this problem lies between the energy of the difference in the box (point 3) and the bounds of Theorems 2A and 2B. An isotropic difference between the matrix and the products acts as a gas pressure. If the matrix is not fixed on the photosphere, the infimum can be zero.
5. **Noise** (Theorem 4). The first-order error of the boundary functional with its exact remainder and its covariance. For independent Gaussian noise with mean zero, if the covariance of the linear part of the error is not zero: a threshold for this linear part that holds for all combinations of a finite set of test fields at once. If the residual of the horizontal field (the measured field minus the potential field of the cutout) is itself independent Gaussian noise with mean zero, and the standard deviation on the pixels that were not used to choose the test field is almost surely positive: the statistic on these pixels is a standard Gaussian.

Not formalized are the numerical parts of the paper (tables, benchmarks, observations and figures), the grid criterion (11′), Conjecture 7.4, and a few sentences of Section 2, Corollary 3A and Theorem 4.

## What is compared

A program, `lake comparator`, checks that the library proves exactly the statements in `lean/RegistryChallenge.lean`. This file has the definitions and 51 theorems, which we call the compared theorems. It imports Mathlib only. The library `lean/SolarMHSVirial` proves the theorems, and `lean/RegistrySolution.lean` collects them.

Start with the [README of the `lean` folder](lean/README.md). It links to a guide that explains the definitions, the structure of the proofs and where they differ from the paper.

## Check it

```bash
cd lean
./scripts/check.sh
lake comparator --config comparator.json
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.

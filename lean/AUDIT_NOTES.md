# Notes on scope

## Hypotheses

No theorem takes a published result or a step of the paper as a hypothesis. The hypotheses of the 51 compared theorems are conditions on the objects. [WHAT_TO_READ.md](WHAT_TO_READ.md) lists where they differ from version 1 of the paper. The main ones are:

- the field is in equilibrium in the weak sense (`IsCoronalEquilibrium`, `Cutout.IsEquilibrium`, `IsArcade`) or belongs to a steady flow (`Cutout.IsFlow`), with finite energy and given photospheric values,
- the free energy in the half-space is defined (`HasFreeEnergy`): the field is measurable, the integral (3) converges and $\mathbf{B} - \mathbf{B}_{\mathrm{pot}}$ has finite energy,
- the test field belongs to $\mathcal{W}(\Omega_B)$ or to $\mathcal{C}_{\mathrm{Schur}}$ (`Cutout.IsTest`, `Cutout.IsSchur`),
- in Theorem 1 the field vanishes in a ball strictly above the photosphere and the pressure is large enough there,
- in Theorem 4 the noise has the stated moments, or is Gaussian and independent.

## Reading the main theorems

- `freeEnergy_unbounded` keeps the photospheric values. It adds a uniform pressure, because the paper leaves the ambient pressure free.
- `quadraticBound_le` and `schurBound_le` bound the energy $\tilde{E}_{\mathrm{free}}(\Omega_B)$ in the box. `exterior_triangle` connects it with the free energy in the half-space.
- `schur_program` compares suprema as extended real numbers. It does not say that they are attained.
- `shorValue` is an extended real number. The infimum over no points is $+\infty$.
- The constraints of (13) on the moment matrix and on the bounds for pressure and density hold almost everywhere, as is usual for weak solutions.
- `noisyBoundary` uses the inverse of the covariance of a pixel. Every theorem that uses it has the hypothesis that this covariance is positive definite.
- `pressure_as_slack` asks that the pressure has boundary values, as a limit from above in $L^1$. The relaxation needs boundary values of $\mathbf{Q}$, and the slack is a multiple of the pressure.
- `shorBound_le` allows data with noise. The energy on its right side is measured from the potential field of the observed data and not from that of the true field.
- `schurBound_concave`, `schur_program`, `shorBound_le`, `schurBound_le_shorBound`, `shor_convex` and the second part of `pinned_no_collapse` have no equilibrium with the observed values as a hypothesis, or only one with noise. They ask that the observed field, or its vertical component, is square-integrable on the footprint.
- `cross_covariance_bound` and `uniform_covariance_cancels` are about second moments. They are variances and covariances for noise with mean zero.
- `gaussian_guard` is about any Gaussian vector with mean zero and a covariance that is not zero. `linear_noise_law` shows that the linear part of the error of the boundary functional is such a vector.

## Conventions

- Lean gives an integral the value zero if the function is not integrable, and a derivative the value zero where a function is not differentiable. The hypotheses exclude this where it would matter. The fields are measurable in the region where the equations hold, also in `HasFreeEnergy`; energies are finite; the pressure and, for a flow, locally the mass flux $\rho\mathbf{v}$ (`Cutout.IsFlow.mass_integrable`) are integrable. The convergence to boundary values is stated with an integral that is infinite for a measurable function that is not integrable.
- The bound (9) is stated for $E_{\mathrm{pot}} > 0$, the bounds for a correlation for positive variances, and the statements on $Z_{\mathrm{raw}}$ for a covariance that is not zero. The bound (8) is set to zero for $C_2 = 0$, as in the paper.
- The kernels $G_x$, $G_y$, $G_z$ are used for $z > 0$. `pixel_limits` gives the limits for $z \to 0$. At $z = 0$ itself the formula of $G_z$ divides by zero; Lean gives it the value zero, which is not the limit on the pixel.
- The profile of the cavity has a quotient $\Phi(r)/r^2$. At the centre the vector is zero, which is the right value.
- For a square-integrable vertical field, `cutout_trace` proves that `Cutout.potTrace` has the property that defines it. It is determined almost everywhere.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.

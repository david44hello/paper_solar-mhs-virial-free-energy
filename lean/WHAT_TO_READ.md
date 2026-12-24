# What to read

This guide explains what the Lean files prove about *Horizontal Shear Breaks the Force-Free Barrier in Solar Coronal Free Energy* and where to look. Section, theorem and equation numbers are those of version 1 of the paper ([doi:10.5281/zenodo.25325913](https://doi.org/10.5281/zenodo.25325913)). Version 2 has the same numbers.

## The short version

1. The main results are Lemma 0, Theorems 1, 2A, 2B, 2C, 3 and 4, and Corollary 3A. Together they are 51 theorems in Lean, because the results have many parts. What is left out is listed below.
2. No unproved result is assumed: no published result and no step of the paper is a hypothesis.
3. To trust the result you need to read `RegistryChallenge.lean`. It has all definitions and the 51 statements in one file, and it imports Mathlib only. Lean checks the rest.

## The compared statements

`RegistryChallenge.lean` repeats the definitions of `SolarMHSVirial/Defs.lean` and states the theorems with open proofs. The library proves the same statements under the same names, and `RegistrySolution.lean` collects them. All names begin with `SolarMHSVirial.`

| Paper | Lean | File |
| --- | --- | --- |
| Lemma 0 (1) (exact properties) | `cutoutField_exact` | `Decomposition` |
| Lemma 0 (1) (limit from above) | `cutoutField_normal` | `Decomposition` |
| Lemma 0 (1) (pixel data) | `pixel_jump` | `Pixels` |
| Lemma 0 (1) (boundary values) | `cutout_trace` | `Trace` |
| Lemma 0 (1) (remainder) | `cutout_remainder_trace` | `Decomposition` |
| Lemma 0 (1) (edge) | `edge_singularity` | `Edge` |
| Lemma 0 (2) (equation (4)) | `exterior_triangle` | `Decomposition` |
| Lemma 0 (2) (distant flux) | `exterior_far` | `Decomposition` |
| Lemma 0 (2) (quiet surrounding) | `exterior_quiet` | `Decomposition` |
| Lemma 0 (2) (shear from outside flux) | `exterior_shear` | `ExteriorShear` |
| Lemma 0 (3) (equation (5)) | `pixel_field` | `Pixels` |
| Lemma 0 (3) (pixel data) | `pixel_array` | `PixelArray` |
| Lemma 0 (3) (limits at the centres) | `pixel_limits` | `Pixels` |
| Lemma 0 (3) (slope term) | `pixel_slope` | `Pixels` |
| Theorem 1 (first root) | `firstRoot_spec` | `CavityField` |
| Theorem 1 | `cavity_equilibrium` | `Cavity` |
| Theorem 1 (scaling) | `cavityEnergy_scaling` | `Cavity` |
| Theorem 1 (no upper bound) | `freeEnergy_unbounded` | `Cavity` |
| Theorem 2A (1) | `weak_identity` | `WeakIdentity` |
| Theorem 2A (2) | `quadraticBound_le` | `QuadraticBound` |
| Theorem 2A (3) (equation (9)) | `arcade_bound` | `ArcadeBound` |
| Theorem 2A (3) (scaling) | `linearArcade_scaling` | `LinearArcade` |
| Theorem 2B (equation (10)) | `schurBound_le` | `Schur` |
| Theorem 2B (uniform margin) | `schur_margin` | `Hierarchy` |
| Theorem 2B (concavity) | `schurBound_concave` | `Schur` |
| Theorem 2B (equation (11)) | `schur_program` | `Schur` |
| Theorem 2C | `flow_bound` | `Flow` |
| Theorem 3 (1) (bound) | `shorBound_le` | `Hierarchy` |
| Theorem 3 (1) (slack) | `slack_zero_iff` | `Hierarchy` |
| Theorem 3 (convexity) | `shor_convex` | `Hierarchy` |
| Theorem 3 (2) (weak duality) | `schurBound_le_shorBound` | `Hierarchy` |
| Theorem 3 (2) (equation (14)) | `shor_hierarchy` | `Hierarchy` |
| Corollary 3A (equation (15)) | `slack_as_pressure` | `Pinning` |
| Corollary 3A (1) (i) | `pressure_as_slack` | `Pinning` |
| Corollary 3A (1) (ii) (boundary layer) | `unpinned_layer` | `Pinning` |
| Corollary 3A (1) (ii) | `unpinned_collapse` | `Pinning` |
| Corollary 3A (2) (pinning) | `pinned_no_collapse` | `Pinning` |
| Corollary 3A (2) (example) | `pinned_layer` | `Pinning` |
| Corollary 3A (2) (noise) | `noisy_slack` | `Pinning` |
| Theorem 4 (1) (equation (16)) | `noise_expansion` | `NoiseExpansion` |
| Theorem 4 (1) (covariance) | `noise_covariance` | `NoiseExpansion` |
| Theorem 4 (1) (i) | `uniform_covariance_cancels` | `NoiseExpansion` |
| Theorem 4 (1) (ii) | `cross_covariance_bound` | `NoiseExpansion` |
| Theorem 4 (1) (ii) (operator norm) | `correlation_le_opNorm` | `NoiseLaw` |
| Theorem 4 (1) (ii) (example) | `correlation_components_not_enough` | `NoiseLaw` |
| Theorem 4 (2) (rank) | `noiseCov_rank` | `NoiseGuard` |
| Theorem 4 (2) (whitened statistic) | `zRaw_eq` | `NoiseGuard` |
| Theorem 4 (2) (Gaussian model) | `linear_noise_law` | `NoiseLaw` |
| Theorem 4 (2) (threshold) | `gaussian_guard` | `NoiseGuard` |
| Theorem 4 (2) (with a signal) | `chi_deviation_le` | `NoiseGuard` |
| Theorem 4 (3) | `split_standard_gaussian` | `NoiseGuard` |

## The definitions

All are in `SolarMHSVirial/Defs.lean`. Gaussian units, as in the paper. A *cutout* is a rectangle $\Sigma_0$ on the photosphere, its *footprint*, with the box $\Omega_B$ of height $H$ above it (`Cutout`).

1. **Vectors.** Points and vectors of $\mathbb{R}^3$ are functions on three indices, with the dot product `⬝ᵥ` and the Euclidean length `eucl`. A point of the photosphere is a function on two indices; `photo s` is the point $(s_0, s_1, 0)$ and `lift s z` the point above it at height $z$.
2. **Equilibrium** (`IsMHS`, `IsBalanced`): equation (1) in the weak sense. The test functions are continuously differentiable with compact support in the open region, so they say nothing about the photosphere. The stress, the pressure and the product $\rho g$ are locally integrable.
3. **Boundary values** (`HasTrace`, `HasStressTrace`): $\int_S |F(\cdot, z) - F_0|^2 \to 0$ for a field and $\int_S |Q(\cdot, z) - Q_0| \to 0$ for a stress, for $z \to 0$ from above along almost every height. A field in $H^1$ of the box has such values, and so has a field that is continuous up to the photosphere.
4. **The potential field** (`potFieldOn`): equation (3) over a part of the photosphere. `Cutout.pot` is $\mathbf{B}_{\mathrm{pot}}^{\Sigma_0}$ and `potField` is $\mathbf{B}_{\mathrm{pot}}$. At $z = 0$ the integral need not converge, so the values on the footprint, `Cutout.potTrace`, are defined as the limit from above. `cutout_trace` proves that it exists for every square-integrable vertical field. Pixel data are included.
5. **The free energy.** `freeEnergy` is $E_{\mathrm{free}}$ in the half-space and `Cutout.freeEnergy` is $\tilde{E}_{\mathrm{free}}(\Omega_B)$.
6. **The cavity** (`cavityVector`, `cavityField`, `cavityPressure`): the flux function $\Phi(r) \sin^2\theta$ with the profile (6), written in Cartesian coordinates. `firstRoot` is $u_1$.
7. **Test fields** (`Cutout.IsTest`): the stream function $\psi$ is twice continuously differentiable on $\mathbb{R}^3$, and $\psi = 0$, $\nabla\psi = 0$ on $\partial\Omega_B \setminus \Sigma_0$. A function that is twice continuously differentiable on the closed box can be extended to $\mathbb{R}^3$, so this is the class of the paper. `strain` is $\mathbf{S}_w$ and `Cutout.shear` is $\mathcal{I}(\mathbf{w})$.
8. **The bounds.** `Cutout.quadraticBound` is (8), `Cutout.schurBound` is $\mathcal{J}(\mathbf{w})$ of (10), `Cutout.IsSchur` is $\mathcal{C}_{\mathrm{Schur}}$, and `Cutout.IsLMI` has the constraints of (11).
9. **The relaxation.** A `ShorPoint` is $(\mathbf{B}, \mathbf{Q}, p, \rho)$. `IsFeasible` has the constraints of (13), and `shorValue` is the infimum of the objective over the feasible points of a class, $+\infty$ if there are none. `noisyBoundary` is $\mathcal{U}_\tau(\mathbf{B}_{\mathrm{obs}})$.
10. **Arcades.** `IsArcade` is an equilibrium that does not depend on $y$, `wasserstein` is the distance $W_1$ defined with couplings, and `arcadeClass` is the set of the points of the relaxation that are periodic in $x$ and independent of $y$. That a point is feasible is asked separately.
11. **Noise.** `gHat` is the boundary functional on a finite set of pixels, `noiseJH` and `noiseJz` are the matrices $\mathbf{J}_H$, $\mathbf{J}_z$ of (16), `noiseCov` is $\boldsymbol{\Sigma}_g$, and `zRaw` is $Z_{\mathrm{raw}}$.

That these conditions can be fulfilled is shown in `SolarMHSVirial/Main/Examples.lean`: a linear force-free arcade is an equilibrium in every cutout, there is an equilibrium with $\mathcal{I}(\mathbf{w}) \neq 0$, and the hypotheses of Theorem 1 hold for a field that is not zero.

## Where the statements differ from version 1 of the paper

1. **Free energy.** Lean takes $E_{\mathrm{free}} = \frac{1}{8\pi}\int |\mathbf{B} - \mathbf{B}_{\mathrm{pot}}|^2$ as the definition, with $\mathbf{B}_{\mathrm{pot}}$ of equation (3). That it is the difference of the two energies, and that the potential field is unique (Section 2), are not among the statements.
2. **Boundary values.** The paper assumes that the trace of $\mathbf{B}$ on $\Sigma_0$ is the observed field. In Lean this is the limit in $L^2(\Sigma_0)$ of point 3 above. In the box the field only has to be measurable with finite energy; in Theorem 1 it is continuous, as in the paper. The vertical field is smooth in three places only: Hölder continuous on the closed rectangle in `edge_singularity`, continuously differentiable near one point in `exterior_shear`, and continuous for the periodic arcades of point 9.
3. **Lemma 0 (1), the edge.** The paper asks for bounded data that are regular near the edge, for instance Hölder continuous. In Lean they are Hölder continuous on the whole rectangle, so pixel data with jumps inside the rectangle are not covered by this statement.
4. **Lemma 0 (2).** For a measurable field with finite free energy, equation (4) holds in every measurable volume above the photosphere, also in a box at a distance from the edge of the footprint, if the exterior field has finite energy there. Then the field minus the cutout field has finite energy there too. This finite energy is a hypothesis, also for $\Omega_B$ itself. `exterior_shear` states the remark on flux outside the cutout: it can make the bound (8) positive for a field that is potential in the whole half-space.
5. **Theorem 1** also asks that the integral (3) converges for the first equilibrium and that its free energy is finite.
6. **Pressure and density.** In place of $p \in H^1$ and $\rho \in L^2$ it is enough that $p$ is integrable over the box and $\rho g$ is locally integrable. For the lower bounds and the chain (14) this is more general. For the value zero in Corollary 3A it would be less. So `unpinned_collapse` states it for every class that contains the arcade points with a continuously differentiable pressure and without density, and the classes of the paper are covered. The chain (14) is stated for any two classes of points, the first contained in the second.
7. **Theorems 2B and 2C.** The integrand of (10) is integrable. It need not be bounded, because the potential field has a logarithmic singularity at the edge of the footprint. The block condition of (11) is asked for in the open box, and $t$ is integrable. Theorem 2C has the hypotheses $\rho \ge 0$, finite kinetic energy, a locally integrable mass flux $\rho\mathbf{v}$, and $\rho v_z \mathbf{v}_H = 0$ on the footprint, as a limit from above in $L^1$.
8. **Theorem 3 (1).** The covariances of the pixels are positive definite. For every noise level the reference field belongs to the observed data. For $\tau = 0$ the bound is on $\tilde{E}_{\mathrm{free}}(\Omega_B)$. For $\tau > 0$ the energy is measured from the potential field of the observed data, so this is not a bound on $\tilde{E}_{\mathrm{free}}(\Omega_B)$ of the true field.
9. **Corollary 3A (1).** In (i) the pressure has boundary values, as a limit from above in $L^1$. In (ii) the reference field of the periodic arcade is a periodic potential field without a component along the arcade that is continuous up to the photosphere, and the sheared component $b(x)$ is continuous with the same period. The bound on the pressure is at every height at least a constant $p_0$, and $p_0$ has to be at least $(b^2 + |\mathbf{P}||b|)/(8\pi)$ near the photosphere only. The boundary layer is that of version 2 of the paper, because its pressure is continuously differentiable also if $b(x)$ is only continuous. Version 1 uses another layer for the same result.
10. **Theorem 2A (3).** The potential field of the arcade is any gradient field with finite energy, without divergence and with the same vertical component. The last sentence of the theorem, on linear force-free arcades, is stated per period, because such an arcade has infinite energy on the whole line. There the shear distance is a supremum over periodic functions. The bound (9) is stated for $E_{\mathrm{pot}} > 0$.
11. **Theorem 4 (1).** The expansion holds for any linear operator in the place of the Green's operator. For the covariance the noise has mean zero, all horizontal errors are uncorrelated with each other, also $\varepsilon_x$ with $\varepsilon_y$ in the same pixel, and all vertical errors are uncorrelated with each other. Independent noise is a special case.
12. **Theorem 4 (2).** The threshold is for a vector that is exactly Gaussian with mean zero, such as the linear part of the error for Gaussian noise. The covariance is not zero. The probability for the full error with its quadratic remainder is not bounded.
13. **Theorem 4 (3).** Lean takes the residual $\tilde{\mathbf{b}}_H$ itself as independent Gaussian noise with mean zero, for any given vertical field. The null hypothesis of the paper is such a case: a field equal to the potential field of the cutout, with no error in the vertical component. Any partition of the pixels in two sets is allowed, as long as the deviation on the held-out pixels is positive. The paper speaks of the limit $\sigma_z/\sigma_H \to 0$; Lean treats the limit case $\sigma_z = 0$ and does not state the convergence in law.

The footnote on the first page of version 1 describes an earlier and smaller Lean library. It names the three-dimensional cavity field, a step of Theorem 2A and the statistical limits as not formalized. The first two are proved here, and for the limits points 12 and 13 say what is proved.

## What is not formalized

The criterion (11′) for positivity between grid points, Conjecture 7.4, the numbers inside the statements of Theorem 4, the sentence on discretized problems in Corollary 3A (2), the remark in Corollary 3A (1) that the collapse contradicts the chain (14), the convergence in law for $\sigma_z/\sigma_H \to 0$ in Theorem 4 (3), all tables, benchmarks and figures, and the analysis of observations.

## How the proofs are organized

`SolarMHSVirial/Main` has the theorems, `SolarMHSVirial/Proofs` has auxiliary calculations.

| Result | Files in `Main` |
| --- | --- |
| Lemma 0 (1), (2) | `PlaneBound`, `Trace`, `Decomposition`, `Edge`, `Pixels`, `ExteriorShear` |
| Lemma 0 (3) | `Pixels`, `PixelArray` |
| Theorem 1 | `CavityField`, `Cavity` |
| Theorem 2A | `BoxIdentity`, `WeakIdentity`, `QuadraticBound`, `ArcadeBound`, `LinearArcade` |
| Theorems 2B, 2C | `Schur`, `Hierarchy`, `Flow` |
| Theorem 3, Corollary 3A | `Hierarchy`, `Pinning` |
| Theorem 4 | `NoiseExpansion`, `NoiseLaw`, `NoiseGuard` |
| Examples | `Examples` |

## Where the Lean proof differs from the paper

1. **Boundary values of the potential field.** On every plane above the photosphere the horizontal and the vertical component of the potential field have the same norm in $L^2$, because the flux of vertical momentum through the plane does not depend on the height and vanishes at infinity (`PlaneBound`). So the field is bounded in $L^2$ by its source, uniformly in the height. The limit from above exists for Lipschitz continuous sources, and with the uniform bound for their limits in $L^2$ (`Trace`). The singularity at the edge is not needed for Theorems 2A, 2B and 2C.
2. **Theorem 1** is proved in Cartesian coordinates. That $\delta p \le 0$ holds at every point follows from the fact that $j_1(u)/u$ decreases on $(0, u_1)$.
3. **Theorem 2A (1).** The equation is tested with the test field times a cutoff that vanishes near all walls. Near the sides and the top the test field is of the order of the distance, and near the footprint only the limits of the stress components $xz$ and $yz$ occur.
4. **Theorem 2A (3).** The transport distance is bounded by an explicit coupling, without the duality theorem. That the potential field is orthogonal to the rest of the poloidal field is proved with truncated potentials and cutoffs at large distances.
5. **Theorem 2B.** Concavity follows from $\mathbf{q}^\top\mathbf{A}^{-1}\mathbf{q} = \max_{\mathbf{x}} (2\mathbf{q}^\top\mathbf{x} - \mathbf{x}^\top\mathbf{A}\mathbf{x})$, which is convex in $(\mathbf{A}, \mathbf{q})$ together, without second derivatives.
6. **Theorem 4 (2).** The bound on the standard deviation is proved by integration by parts in one dimension and induction over the dimension.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.

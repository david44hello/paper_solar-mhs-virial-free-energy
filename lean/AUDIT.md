# Kernel axiom audit

Lean reported dependencies for 51 distinct declarations in 51 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SolarMHSVirial.arcade_bound` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.cavityEnergy_scaling` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.cavity_equilibrium` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.chi_deviation_le` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.correlation_components_not_enough` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.correlation_le_opNorm` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.cross_covariance_bound` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.cutoutField_exact` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.cutoutField_normal` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.cutout_remainder_trace` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.cutout_trace` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.edge_singularity` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.exterior_far` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.exterior_quiet` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.exterior_shear` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.exterior_triangle` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.firstRoot_spec` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.flow_bound` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.freeEnergy_unbounded` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.gaussian_guard` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.linearArcade_scaling` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.linear_noise_law` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.noiseCov_rank` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.noise_covariance` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.noise_expansion` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.noisy_slack` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.pinned_layer` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.pinned_no_collapse` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.pixel_array` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.pixel_field` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.pixel_jump` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.pixel_limits` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.pixel_slope` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.pressure_as_slack` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.quadraticBound_le` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.schurBound_concave` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.schurBound_le` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.schurBound_le_shorBound` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.schur_margin` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.schur_program` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.shorBound_le` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.shor_convex` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.shor_hierarchy` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.slack_as_pressure` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.slack_zero_iff` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.split_standard_gaussian` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.uniform_covariance_cancels` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.unpinned_collapse` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.unpinned_layer` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.weak_identity` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.zRaw_eq` | 48 | `Classical.choice`, `Quot.sound`, `propext` |

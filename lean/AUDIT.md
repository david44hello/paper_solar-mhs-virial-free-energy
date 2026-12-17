# Kernel axiom audit

Lean reported dependencies for 59 distinct declarations in 59 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 10.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SolarMHSVirial.cor3A_1i` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.cor3A_1ii_collapse` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.cor3A_1ii_slack` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.cor3A_1ii_stress` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.cor3A_2_noisy` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.cor3A_2_pinning` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.cor3A_isotropic` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.cor3A_peff_psd` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.cor3A_peff_rank1` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.cor3A_split` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.eq11p_weyl_taylor` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.lem0_1_cutout_potential` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.lem0_1_jump` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.lem0_2_dipole_tail` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.lem0_2_ext_energy` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.lem0_2_quietSun` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.lem0_2_triangle` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.lem0_3_Gx` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.lem0_3_Gy` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.lem0_3_Gz` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.lem0_3_self_pixel` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.lem0_3_self_slope` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.sec2_divStress` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.sec32_strain` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm1_bessel_identity` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm1_boundary` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm1_eq6` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm1_first_root` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm1_ode` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm2A_arcade` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm2A_arcade_cs` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm2A_boundary_terms` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm2A_closed_form` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm2A_contractions` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm2A_root_bound` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm2A_stress_split` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm2A_weak_identity` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm2B_bound` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm2B_complete_square` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm2B_concave` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm2B_pointwise` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm2B_schur_lmi` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm2C_flow_bound` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm2C_opnorm` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm2C_weak_identity` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm3_J_ge_closedForm` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm3_counterexample` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm3_dual_pointwise` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm3_objective_nonneg` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm3_physical` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm3_pinned_identity` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm3_rank_one` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm3_weak_duality` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm4_cross_cov` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm4_expansion` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm4_guard` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm4_guard_gaussian` | 59 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm4_numerics` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `SolarMHSVirial.thm4_zero_mean` | 56 | `Classical.choice`, `Quot.sound`, `propext` |

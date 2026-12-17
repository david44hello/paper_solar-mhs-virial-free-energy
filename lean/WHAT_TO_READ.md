# A guide to the Lean proofs of Lemma 0, Theorems 1–4 and Corollary 3A

Start with [the statements](SolarMHSVirial/Paper/Statements.lean): one theorem per claim, named by
the lemma, theorem, part or equation of the paper. The objects they use are defined in
[Defs/Basic.lean](SolarMHSVirial/Defs/Basic.lean). [The map](CLAIM_MAP.tsv) links each claim to its
theorem, and lists the sentences that are not formalized, with the reason.

## The definitions

- Vectors of `ℝ³` are `Vec3 = Fin 3 → ℝ` (components `x, y, z`); a physical length is always written
  with the dot product, `|v|² = v ⬝ᵥ v`. Matrices are `Mat3`.
- `maxwellStress B` is `T_M(B) = (1/4π)(BBᵀ − ½|B|²I₃)`; `liftedStress Q` is `T_M(Q)` of Theorem 3;
  `linStress Bp b` is `L_pot(b̃)` of the proof of Theorem 2A; `effPressure R` is `P_eff(R)` of
  Corollary 3A; `frob A S` is the contraction `A : S`.
- `pd`, `div`, `curl`, `divMat` (row divergence of a matrix field) and `symJac` (the strain
  `½(∇w + ∇wᵀ)`) are taken from Mathlib's Fréchet derivative. `testField ψ` is `w = (−∂_yψ, ∂_xψ, 0)`.
- `potFieldOn U Bz` is the field of Eq. (3) with the photospheric integral restricted to `U`:
  `B_pot^{Σ₀}` for `U = Σ₀`, `B_ext` for the exterior. `energy μ F` is `(1/8π)∫|F|² dμ`.
- `momentMatrix Q B` is `[[Q, B], [Bᵀ, 1]]`; `schurBlock A q t` is the block of Eq. (11).
- `closedFormLB` is the bound of Eq. (8), `arcadeLB` that of Eq. (9), `Gx`, `Gy`, `Gz` the kernels
  of Eq. (5), `sj0`, `sj1`, `sj2` the spherical Bessel functions and `cavityProfile` Eq. (6).

## What is proved

| Paper | Theorems | Takes as given |
|---|---|---|
| Section 2 and Lemma 0(1): `∇·T_M`, the cutout potential field and its trace | `sec2_divStress`, `lem0_1_cutout_potential`, `lem0_1_jump` | — |
| Lemma 0(2): exterior flux | `lem0_2_triangle`, `lem0_2_dipole_tail`, `lem0_2_ext_energy`, `lem0_2_quietSun` | — |
| Lemma 0(3): rectangular-pixel kernels | `lem0_3_Gx`, `lem0_3_Gy`, `lem0_3_Gz`, `lem0_3_self_pixel`, `lem0_3_self_slope` | — |
| Theorem 1: the radial profile and its first root | `thm1_bessel_identity`, `thm1_ode`, `thm1_boundary`, `thm1_eq6`, `thm1_first_root` | — |
| Section 3.2: the strain of a test field | `sec32_strain` | — |
| Theorem 2A | `thm2A_stress_split`, `thm2A_contractions`, `thm2A_boundary_terms`, `thm2A_weak_identity`, `thm2A_root_bound`, `thm2A_closed_form`, `thm2A_arcade`, `thm2A_arcade_cs` | — |
| Theorem 2B and Eq. (11′) | `thm2B_complete_square`, `thm2B_pointwise`, `thm2B_bound`, `thm2B_schur_lmi`, `thm2B_concave`, `eq11p_weyl_taylor` | — |
| Theorem 2C | `thm2C_opnorm`, `thm2C_weak_identity`, `thm2C_flow_bound` | — |
| Theorem 3 | `thm3_objective_nonneg`, `thm3_physical`, `thm3_rank_one`, `thm3_counterexample`, `thm3_pinned_identity`, `thm3_dual_pointwise`, `thm3_weak_duality`, `thm3_J_ge_closedForm` | — |
| Corollary 3A | `cor3A_split`, `cor3A_peff_psd`, `cor3A_peff_rank1`, `cor3A_isotropic`, `cor3A_1i`, `cor3A_1ii_slack`, `cor3A_1ii_stress`, `cor3A_1ii_collapse`, `cor3A_2_pinning`, `cor3A_2_noisy` | — |
| Theorem 4 | `thm4_expansion`, `thm4_zero_mean`, `thm4_cross_cov`, `thm4_numerics` | — |
| Theorem 4(2): the χ guard for Gaussian noise | `thm4_guard_gaussian` | — |
| Theorem 4(2): the χ guard for any statistic with the chi-square tail | `thm4_guard` | Laurent–Massart tail bound (`hLM`) |

Scope limits include the following. The integration-by-parts identities are proved for classical
fields (below); the Sobolev generality of the text is not formalized. `thm1_ode` does not prove that
the regular solution is unique, and `thm1_first_root` locates `u₁` to six decimals. `thm2A_arcade`
proves the deduction of Eq. (9) from `W_sh ≤ 2√(E_tor E_pol)`; the Kantorovich–Rubinstein step that
bounds `W_sh` is not formalized (`thm2A_arcade_cs` proves the Cauchy–Schwarz step after it).
`thm2B_concave` proves concavity, not the strict-concavity formula. In Theorem 3 the infimum
`E_LB^Shor` over fields is not defined in Lean; `thm3_physical`, `thm3_weak_duality` and
`thm3_J_ge_closedForm` give the inequalities of Eq. (14) for each feasible field and each witness.
`cor3A_1ii_collapse` proves that the boundary-layer objective tends to 0 (by dominated convergence,
without a rate); `cor3A_1ii_stress` proves the algebraic stress shifts of the layer, not its pressure
balance. `cor3A_2_pinning` takes the slack to be isotropic. `thm4_numerics` gives explicit bounds,
for instance `0.00516 < 1.00258² − 1 < 0.00517`.

## What is taken as given, with its source

It enters as a named hypothesis of the theorem that uses it, not as an axiom.

- `hLM` in `thm4_guard`: the chi-square tail bound `P(U − r ≥ 2√(rx) + 2x) ≤ e^{−x}` for a
  chi-square variable `U` with `r` degrees of freedom, B. Laurent and P. Massart, *Adaptive estimation
  of a quadratic functional by model selection*, Ann. Statist. 28 (2000), Eq. (4.3), p. 1325. For the
  paper's model, `r` independent standard Gaussian variables, `thm4_guard_gaussian` proves the same
  bound from Lean's standard axioms, without this hypothesis.

## How the statements are set up

- The integration-by-parts identities (`thm2A_weak_identity`, `thm2C_weak_identity`,
  `thm3_pinned_identity`) are proved for classical fields on a box `Ω_B = [a, b]`: differentiable in
  the open box, with the stress flux `M w` continuous on the closed box and the volume integrands
  integrable. Continuity of the flux allows the logarithmic edge singularity of `B_pot^{Σ₀}` where the
  test field vanishes at the edges. The properties of `B_pot^{Σ₀}` that these identities use
  (Lemma 0(1)) are their hypotheses `hpot` and `hbt0` (`b̃_z = 0` on the closed face `Σ₀`), with the
  continuity of the flux. `lem0_1_cutout_potential` proves `hpot` for the paper's field, and
  `lem0_1_jump` proves the interior limit that justifies prescribing the trace `b̃_z = 0` on `Σ₀`.
- The integral inequalities (Theorems 2A(2), 2B, 2C and 3(2)) are proved on any measure space, with
  the weak identity as the named hypothesis `hI`.

## Where a Lean proof takes another route

- The weak identities use Mathlib's divergence theorem on a box for the flux `M w`, with
  `∇·(M w) = w·(∇·M) + M : S_w` for a symmetric stress `M`.
- `lem0_1_jump` uses the exact normalization of the half-space Poisson kernel in polar coordinates,
  continuity near the point and a bound on the tail of the integral.
- `lem0_3_self_slope` integrates in `v` first: `∫_{−b}^{b} u²/(u² + v²)^{3/2} dv = 2b/√(u² + b²)`.
- `thm1_first_root` writes `f(u) = u³ j₂(u) = (3 − u²) sin u − 3u cos u`: `f > 0` on `(0, π]` and on
  `[π, 3π/2]`, and `f` decreases on `[3π/2, 2π]`; the two sign checks at the ends of the bracket use
  Taylor bounds for `sin` and `cos` with π to thirteen decimals. At the root `j₁(u₁) = sin(u₁)/3`.
- `thm4_guard` shows `{X ≥ √K + z} ⊆ {X² ≥ r + 2√(r x) + 2x}` with `x = z²/2`.
- `thm4_guard_gaussian` uses a Chernoff bound at `u = √r + z` with `t = z/(2u)`: `E e^{tG²} = (1 − 2t)^{−1/2}`
  for a standard Gaussian `G`, independence, and `1 + y ≤ e^y` give `e^{−z²/2}`.

## How the release was checked

All checks below ran on the Lean files of this release with Lean and Mathlib v4.35.0.

- `bash scripts/check.sh` from an empty build: the statement hashes match, the library builds, and
  `#print axioms` for all 59 theorems of [the map](CLAIM_MAP.tsv) agrees with [AUDIT.md](AUDIT.md).
  Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`; `thm4_guard` also
  takes the Laurent–Massart tail bound as a stated hypothesis.
- The safe declarations of all 18 declaration-bearing modules (609 names) were exported and re-checked
  by independent kernels: Lean's kernel in default and paranoid mode, lean4lean, con-leche, con-ron,
  the bundled NanoDa and the standalone NanoDa 0.4.32 (two versions of one implementation). All seven
  checker runs passed. No declaration is excluded.
- `lake comparator`, with NanoDa 0.4.32 selected as in [the comparator guide](../comparator/README.md),
  passed in standard and in `--paranoid` mode: each of the 59 theorems is proved with exactly the
  statement in `comparator/Challenge.lean` and only the three standard axioms.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](LICENSE).

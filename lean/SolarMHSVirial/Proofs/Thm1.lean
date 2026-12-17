-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Theorem 1 (radial cavity profile)

* `thm1_bessel_identity_proof`: `u j₀(u) − 3 j₁(u) = −u j₂(u)`.
* `thm1_ode_proof`: the regular radial solution solves the radial ODE and vanishes at `0⁺`.
* `thm1_boundary_proof`: the two boundary conditions at `r = R`.
* `thm1_eq6_proof`: the profile (6) is the regular solution with the fitted constant.
* `thm1_first_root_proof`: the first positive root `u₁ ≈ 5.763459` of `j₂`.

The first-root proof uses `f(u) = u³ j₂(u) = (3 − u²) sin u − 3u cos u`, with
`f' = u g`, `g(u) = sin u − u cos u`, `g' = u sin u`: `f > 0` on `(0, π]` (monotonicity),
`f > 0` on `[π, 3π/2]` (signs), `f` strictly decreasing on `[3π/2, 2π]`; the sign change of
`f` across `[5.763459, 5.76346]` is certified by alternating Taylor partial sums of
`sin`/`cos` at rational points after reduction by `2π` with Mathlib's bounds on `π`.
-/

@[expose] public section
namespace SolarMHSVirial
open Matrix Real MeasureTheory Filter Topology

/-! ## Bessel identity -/

theorem thm1_bessel_identity_proof (u : ℝ) (hu : u ≠ 0) :
    u * sj0 u - 3 * sj1 u = -(u * sj2 u) := by
  unfold sj0 sj1 sj2
  field_simp
  ring

/-! ## The radial ODE -/

/-- Closed form of `r j₁(α r)` for `r ≠ 0`. -/
noncomputable def thm1Psi (α r : ℝ) : ℝ :=
  Real.sin (α * r) / (α ^ 2 * r) - Real.cos (α * r) / α

/-- First derivative of `thm1Psi α` (for `r ≠ 0`). -/
noncomputable def thm1Psi1 (α r : ℝ) : ℝ :=
  Real.cos (α * r) / (α * r) - Real.sin (α * r) / (α ^ 2 * r ^ 2) + Real.sin (α * r)

/-- Second derivative of `thm1Psi α` (for `r ≠ 0`). -/
noncomputable def thm1Psi2 (α r : ℝ) : ℝ :=
  -Real.sin (α * r) / r - 2 * Real.cos (α * r) / (α * r ^ 2) +
    2 * Real.sin (α * r) / (α ^ 2 * r ^ 3) + α * Real.cos (α * r)

theorem thm1_r_sj1 (α r : ℝ) (hα : α ≠ 0) (hr : r ≠ 0) : r * sj1 (α * r) = thm1Psi α r := by
  unfold sj1 thm1Psi
  field_simp

theorem thm1_hasDerivAt_lin (α r : ℝ) : HasDerivAt (fun y : ℝ => α * y) α r := by
  simpa using (hasDerivAt_id' r).const_mul α

theorem thm1_hasDerivAt_psi (α r : ℝ) (hα : α ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (thm1Psi α) (thm1Psi1 α r) r := by
  have hl := thm1_hasDerivAt_lin α r
  have hd : HasDerivAt (fun y : ℝ => α ^ 2 * y) (α ^ 2) r := thm1_hasDerivAt_lin (α ^ 2) r
  have h := (hl.sin.div hd (mul_ne_zero (pow_ne_zero 2 hα) hr)).sub (hl.cos.div_const α)
  unfold thm1Psi
  convert h using 1
  unfold thm1Psi1
  field_simp
  ring

theorem thm1_hasDerivAt_psi1 (α r : ℝ) (hα : α ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (thm1Psi1 α) (thm1Psi2 α r) r := by
  have hl := thm1_hasDerivAt_lin α r
  have hsq : HasDerivAt (fun y : ℝ => α ^ 2 * y ^ 2) (α ^ 2 * ((2 : ℕ) * r ^ (2 - 1))) r :=
    (hasDerivAt_pow 2 r).const_mul (α ^ 2)
  have h := ((hl.cos.div hl (mul_ne_zero hα hr)).sub
    (hl.sin.div hsq (mul_ne_zero (pow_ne_zero 2 hα) (pow_ne_zero 2 hr)))).add hl.sin
  unfold thm1Psi1
  convert h using 1
  unfold thm1Psi2
  field_simp
  ring

theorem thm1_cavityPhi_eq (c0 α C r : ℝ) (hα : α ≠ 0) (hr : r ≠ 0) :
    cavityPhi c0 α C r = -(4 * π * c0 / α ^ 2) * r ^ 2 + C * thm1Psi α r := by
  unfold cavityPhi
  rw [thm1_r_sj1 α r hα hr]

theorem thm1_deriv_cavityPhi (c0 α C r : ℝ) (hα : α ≠ 0) (hr : r ≠ 0) :
    deriv (cavityPhi c0 α C) r = -(4 * π * c0 / α ^ 2) * (2 * r) + C * thm1Psi1 α r := by
  have heq : cavityPhi c0 α C =ᶠ[𝓝 r]
      fun y => -(4 * π * c0 / α ^ 2) * y ^ 2 + C * thm1Psi α y :=
    (eventually_ne_nhds hr).mono fun y hy => thm1_cavityPhi_eq c0 α C y hα hy
  rw [heq.deriv_eq]
  have h : HasDerivAt (fun y => -(4 * π * c0 / α ^ 2) * y ^ 2 + C * thm1Psi α y)
      (-(4 * π * c0 / α ^ 2) * ((2 : ℕ) * r ^ (2 - 1)) + C * thm1Psi1 α r) r :=
    ((hasDerivAt_pow 2 r).const_mul (-(4 * π * c0 / α ^ 2))).add
      ((thm1_hasDerivAt_psi α r hα hr).const_mul C)
  rw [h.deriv]
  push_cast
  ring

theorem thm1_deriv2_cavityPhi (c0 α C r : ℝ) (hα : α ≠ 0) (hr : r ≠ 0) :
    deriv (deriv (cavityPhi c0 α C)) r = -(4 * π * c0 / α ^ 2) * 2 + C * thm1Psi2 α r := by
  have heq : deriv (cavityPhi c0 α C) =ᶠ[𝓝 r]
      fun y => -(4 * π * c0 / α ^ 2) * (2 * y) + C * thm1Psi1 α y :=
    (eventually_ne_nhds hr).mono fun y hy => thm1_deriv_cavityPhi c0 α C y hα hy
  rw [heq.deriv_eq]
  have h : HasDerivAt (fun y => -(4 * π * c0 / α ^ 2) * (2 * y) + C * thm1Psi1 α y)
      (-(4 * π * c0 / α ^ 2) * (2 * 1) + C * thm1Psi2 α r) r :=
    (((hasDerivAt_id' r).const_mul 2).const_mul (-(4 * π * c0 / α ^ 2))).add
      ((thm1_hasDerivAt_psi1 α r hα hr).const_mul C)
  rw [h.deriv]
  ring

theorem thm1_tendsto (c0 α C : ℝ) (hα : α ≠ 0) :
    Tendsto (cavityPhi c0 α C) (𝓝[>] 0) (𝓝 0) := by
  set H : ℝ → ℝ := fun r => Real.sin (α * r) - α * r * Real.cos (α * r) with hH
  have hHd : HasDerivAt H 0 0 := by
    have hl := thm1_hasDerivAt_lin α 0
    have h := hl.sin.sub (hl.mul hl.cos)
    convert h using 1
    simp
  have hs : Tendsto (slope H 0) (𝓝[>] 0) (𝓝 0) :=
    (hasDerivAt_iff_tendsto_slope.mp hHd).mono_left
      (nhdsWithin_mono _ fun r (hr : 0 < r) => ne_of_gt hr)
  have hsq : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => r ^ 2) (𝓝 0) (𝓝 ((0 : ℝ) ^ 2)) :=
      (continuous_pow 2).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  have hlim := (hsq.const_mul (-(4 * π * c0 / α ^ 2))).add
    ((hs.div_const (α ^ 2)).const_mul C)
  simp only [mul_zero, zero_div, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [slope_def_field, thm1_cavityPhi_eq c0 α C r hα hr.ne']
  simp only [hH, mul_zero, Real.sin_zero, zero_mul, sub_zero]
  unfold thm1Psi
  field_simp

theorem thm1_ode_proof (c0 α C : ℝ) (hα : α ≠ 0) :
    (∀ r, 0 < r →
      deriv (deriv (cavityPhi c0 α C)) r - 2 / r ^ 2 * cavityPhi c0 α C r +
          α ^ 2 * cavityPhi c0 α C r = -4 * π * c0 * r ^ 2) ∧
      Tendsto (cavityPhi c0 α C) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun r hr => ?_, thm1_tendsto c0 α C hα⟩
  rw [thm1_deriv2_cavityPhi c0 α C r hα hr.ne', thm1_cavityPhi_eq c0 α C r hα hr.ne']
  unfold thm1Psi thm1Psi2
  have hr0 : r ≠ 0 := hr.ne'
  field_simp
  ring

/-! ## Boundary conditions -/

theorem thm1_psi1_eq (α R : ℝ) (hα : α ≠ 0) (hR : R ≠ 0) :
    thm1Psi1 α R = 2 * sj1 (α * R) - α * R * sj2 (α * R) := by
  have hb := thm1_bessel_identity_proof (α * R) (mul_ne_zero hα hR)
  have h : thm1Psi1 α R = α * R * sj0 (α * R) - sj1 (α * R) := by
    unfold thm1Psi1 sj0 sj1
    field_simp
    ring
  rw [h]
  linarith

theorem thm1_boundary_proof (c0 α R C : ℝ) (hc0 : c0 ≠ 0) (hα : 0 < α) (hR : 0 < R)
    (h1 : sj1 (α * R) ≠ 0) :
    (cavityPhi c0 α C R = 0 ↔ C = 4 * π * c0 * R / (α ^ 2 * sj1 (α * R))) ∧
      (C = 4 * π * c0 * R / (α ^ 2 * sj1 (α * R)) →
        (deriv (cavityPhi c0 α C) R = 0 ↔ sj2 (α * R) = 0)) := by
  have hα0 : α ≠ 0 := hα.ne'
  have hR0 : R ≠ 0 := hR.ne'
  constructor
  · have key : cavityPhi c0 α C R =
        R / α ^ 2 * (C * (α ^ 2 * sj1 (α * R)) - 4 * π * c0 * R) := by
      unfold cavityPhi
      field_simp
      ring
    have hne : R / α ^ 2 ≠ 0 := div_ne_zero hR0 (pow_ne_zero 2 hα0)
    rw [key, mul_eq_zero, or_iff_right hne, sub_eq_zero,
      eq_div_iff (mul_ne_zero (pow_ne_zero 2 hα0) h1)]
  · intro hC
    rw [thm1_deriv_cavityPhi c0 α C R hα0 hR0, thm1_psi1_eq α R hα0 hR0, hC]
    have key : -(4 * π * c0 / α ^ 2) * (2 * R) +
          4 * π * c0 * R / (α ^ 2 * sj1 (α * R)) * (2 * sj1 (α * R) - α * R * sj2 (α * R)) =
        -(4 * π * c0 * R * (α * R) / (α ^ 2 * sj1 (α * R))) * sj2 (α * R) := by
      field_simp
      ring
    have hne : -(4 * π * c0 * R * (α * R) / (α ^ 2 * sj1 (α * R))) ≠ 0 := by
      have : 4 * π * c0 * R * (α * R) ≠ 0 := by positivity
      exact neg_ne_zero.mpr (div_ne_zero this (mul_ne_zero (pow_ne_zero 2 hα0) h1))
    rw [key, mul_eq_zero, or_iff_right hne]

/-! ## Eq. (6) -/

theorem thm1_eq6_proof (c0 R u : ℝ) (hR : 0 < R) (hu : 0 < u) (h1 : sj1 u ≠ 0) :
    cavityProfile c0 R u = cavityPhi c0 (u / R) (4 * π * c0 * R / ((u / R) ^ 2 * sj1 u)) := by
  funext r
  have hR0 : R ≠ 0 := hR.ne'
  have hu0 : u ≠ 0 := hu.ne'
  unfold cavityProfile cavityPhi
  rw [show u / R * r = u * r / R by ring]
  field_simp
  ring

/-! ## The first positive root of `j₂` -/

/-- `f(u) = u³ j₂(u)`. -/
noncomputable def thm1F (u : ℝ) : ℝ := (3 - u ^ 2) * Real.sin u - 3 * u * Real.cos u

/-- `g(u) = u² j₁(u)`, with `f' = u g`. -/
noncomputable def thm1G (u : ℝ) : ℝ := Real.sin u - u * Real.cos u

theorem thm1_hasDerivAt_G (u : ℝ) : HasDerivAt thm1G (u * Real.sin u) u := by
  have h := (Real.hasDerivAt_sin u).sub ((hasDerivAt_id' u).mul (Real.hasDerivAt_cos u))
  unfold thm1G
  convert h using 1
  ring

theorem thm1_hasDerivAt_F (u : ℝ) : HasDerivAt thm1F (u * thm1G u) u := by
  have h3 : HasDerivAt (fun y : ℝ => 3 - y ^ 2) (-((2 : ℕ) * u ^ (2 - 1))) u :=
    (hasDerivAt_pow 2 u).const_sub 3
  have hl : HasDerivAt (fun y : ℝ => 3 * y) 3 u := thm1_hasDerivAt_lin 3 u
  have h := (h3.mul (Real.hasDerivAt_sin u)).sub (hl.mul (Real.hasDerivAt_cos u))
  unfold thm1F
  convert h using 1
  unfold thm1G
  push_cast
  ring

theorem thm1_sj2_eq (u : ℝ) (hu : u ≠ 0) : sj2 u = thm1F u / u ^ 3 := by
  unfold sj2 thm1F
  field_simp

theorem thm1_sj1_eq (u : ℝ) (hu : u ≠ 0) : sj1 u = Real.sin u / 3 + thm1F u / (3 * u ^ 2) := by
  unfold sj1 thm1F
  field_simp
  ring

theorem thm1_G_pos {u : ℝ} (h0 : 0 < u) (hpi : u ≤ π) : 0 < thm1G u := by
  have hmono : StrictMonoOn thm1G (Set.Icc 0 π) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 π)
    · exact fun x _ => (thm1_hasDerivAt_G x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(thm1_hasDerivAt_G x).deriv]
      exact mul_pos hx.1 (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)
  have h := hmono ⟨le_refl 0, pi_pos.le⟩ ⟨h0.le, hpi⟩ h0
  simpa [thm1G] using h

theorem thm1_F_pos_low {u : ℝ} (h0 : 0 < u) (hpi : u ≤ π) : 0 < thm1F u := by
  have hmono : StrictMonoOn thm1F (Set.Icc 0 π) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 π)
    · exact fun x _ => (thm1_hasDerivAt_F x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(thm1_hasDerivAt_F x).deriv]
      exact mul_pos hx.1 (thm1_G_pos hx.1 hx.2.le)
  have h := hmono ⟨le_refl 0, pi_pos.le⟩ ⟨h0.le, hpi⟩ h0
  simpa [thm1F] using h

theorem thm1_F_pos_mid {u : ℝ} (h1 : π ≤ u) (h2 : u ≤ 3 * π / 2) : 0 < thm1F u := by
  have hpi3 := pi_gt_three
  have hu : 0 < u := by linarith
  have hs : Real.sin u ≤ 0 := by
    have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := u - π) (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at h
    linarith
  have hc : Real.cos u ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have h3 : 3 - u ^ 2 < 0 := by nlinarith
  have hcu : 0 ≤ -(3 * u * Real.cos u) := by nlinarith
  unfold thm1F
  rcases lt_or_eq_of_le hs with hs' | hs'
  · have := mul_pos_of_neg_of_neg h3 hs'
    linarith
  · have hc' : Real.cos u < 0 := by
      rcases lt_or_eq_of_le hc with h | h
      · exact h
      · exfalso
        have := Real.sin_sq_add_cos_sq u
        rw [hs', h] at this
        norm_num at this
    rw [hs']
    nlinarith

theorem thm1_F_strictAnti : StrictAntiOn thm1F (Set.Icc (3 * π / 2) (2 * π)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun x _ => (thm1_hasDerivAt_F x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have hpi := pi_pos
    rw [(thm1_hasDerivAt_F x).deriv]
    have hs : Real.sin x < 0 := by
      have h := Real.sin_pos_of_pos_of_lt_pi (x := x - π) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at h
      linarith
    have hc : 0 < Real.cos x := by
      rw [← Real.cos_sub_two_pi]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hx0 : 0 < x := by linarith
    have hg : thm1G x < 0 := by
      unfold thm1G
      nlinarith [mul_pos hx0 hc]
    exact mul_neg_of_pos_of_neg hx0 hg

/-! ### Alternating Taylor bounds for `sin` and `cos` on `[0, 1]` -/

theorem thm1_sin_terms_anti (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Antitone (fun n : ℕ => x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) := by
  apply antitone_nat_of_succ_le
  intro n
  have hf : ((2 * n + 1).factorial : ℝ) ≤ ((2 * (n + 1) + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hp : x ^ (2 * (n + 1) + 1) ≤ x ^ (2 * n + 1) := pow_le_pow_of_le_one h0 h1 (by omega)
  exact div_le_div₀ (pow_nonneg h0 _) hp (by positivity) hf

theorem thm1_cos_terms_anti (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Antitone (fun n : ℕ => x ^ (2 * n) / ((2 * n).factorial : ℝ)) := by
  apply antitone_nat_of_succ_le
  intro n
  have hf : ((2 * n).factorial : ℝ) ≤ ((2 * (n + 1)).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hp : x ^ (2 * (n + 1)) ≤ x ^ (2 * n) := pow_le_pow_of_le_one h0 h1 (by omega)
  exact div_le_div₀ (pow_nonneg h0 _) hp (by positivity) hf

theorem thm1_sin_tendsto (x : ℝ) :
    Tendsto (fun n => ∑ i ∈ Finset.range n,
      (-1) ^ i * (x ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ))) atTop (𝓝 (Real.sin x)) := by
  simpa only [mul_div_assoc] using (Real.hasSum_sin x).tendsto_sum_nat

theorem thm1_cos_tendsto (x : ℝ) :
    Tendsto (fun n => ∑ i ∈ Finset.range n,
      (-1) ^ i * (x ^ (2 * i) / ((2 * i).factorial : ℝ))) atTop (𝓝 (Real.cos x)) := by
  simpa only [mul_div_assoc] using (Real.hasSum_cos x).tendsto_sum_nat

/-- Six-term alternating lower Taylor polynomial of `sin` on `[0, 1]`. -/
noncomputable def thm1SinLo (x : ℝ) : ℝ :=
  x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800

/-- Five-term alternating upper Taylor polynomial of `sin` on `[0, 1]`. -/
noncomputable def thm1SinHi (x : ℝ) : ℝ :=
  x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880

/-- Six-term alternating lower Taylor polynomial of `cos` on `[0, 1]`. -/
noncomputable def thm1CosLo (x : ℝ) : ℝ :=
  1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800

/-- Five-term alternating upper Taylor polynomial of `cos` on `[0, 1]`. -/
noncomputable def thm1CosHi (x : ℝ) : ℝ :=
  1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320

theorem thm1_sin_ge (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : thm1SinLo x ≤ Real.sin x := by
  have h := (thm1_sin_terms_anti x h0 h1).alternating_series_le_tendsto (thm1_sin_tendsto x) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  unfold thm1SinLo
  linarith

theorem thm1_sin_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.sin x ≤ thm1SinHi x := by
  have h := (thm1_sin_terms_anti x h0 h1).tendsto_le_alternating_series (thm1_sin_tendsto x) 2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  unfold thm1SinHi
  linarith

theorem thm1_cos_ge (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : thm1CosLo x ≤ Real.cos x := by
  have h := (thm1_cos_terms_anti x h0 h1).alternating_series_le_tendsto (thm1_cos_tendsto x) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  unfold thm1CosLo
  linarith

theorem thm1_cos_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.cos x ≤ thm1CosHi x := by
  have h := (thm1_cos_terms_anti x h0 h1).tendsto_le_alternating_series (thm1_cos_tendsto x) 2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  unfold thm1CosHi
  linarith

/-- Enclosures of `sin t` and `cos t` for `t ∈ [lo, hi] ⊆ [0, 1]`. -/
theorem thm1_trig_bounds (t lo hi : ℝ) (hlo : lo ≤ t) (hhi : t ≤ hi) (h0 : 0 ≤ lo)
    (h1 : hi ≤ 1) :
    thm1SinLo lo ≤ Real.sin t ∧ Real.sin t ≤ thm1SinHi hi ∧
      thm1CosLo hi ≤ Real.cos t ∧ Real.cos t ≤ thm1CosHi lo := by
  have hpi := pi_gt_three
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (thm1_sin_ge lo h0 (by linarith)).trans
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hlo)
  · exact (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hhi).trans
      (thm1_sin_le hi (by linarith) h1)
  · exact (thm1_cos_ge hi (by linarith) h1).trans
      (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hhi)
  · exact (Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) hlo).trans
      (thm1_cos_le lo h0 (by linarith))

/-! ### Numerical certificates (exact rational arithmetic) -/

theorem thm1_pi_lo : (3.1415926535897 : ℝ) < π := by linarith [pi_gt_d20]

theorem thm1_pi_hi : π < (3.1415926535898 : ℝ) := by linarith [pi_lt_d20]

theorem thm1_num_a :
    0 < (5.763459 ^ 2 - 3) * thm1SinLo (2 * 3.1415926535897 - 5.763459) -
      3 * 5.763459 * thm1CosHi (2 * 3.1415926535897 - 5.763459) := by
  norm_num [thm1SinLo, thm1CosHi]

theorem thm1_num_b :
    (5.76346 ^ 2 - 3) * thm1SinHi (2 * 3.1415926535898 - 5.76346) -
      3 * 5.76346 * thm1CosLo (2 * 3.1415926535898 - 5.76346) < 0 := by
  norm_num [thm1SinHi, thm1CosLo]

theorem thm1_num_sin_a : thm1SinHi (2 * 3.1415926535898 - 5.763459) < 0.496665 := by
  norm_num [thm1SinHi]

theorem thm1_num_sin_b : 0.496635 < thm1SinLo (2 * 3.1415926535897 - 5.76346) := by
  norm_num [thm1SinLo]

/-- `sin` and `cos` of `u` through `t = 2π − u`. -/
theorem thm1_sin_reduce (u : ℝ) : Real.sin u = -Real.sin (2 * π - u) := by
  rw [Real.sin_two_pi_sub]
  ring

theorem thm1_cos_reduce (u : ℝ) : Real.cos u = Real.cos (2 * π - u) := by
  rw [Real.cos_two_pi_sub]

theorem thm1_F_a_pos : 0 < thm1F 5.763459 := by
  have hpl := thm1_pi_lo
  have hpu := thm1_pi_hi
  obtain ⟨hs, -, -, hc⟩ := thm1_trig_bounds (2 * π - 5.763459) (2 * 3.1415926535897 - 5.763459)
    (2 * 3.1415926535898 - 5.763459) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have h1 := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 5.763459 ^ 2 - 3 by norm_num)
  have h2 := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ 3 * 5.763459 by norm_num)
  have hn := thm1_num_a
  have hF : thm1F 5.763459 = (5.763459 ^ 2 - 3) * Real.sin (2 * π - 5.763459) -
      3 * 5.763459 * Real.cos (2 * π - 5.763459) := by
    unfold thm1F
    rw [thm1_sin_reduce 5.763459, thm1_cos_reduce 5.763459]
    ring
  rw [hF]
  linarith

theorem thm1_F_b_neg : thm1F 5.76346 < 0 := by
  have hpl := thm1_pi_lo
  have hpu := thm1_pi_hi
  obtain ⟨-, hs, hc, -⟩ := thm1_trig_bounds (2 * π - 5.76346) (2 * 3.1415926535897 - 5.76346)
    (2 * 3.1415926535898 - 5.76346) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have h1 := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 5.76346 ^ 2 - 3 by norm_num)
  have h2 := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ 3 * 5.76346 by norm_num)
  have hn := thm1_num_b
  have hF : thm1F 5.76346 = (5.76346 ^ 2 - 3) * Real.sin (2 * π - 5.76346) -
      3 * 5.76346 * Real.cos (2 * π - 5.76346) := by
    unfold thm1F
    rw [thm1_sin_reduce 5.76346, thm1_cos_reduce 5.76346]
    ring
  rw [hF]
  linarith

/-- For `u ∈ (5.763459, 5.76346)`: `−0.496665 < sin u < −0.496635`. -/
theorem thm1_sin_root_bounds {u : ℝ} (ha : 5.763459 < u) (hb : u < 5.76346) :
    -0.496665 < Real.sin u ∧ Real.sin u < -0.496635 := by
  have hpl := thm1_pi_lo
  have hpu := thm1_pi_hi
  obtain ⟨-, hsa, -, -⟩ := thm1_trig_bounds (2 * π - 5.763459) (2 * 3.1415926535897 - 5.763459)
    (2 * 3.1415926535898 - 5.763459) (by linarith) (by linarith) (by norm_num) (by norm_num)
  obtain ⟨hsb, -, -, -⟩ := thm1_trig_bounds (2 * π - 5.76346) (2 * 3.1415926535897 - 5.76346)
    (2 * 3.1415926535898 - 5.76346) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hlt1 : Real.sin (2 * π - u) < Real.sin (2 * π - 5.763459) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hlt2 : Real.sin (2 * π - 5.76346) < Real.sin (2 * π - u) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hn1 := thm1_num_sin_a
  have hn2 := thm1_num_sin_b
  rw [thm1_sin_reduce u]
  constructor <;> linarith

theorem thm1_first_root_proof :
    ∃ u1 : ℝ, 5.763459 < u1 ∧ u1 < 5.76346 ∧ sj2 u1 = 0 ∧
      -0.165555 < sj1 u1 ∧ sj1 u1 < -0.165545 ∧ ∀ u : ℝ, 0 < u → u < u1 → sj2 u ≠ 0 := by
  have hpl := thm1_pi_lo
  have hpu := thm1_pi_hi
  have hFa := thm1_F_a_pos
  have hFb := thm1_F_b_neg
  have hcont : ContinuousOn thm1F (Set.Icc 5.763459 5.76346) :=
    fun x _ => (thm1_hasDerivAt_F x).continuousAt.continuousWithinAt
  obtain ⟨u1, ⟨ha, hb⟩, hF⟩ :=
    intermediate_value_Icc' (by norm_num) hcont ⟨hFb.le, hFa.le⟩
  have ha' : 5.763459 < u1 := lt_of_le_of_ne ha (by rintro rfl; linarith)
  have hb' : u1 < 5.76346 := lt_of_le_of_ne hb (by rintro rfl; linarith)
  have hu1 : u1 ≠ 0 := ne_of_gt (by linarith)
  have hsin := thm1_sin_root_bounds ha' hb'
  have hj1 : sj1 u1 = Real.sin u1 / 3 := by
    rw [thm1_sj1_eq u1 hu1, hF, zero_div, add_zero]
  refine ⟨u1, ha', hb', ?_, ?_, ?_, ?_⟩
  · rw [thm1_sj2_eq u1 hu1, hF, zero_div]
  · rw [hj1]
    linarith [hsin.1]
  · rw [hj1]
    linarith [hsin.2]
  · intro u hu0 huu1
    rw [thm1_sj2_eq u hu0.ne']
    refine div_ne_zero (ne_of_gt ?_) (pow_ne_zero 3 hu0.ne')
    rcases le_or_gt u π with h1 | h1
    · exact thm1_F_pos_low hu0 h1
    rcases le_or_gt u (3 * π / 2) with h2 | h2
    · exact thm1_F_pos_mid h1.le h2
    · have h := thm1_F_strictAnti ⟨h2.le, by linarith⟩ ⟨by linarith, by linarith⟩ huu1
      rwa [hF] at h

end SolarMHSVirial

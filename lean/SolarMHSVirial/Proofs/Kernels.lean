-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Lemma 0(3): the rectangular-pixel kernels

Closed forms of the kernels `G_x`, `G_y`, `G_z` (Eq. (5)) by two applications of the fundamental
theorem of calculus (first in `u`, then in `v`), their self-pixel values, and the self-cell slope
integral `∫∫ u²/(u² + v²)^{3/2} = 2 Δy arsinh(Δx/Δy)` (by Fubini, integrating first in `v`).
-/

@[expose] public section

namespace SolarMHSVirial

open Matrix Real MeasureTheory Filter Topology

/-! ### Elementary facts -/

theorem kern_rpow_three_halves {x : ℝ} (hx : 0 < x) : x ^ (3 / 2 : ℝ) = x * √x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
    Real.sqrt_eq_rpow]

theorem kern_hasDerivAt_S_u (u v z : ℝ) :
    HasDerivAt (fun u : ℝ => u ^ 2 + v ^ 2 + z ^ 2) (2 * u) u := by
  have h := ((hasDerivAt_pow 2 u).add_const (v ^ 2)).add_const (z ^ 2)
  convert h using 1
  norm_num

theorem kern_hasDerivAt_S_v (u v z : ℝ) :
    HasDerivAt (fun v : ℝ => u ^ 2 + v ^ 2 + z ^ 2) (2 * v) v := by
  have h := ((hasDerivAt_pow 2 v).const_add (u ^ 2)).add_const (z ^ 2)
  convert h using 1
  norm_num

theorem kern_hasDerivAt_T_v (c v : ℝ) :
    HasDerivAt (fun v : ℝ => v ^ 2 + c) (2 * v) v := by
  have h := (hasDerivAt_pow 2 v).add_const c
  convert h using 1
  norm_num

/-- `d/dv arsinh(v/B) = 1/√(B² + v²)` for `B > 0`. -/
theorem kern_deriv_arsinh_div (B v : ℝ) (hB : 0 < B) :
    HasDerivAt (fun v : ℝ => arsinh (v / B)) (√(B ^ 2 + v ^ 2))⁻¹ v := by
  have h := ((hasDerivAt_id' (x := v)).div_const B).arsinh
  convert h using 1
  have hS : 0 < B ^ 2 + v ^ 2 := by positivity
  have hr : 0 < √(B ^ 2 + v ^ 2) := Real.sqrt_pos.2 hS
  have hsq : √(1 + (v / B) ^ 2) = √(B ^ 2 + v ^ 2) / B := by
    rw [show 1 + (v / B) ^ 2 = (B ^ 2 + v ^ 2) / B ^ 2 by field_simp,
      Real.sqrt_div' _ (sq_nonneg B), Real.sqrt_sq hB.le]
  rw [hsq, smul_eq_mul]
  field_simp

/-! ### Continuity of the integrands -/

theorem kern_cont_integrand (k : ℝ → ℝ) (hk : Continuous k) (v z : ℝ) (hz : 0 < z) :
    Continuous fun u : ℝ => k u / (u ^ 2 + v ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) := by
  refine hk.div ((Real.continuous_rpow_const (by norm_num)).comp (by fun_prop)) fun u => ?_
  exact (Real.rpow_pos_of_pos (by positivity) _).ne'

theorem kern_cont_invSqrt (u z : ℝ) (hz : 0 < z) :
    Continuous fun v : ℝ => (√(u ^ 2 + v ^ 2 + z ^ 2))⁻¹ := by
  have h : Continuous fun v : ℝ => √(u ^ 2 + v ^ 2 + z ^ 2) := by fun_prop
  exact h.inv₀ fun v => (Real.sqrt_pos.2 (by positivity)).ne'

theorem kern_cont_outer (k : ℝ → ℝ) (hk : Continuous k) (u z : ℝ) (hz : 0 < z) :
    Continuous fun v : ℝ => k v * u / ((v ^ 2 + z ^ 2) * √(u ^ 2 + v ^ 2 + z ^ 2)) := by
  refine (hk.mul continuous_const).div (by fun_prop) fun v => ?_
  positivity

/-! ### Antiderivatives in `u` -/

/-- `d/du (−1/√(u² + v² + z²)) = u/(u² + v² + z²)^{3/2}`. -/
theorem kern_deriv_invSqrt (u v z : ℝ) (hz : 0 < z) :
    HasDerivAt (fun u : ℝ => -(√(u ^ 2 + v ^ 2 + z ^ 2))⁻¹)
      (u / (u ^ 2 + v ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)) u := by
  have hS : 0 < u ^ 2 + v ^ 2 + z ^ 2 := by positivity
  have hr : 0 < √(u ^ 2 + v ^ 2 + z ^ 2) := Real.sqrt_pos.2 hS
  have h := (((kern_hasDerivAt_S_u u v z).sqrt hS.ne').inv hr.ne').neg
  convert h using 1
  rw [kern_rpow_three_halves hS]
  have hr2 : (√(u ^ 2 + v ^ 2 + z ^ 2)) ^ 2 = u ^ 2 + v ^ 2 + z ^ 2 := Real.sq_sqrt hS.le
  generalize √(u ^ 2 + v ^ 2 + z ^ 2) = r at hr hr2 ⊢
  rw [← hr2]
  have hr0 : r ≠ 0 := hr.ne'
  field_simp

/-- `d/du (k u/((v² + z²) √(u² + v² + z²))) = k/(u² + v² + z²)^{3/2}`. -/
theorem kern_deriv_kInner (k u v z : ℝ) (hz : 0 < z) :
    HasDerivAt (fun u : ℝ => k * u / ((v ^ 2 + z ^ 2) * √(u ^ 2 + v ^ 2 + z ^ 2)))
      (k / (u ^ 2 + v ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)) u := by
  have hS : 0 < u ^ 2 + v ^ 2 + z ^ 2 := by positivity
  have hc : 0 < v ^ 2 + z ^ 2 := by positivity
  have hr : 0 < √(u ^ 2 + v ^ 2 + z ^ 2) := Real.sqrt_pos.2 hS
  have hnum : HasDerivAt (fun u : ℝ => k * u) (k * 1) u := (hasDerivAt_id' (x := u)).const_mul k
  have hden := ((kern_hasDerivAt_S_u u v z).sqrt hS.ne').const_mul (v ^ 2 + z ^ 2)
  have h := hnum.div hden (mul_pos hc hr).ne'
  convert h using 1
  rw [kern_rpow_three_halves hS]
  have hr2 : (√(u ^ 2 + v ^ 2 + z ^ 2)) ^ 2 = u ^ 2 + v ^ 2 + z ^ 2 := Real.sq_sqrt hS.le
  have hcr : v ^ 2 + z ^ 2 = (√(u ^ 2 + v ^ 2 + z ^ 2)) ^ 2 - u ^ 2 := by rw [hr2]; ring
  have hcu : (√(u ^ 2 + v ^ 2 + z ^ 2)) ^ 2 - u ^ 2 ≠ 0 := by rw [← hcr]; exact hc.ne'
  rw [hcr]
  generalize √(u ^ 2 + v ^ 2 + z ^ 2) = r at hr hr2 hcu ⊢
  rw [← hr2]
  have hr0 : r ≠ 0 := hr.ne'
  field_simp

/-! ### Antiderivatives in `v` -/

theorem kern_deriv_arsinh_pix (u v z : ℝ) (hz : 0 < z) :
    HasDerivAt (fun v : ℝ => arsinh (v / √(u ^ 2 + z ^ 2))) (√(u ^ 2 + v ^ 2 + z ^ 2))⁻¹ v := by
  have hA : 0 < u ^ 2 + z ^ 2 := by positivity
  have h := kern_deriv_arsinh_div (√(u ^ 2 + z ^ 2)) v (Real.sqrt_pos.2 hA)
  convert h using 1
  rw [Real.sq_sqrt hA.le]
  congr 2
  ring

/-- `d/dv (−arsinh(u/√(v² + z²))) = v u/((v² + z²) √(u² + v² + z²))`. -/
theorem kern_deriv_Gy_outer (u v z : ℝ) (hz : 0 < z) :
    HasDerivAt (fun v : ℝ => -arsinh (u / √(v ^ 2 + z ^ 2)))
      (v * u / ((v ^ 2 + z ^ 2) * √(u ^ 2 + v ^ 2 + z ^ 2))) v := by
  have hc : 0 < v ^ 2 + z ^ 2 := by positivity
  have hS : 0 < u ^ 2 + v ^ 2 + z ^ 2 := by positivity
  have hs : 0 < √(v ^ 2 + z ^ 2) := Real.sqrt_pos.2 hc
  have hr : 0 < √(u ^ 2 + v ^ 2 + z ^ 2) := Real.sqrt_pos.2 hS
  have hsd := (kern_hasDerivAt_T_v (z ^ 2) v).sqrt hc.ne'
  have h := (((hasDerivAt_const v u).div hsd hs.ne').arsinh).neg
  convert h using 1
  have hs2 : (√(v ^ 2 + z ^ 2)) ^ 2 = v ^ 2 + z ^ 2 := Real.sq_sqrt hc.le
  have hr2 : (√(u ^ 2 + v ^ 2 + z ^ 2)) ^ 2 = u ^ 2 + v ^ 2 + z ^ 2 := Real.sq_sqrt hS.le
  have hsq : √(1 + (u / √(v ^ 2 + z ^ 2)) ^ 2) =
      √(u ^ 2 + v ^ 2 + z ^ 2) / √(v ^ 2 + z ^ 2) := by
    rw [← Real.sqrt_sq (div_pos hr hs).le]
    congr 1
    rw [div_pow, div_pow, hs2, hr2]
    field_simp
    ring
  simp only [Pi.div_apply]
  rw [hsq, smul_eq_mul]
  generalize √(v ^ 2 + z ^ 2) = s at hs hs2 ⊢
  generalize √(u ^ 2 + v ^ 2 + z ^ 2) = r at hr hr2 ⊢
  rw [← hs2]
  have hs0 : s ≠ 0 := hs.ne'
  have hr0 : r ≠ 0 := hr.ne'
  field_simp
  ring

/-- `∂_v arctan(u v/(z r)) = z u/((v² + z²) r)` with `r = √(u² + v² + z²)`. -/
theorem kern_deriv_gzCorner (u v z : ℝ) (hz : 0 < z) :
    HasDerivAt (fun v : ℝ => gzCorner u v z)
      (z * u / ((v ^ 2 + z ^ 2) * √(u ^ 2 + v ^ 2 + z ^ 2))) v := by
  have hc : 0 < v ^ 2 + z ^ 2 := by positivity
  have hA : 0 < u ^ 2 + z ^ 2 := by positivity
  have hS : 0 < u ^ 2 + v ^ 2 + z ^ 2 := by positivity
  have hr : 0 < √(u ^ 2 + v ^ 2 + z ^ 2) := Real.sqrt_pos.2 hS
  have hnum : HasDerivAt (fun v : ℝ => u * v) (u * 1) v := (hasDerivAt_id' (x := v)).const_mul u
  have hden := ((kern_hasDerivAt_S_v u v z).sqrt hS.ne').const_mul z
  have h := (hnum.div hden (mul_pos hz hr).ne').arctan
  unfold gzCorner
  convert h using 1
  have hr2 : (√(u ^ 2 + v ^ 2 + z ^ 2)) ^ 2 = u ^ 2 + v ^ 2 + z ^ 2 := Real.sq_sqrt hS.le
  have key : 1 + (u * v / (z * √(u ^ 2 + v ^ 2 + z ^ 2))) ^ 2 =
      (u ^ 2 + z ^ 2) * (v ^ 2 + z ^ 2) / (z ^ 2 * (√(u ^ 2 + v ^ 2 + z ^ 2)) ^ 2) := by
    rw [div_pow, mul_pow, mul_pow, hr2]
    field_simp
    ring
  simp only [Pi.div_apply]
  rw [key]
  have hAr : u ^ 2 + z ^ 2 = (√(u ^ 2 + v ^ 2 + z ^ 2)) ^ 2 - v ^ 2 := by rw [hr2]; ring
  have hAr0 : (√(u ^ 2 + v ^ 2 + z ^ 2)) ^ 2 - v ^ 2 ≠ 0 := by rw [← hAr]; exact hA.ne'
  rw [hAr]
  generalize √(u ^ 2 + v ^ 2 + z ^ 2) = r at hr hr2 hAr0 ⊢
  have hr0 : r ≠ 0 := hr.ne'
  have hc0 : v ^ 2 + z ^ 2 ≠ 0 := hc.ne'
  have hz0 : z ≠ 0 := hz.ne'
  field_simp

/-! ### Inner integrals -/

theorem kern_Gx_inner (u1 u2 v z : ℝ) (hz : 0 < z) :
    ∫ u in u1..u2, u / (u ^ 2 + v ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) =
      (√(u1 ^ 2 + v ^ 2 + z ^ 2))⁻¹ - (√(u2 ^ 2 + v ^ 2 + z ^ 2))⁻¹ := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => kern_deriv_invSqrt u v z hz)
    ((kern_cont_integrand (fun u => u) continuous_id v z hz).intervalIntegrable _ _)]
  ring

theorem kern_kInner_integral (k u1 u2 v z : ℝ) (hz : 0 < z) :
    ∫ u in u1..u2, k / (u ^ 2 + v ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) =
      k * u2 / ((v ^ 2 + z ^ 2) * √(u2 ^ 2 + v ^ 2 + z ^ 2)) -
        k * u1 / ((v ^ 2 + z ^ 2) * √(u1 ^ 2 + v ^ 2 + z ^ 2)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => kern_deriv_kInner k u v z hz)
    ((kern_cont_integrand (fun _ => k) continuous_const v z hz).intervalIntegrable _ _)]

/-! ### The three kernels -/

theorem lem0_3_Gx_proof (u1 u2 v1 v2 z : ℝ) (hz : 0 < z) :
    (1 / (2 * π)) * ∫ v in v1..v2, ∫ u in u1..u2, u / (u ^ 2 + v ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) =
      Gx u1 u2 v1 v2 z := by
  have hin : ∀ v : ℝ, ∫ u in u1..u2, u / (u ^ 2 + v ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) =
      (√(u1 ^ 2 + v ^ 2 + z ^ 2))⁻¹ - (√(u2 ^ 2 + v ^ 2 + z ^ 2))⁻¹ :=
    fun v => kern_Gx_inner u1 u2 v z hz
  simp_rw [hin]
  have hd : ∀ v : ℝ, HasDerivAt
      (fun v : ℝ => arsinh (v / √(u1 ^ 2 + z ^ 2)) - arsinh (v / √(u2 ^ 2 + z ^ 2)))
      ((√(u1 ^ 2 + v ^ 2 + z ^ 2))⁻¹ - (√(u2 ^ 2 + v ^ 2 + z ^ 2))⁻¹) v :=
    fun v => (kern_deriv_arsinh_pix u1 v z hz).sub (kern_deriv_arsinh_pix u2 v z hz)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
    (((kern_cont_invSqrt u1 z hz).sub (kern_cont_invSqrt u2 z hz)).intervalIntegrable _ _)]
  simp only [Gx]

theorem lem0_3_Gy_proof (u1 u2 v1 v2 z : ℝ) (hz : 0 < z) :
    (1 / (2 * π)) * ∫ v in v1..v2, ∫ u in u1..u2, v / (u ^ 2 + v ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) =
      Gy u1 u2 v1 v2 z := by
  have hin : ∀ v : ℝ, ∫ u in u1..u2, v / (u ^ 2 + v ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) =
      v * u2 / ((v ^ 2 + z ^ 2) * √(u2 ^ 2 + v ^ 2 + z ^ 2)) -
        v * u1 / ((v ^ 2 + z ^ 2) * √(u1 ^ 2 + v ^ 2 + z ^ 2)) :=
    fun v => kern_kInner_integral v u1 u2 v z hz
  simp_rw [hin]
  have hd : ∀ v : ℝ, HasDerivAt
      (fun v : ℝ => -arsinh (u2 / √(v ^ 2 + z ^ 2)) - -arsinh (u1 / √(v ^ 2 + z ^ 2)))
      (v * u2 / ((v ^ 2 + z ^ 2) * √(u2 ^ 2 + v ^ 2 + z ^ 2)) -
        v * u1 / ((v ^ 2 + z ^ 2) * √(u1 ^ 2 + v ^ 2 + z ^ 2))) v :=
    fun v => (kern_deriv_Gy_outer u2 v z hz).sub (kern_deriv_Gy_outer u1 v z hz)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
    (((kern_cont_outer (fun v => v) continuous_id u2 z hz).sub
      (kern_cont_outer (fun v => v) continuous_id u1 z hz)).intervalIntegrable _ _)]
  simp only [Gy]
  ring

theorem lem0_3_Gz_proof (u1 u2 v1 v2 z : ℝ) (hz : 0 < z) :
    (1 / (2 * π)) * ∫ v in v1..v2, ∫ u in u1..u2, z / (u ^ 2 + v ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) =
      Gz u1 u2 v1 v2 z := by
  have hin : ∀ v : ℝ, ∫ u in u1..u2, z / (u ^ 2 + v ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) =
      z * u2 / ((v ^ 2 + z ^ 2) * √(u2 ^ 2 + v ^ 2 + z ^ 2)) -
        z * u1 / ((v ^ 2 + z ^ 2) * √(u1 ^ 2 + v ^ 2 + z ^ 2)) :=
    fun v => kern_kInner_integral z u1 u2 v z hz
  simp_rw [hin]
  have hd : ∀ v : ℝ, HasDerivAt (fun v : ℝ => gzCorner u2 v z - gzCorner u1 v z)
      (z * u2 / ((v ^ 2 + z ^ 2) * √(u2 ^ 2 + v ^ 2 + z ^ 2)) -
        z * u1 / ((v ^ 2 + z ^ 2) * √(u1 ^ 2 + v ^ 2 + z ^ 2))) v :=
    fun v => (kern_deriv_gzCorner u2 v z hz).sub (kern_deriv_gzCorner u1 v z hz)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
    (((kern_cont_outer (fun _ => z) continuous_const u2 z hz).sub
      (kern_cont_outer (fun _ => z) continuous_const u1 z hz)).intervalIntegrable _ _)]
  simp only [Gz]

/-! ### Self-pixel values -/

theorem kern_gzCorner_neg_left (u v z : ℝ) : gzCorner (-u) v z = -gzCorner u v z := by
  simp only [gzCorner, neg_sq, neg_mul, neg_div, arctan_neg]

theorem kern_gzCorner_neg_right (u v z : ℝ) : gzCorner u (-v) z = -gzCorner u v z := by
  simp only [gzCorner, neg_sq, mul_neg, neg_div, arctan_neg]

/-- `arctan(a b/(z √(a² + b² + z²))) → π/2` as `z → 0⁺`. -/
theorem kern_gzCorner_tendsto (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun z => gzCorner a b z) (𝓝[>] 0) (𝓝 (π / 2)) := by
  have hcont : Continuous fun z : ℝ => z * √(a ^ 2 + b ^ 2 + z ^ 2) := by fun_prop
  have h0 : Tendsto (fun z : ℝ => z * √(a ^ 2 + b ^ 2 + z ^ 2)) (𝓝[>] 0) (𝓝 0) :=
    (hcont.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hpos : Tendsto (fun z : ℝ => z * √(a ^ 2 + b ^ 2 + z ^ 2)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : 0 < z := hz
    exact mul_pos hz' (Real.sqrt_pos.2 (by positivity))
  have h2 : Tendsto (fun z : ℝ => (z * √(a ^ 2 + b ^ 2 + z ^ 2))⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hpos
  have h3 : Tendsto (fun z : ℝ => a * b / (z * √(a ^ 2 + b ^ 2 + z ^ 2))) (𝓝[>] 0) atTop := by
    have := h2.const_mul_atTop (mul_pos ha hb)
    simpa only [div_eq_mul_inv] using this
  exact (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h3

theorem lem0_3_self_pixel_proof (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∀ z, 0 < z → Gx (-a) a (-b) b z = 0 ∧ Gy (-a) a (-b) b z = 0) ∧
      Tendsto (fun z => Gz (-a) a (-b) b z) (𝓝[>] 0) (𝓝 1) := by
  refine ⟨fun z _ => ⟨?_, ?_⟩, ?_⟩
  · simp only [Gx, neg_sq, sub_self, mul_zero]
  · simp only [Gy, neg_sq, sub_self, mul_zero]
  · have hfun : (fun z => Gz (-a) a (-b) b z) = fun z => (2 / π) * gzCorner a b z := by
      funext z
      simp only [Gz, kern_gzCorner_neg_left, kern_gzCorner_neg_right, neg_neg]
      ring
    rw [hfun]
    have h := (kern_gzCorner_tendsto a b ha hb).const_mul (2 / π)
    rwa [show 2 / π * (π / 2) = (1 : ℝ) by field_simp] at h

/-! ### Self-cell slope integral -/

theorem kern_slope_cont (u : ℝ) (hu : u ≠ 0) :
    Continuous fun v : ℝ => u ^ 2 / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) := by
  refine continuous_const.div ((Real.continuous_rpow_const (by norm_num)).comp (by fun_prop))
    fun v => ?_
  exact (Real.rpow_pos_of_pos (by positivity) _).ne'

/-- `d/dv (v/√(u² + v²)) = u²/(u² + v²)^{3/2}` for `u ≠ 0`. -/
theorem kern_slope_deriv (u v : ℝ) (hu : u ≠ 0) :
    HasDerivAt (fun v : ℝ => v / √(u ^ 2 + v ^ 2)) (u ^ 2 / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ)) v := by
  have hT : 0 < u ^ 2 + v ^ 2 := by positivity
  have hd : HasDerivAt (fun v : ℝ => u ^ 2 + v ^ 2) (2 * v) v := by
    convert (hasDerivAt_pow 2 v).const_add (u ^ 2) using 1
    norm_num
  have ht : 0 < √(u ^ 2 + v ^ 2) := Real.sqrt_pos.2 hT
  have h := (hasDerivAt_id' (x := v)).div (hd.sqrt hT.ne') ht.ne'
  convert h using 1
  rw [kern_rpow_three_halves hT]
  have ht2 : (√(u ^ 2 + v ^ 2)) ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt hT.le
  generalize √(u ^ 2 + v ^ 2) = t at ht ht2 ⊢
  rw [← ht2, show u ^ 2 = t ^ 2 - v ^ 2 by linarith]
  have ht0 : t ≠ 0 := ht.ne'
  field_simp

/-- Inner integral in `v`: `∫_{−b}^{b} u²/(u² + v²)^{3/2} dv = 2b/√(u² + b²)` for `u ≠ 0`. -/
theorem kern_slope_inner (u b : ℝ) (hb : 0 < b) (hu : u ≠ 0) :
    ∫ v in Set.Icc (-b) b, u ^ 2 / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) = 2 * b / √(u ^ 2 + b ^ 2) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => kern_slope_deriv u v hu)
      ((kern_slope_cont u hu).intervalIntegrable _ _), neg_sq]
  ring

theorem kern_slope_outer_cont (b : ℝ) (hb : 0 < b) :
    Continuous fun u : ℝ => 2 * b / √(u ^ 2 + b ^ 2) := by
  refine continuous_const.div (by fun_prop) fun u => ?_
  exact (Real.sqrt_pos.2 (by positivity)).ne'

theorem kern_slope_integrableOn (a b : ℝ) (hb : 0 < b) :
    IntegrableOn (fun q : ℝ × ℝ => q.1 ^ 2 / (q.1 ^ 2 + q.2 ^ 2) ^ (3 / 2 : ℝ))
      (Set.Icc (-a) a ×ˢ Set.Icc (-b) b) (volume.prod volume) := by
  have hmeas : Measurable fun q : ℝ × ℝ => q.1 ^ 2 / (q.1 ^ 2 + q.2 ^ 2) ^ (3 / 2 : ℝ) := by
    fun_prop
  rw [IntegrableOn, ← Measure.prod_restrict, integrable_prod_iff hmeas.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun u => ?_, ?_⟩
  · by_cases hu : u = 0
    · subst hu
      simp
    · exact (kern_slope_cont u hu).integrableOn_Icc
  · refine ((kern_slope_outer_cont b hb).integrableOn_Icc (a := -a) (b := a)).congr ?_
    refine ae_restrict_of_ae ((Measure.ae_ne volume (0 : ℝ)).mono fun u hu => ?_)
    dsimp only
    rw [← kern_slope_inner u b hb hu]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    exact (Real.norm_of_nonneg (by positivity)).symm

theorem kern_slope_integral (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ q in Set.Icc (-a) a ×ˢ Set.Icc (-b) b, q.1 ^ 2 / (q.1 ^ 2 + q.2 ^ 2) ^ (3 / 2 : ℝ) =
      4 * b * arsinh (a / b) := by
  rw [Measure.volume_eq_prod, setIntegral_prod _ (kern_slope_integrableOn a b hb)]
  have hae : ∀ᵐ u ∂(volume.restrict (Set.Icc (-a) a)),
      (∫ v in Set.Icc (-b) b, u ^ 2 / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ)) = 2 * b / √(u ^ 2 + b ^ 2) :=
    ae_restrict_of_ae ((Measure.ae_ne volume (0 : ℝ)).mono fun u hu => kern_slope_inner u b hb hu)
  refine (integral_congr_ae hae).trans ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => 2 * b * arsinh (u / b)) (2 * b / √(u ^ 2 + b ^ 2)) u :=
    fun u => by
      have h := (kern_deriv_arsinh_div b u hb).const_mul (2 * b)
      convert h using 1
      rw [add_comm (u ^ 2)]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((kern_slope_outer_cont b hb).intervalIntegrable _ _), neg_div, arsinh_neg]
  ring

theorem lem0_3_self_slope_proof (dx dy dBz : ℝ) (hx : 0 < dx) (hy : 0 < dy) :
    -(dBz / (2 * π)) *
        ∫ q in Set.Icc (-(dx / 2)) (dx / 2) ×ˢ Set.Icc (-(dy / 2)) (dy / 2),
          q.1 ^ 2 / (q.1 ^ 2 + q.2 ^ 2) ^ (3 / 2 : ℝ) =
      -(dy / π) * arsinh (dx / dy) * dBz := by
  rw [kern_slope_integral (dx / 2) (dy / 2) (by positivity) (by positivity),
    show dx / 2 / (dy / 2) = dx / dy by field_simp]
  ring

end SolarMHSVirial

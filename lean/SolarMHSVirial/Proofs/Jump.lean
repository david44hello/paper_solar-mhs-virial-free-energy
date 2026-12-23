-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Proofs.Auxiliary
public import SolarMHSVirial.Proofs.Poisson
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The vertical component as a Poisson integral, and its limit at the photosphere
-/

@[expose] public section
noncomputable section

namespace SolarMHSVirial
open MeasureTheory Matrix Real Filter Topology

namespace PotentialField

def radius (v : Plane) (z : ℝ) := Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + z ^ 2)

theorem heightBound (v : Plane) (z : ℝ) : z ≤ radius v z :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)])

theorem planeBound (v : Plane) (z : ℝ) : ‖v‖ ≤ radius v z := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg z]

theorem poissonNonneg {z : ℝ} (hz : 0 < z) (v : Plane) : 0 ≤ poisson z v := by
  unfold poisson
  positivity

theorem poissonBound {z d : ℝ} (hz : 0 < z) (hd : 0 < d) {v : Plane} (hv : d ≤ ‖v‖) :
    poisson z v ≤ z / d ^ 3 ∧
      poisson z v ≤ z * ((1 + 1 / d) ^ 3 * poisson 1 v) := by
  have hvz := hv.trans (planeBound v z)
  have hp := hd.trans_le hvz
  have hp1 : 0 < radius v 1 := zero_lt_one.trans_le (heightBound _ _)
  have hstep : radius v 1 ≤ radius v z + 1 := by
    have hs (t : ℝ) : (radius v t) ^ 2 = v 0 ^ 2 + v 1 ^ 2 + t ^ 2 :=
      Real.sq_sqrt (by positivity)
    nlinarith [hs 1, hs z, sq_nonneg z]
  have hcomp : radius v 1 ≤ (1 + 1 / d) * radius v z := by
    apply hstep.trans
    rw [add_mul, one_mul, one_div, inv_mul_eq_div]
    exact add_le_add le_rfl ((one_le_div hd).mpr hvz)
  change z / radius v z ^ 3 ≤ _ ∧ z / radius v z ^ 3 ≤
    z * ((1 + 1 / d) ^ 3 * (1 / radius v 1 ^ 3))
  refine ⟨div_le_div_of_nonneg_left hz.le (by positivity)
    (pow_le_pow_left₀ hd.le hvz _), ?_⟩
  rw [div_eq_mul_one_div z, ← div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ hz.le
  rw [← one_div (radius v z ^ 3), ← div_eq_mul_one_div ((1 + 1 / d) ^ 3),
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
  exact pow_le_pow_left₀ hp1.le hcomp _

theorem poissonContinuous {z : ℝ} (hz : 0 < z) (a : Plane) :
    Continuous (fun s => poisson z (s - a)) := by
  apply continuous_const.div
  · unfold Plane
    fun_prop
  · intro v
    exact pow_ne_zero 3 (hz.trans_le (heightBound (v - a) z)).ne'

theorem weightedIntegrable {z : ℝ} (hz : 0 < z) {f : Plane → ℝ} (hf : Integrable f)
    (a : Plane) : Integrable (fun s => poisson z (s - a) * f s) := by
  apply (hf.abs.const_mul (z / z ^ 3)).mono'
    ((poissonContinuous hz a).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards with s
  change ‖poisson z (s - a) * f s‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonNonneg hz _)]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hz.le (by positivity)
    (pow_le_pow_left₀ hz.le (heightBound (s - a) z) _)) (abs_nonneg _)

/-- Vertical component expressed as the normalized planar Poisson integral,
using zero extension outside the observed patch. -/
theorem verticalFormula {U : Set Plane} (hU : MeasurableSet U)
    {Bz : Plane → ℝ} (hB : IntegrableOn Bz U) (a : Plane) {z : ℝ} (hz : 0 < z) :
    potFieldOn U Bz (photo a + z • zhat) 2 =
      (1 / (2 * π)) * ∫ s, poisson z (s - a) * U.indicator Bz s := by
  let r := photo a + z • zhat
  have hr : 0 < r 2 := by simpa [r, photo, zhat] using hz
  let L : Vec3 →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have hi := L.integral_comp_comm (kernelIntegrable hB hr)
  have he (s : Plane) : eucl (r - photo s) = radius (s - a) z := by
    unfold eucl radius
    congr 1
    simp [r, photo, zhat, dotProduct, Fin.sum_univ_three]
    ring
  rw [potential_eq]
  change (1 / (2 * π)) * L (∫ s in U, Bz s • kernel (r - photo s)) = _
  rw [← hi]
  congr 1
  have he' : (fun s => poisson z (s - a) * U.indicator Bz s) =
      U.indicator (fun s => poisson z (s - a) * Bz s) := by
    ext s
    by_cases h : s ∈ U <;> simp [h]
  rw [he', integral_indicator hU]
  apply integral_congr_ae
  filter_upwards with s
  change Bz s * ((eucl (r - photo s) ^ 3)⁻¹ * (r - photo s) 2) =
    z / radius (s - a) z ^ 3 * Bz s
  rw [he, show (r - photo s) 2 = z by simp [r, photo, zhat]]
  ring

/-- Integrable controls for the part of the error outside a neighborhood.
The first term uses the absolute flux. The second uses a fixed Poisson kernel. -/
def majorant (f : Plane → ℝ) (a : Plane) (d : ℝ) (s : Plane) :=
  |f s| / d ^ 3 + (1 + 1 / d) ^ 3 * poisson 1 (s - a) * |f a|

theorem majorantIntegrable {f : Plane → ℝ} (hf : Integrable f) (a : Plane) (d : ℝ) :
    Integrable (majorant f a d) :=
  (hf.abs.div_const _).add (((poissonIntegrable zero_lt_one a).const_mul _).mul_const _)

theorem approxBound {f : Plane → ℝ} {a : Plane} {η d : ℝ} (hη : 0 < η) (hd : 0 < d)
    (hc : ∀ s, ‖s - a‖ < d → |f s - f a| < η)
    {z : ℝ} (hz : 0 < z) (s : Plane) :
    |poisson z (s - a) * f s - poisson z (s - a) * f a| ≤
      η * poisson z (s - a) + z * majorant f a d s := by
  rw [← mul_sub, abs_mul, abs_of_nonneg (poissonNonneg hz _)]
  have hP := poissonNonneg hz (s - a)
  have hP1 := poissonNonneg zero_lt_one (s - a)
  rcases lt_or_ge ‖s - a‖ d with hnear | hfar
  · have hm : 0 ≤ z * majorant f a d s := by unfold majorant; positivity
    rw [mul_comm η]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hc s hnear).le hP) hm
  · obtain ⟨h1,h2⟩ := poissonBound hz hd hfar
    apply le_add_of_nonneg_of_le (by positivity)
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hP).trans ?_
    rw [mul_add]
    refine (add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg (f s)))
      (mul_le_mul_of_nonneg_right h2 (abs_nonneg (f a)))).trans_eq ?_
    unfold majorant
    ring

theorem approxIntegral {f : Plane → ℝ} (hf : Integrable f) {a : Plane} {η d : ℝ}
    (hη : 0 < η) (hd : 0 < d) (hc : ∀ s, ‖s - a‖ < d → |f s - f a| < η)
    {z : ℝ} (hz : 0 < z) :
    |(∫ s, poisson z (s - a) * f s) - 2 * π * f a| ≤
      η * (2 * π) + z * ∫ s, majorant f a d s := by
  have hp := poissonIntegrable hz a
  have hi := majorantIntegrable hf a d
  have hu := (hp.const_mul η).add (hi.const_mul z)
  have hv := (weightedIntegrable hz hf a).sub (hp.mul_const (f a))
  have hm := (abs_integral_le_integral_abs (μ := volume)
    (f := fun s => poisson z (s - a) * f s - poisson z (s - a) * f a)).trans
    (integral_mono hv.abs hu fun s => approxBound hη hd hc hz s)
  rw [integral_sub (weightedIntegrable hz hf a) (hp.mul_const (f a)),
    integral_add' (hp.const_mul η) (hi.const_mul z), integral_const_mul, integral_const_mul,
    integral_mul_const, massAt hz] at hm
  exact hm

theorem poissonLimit {f : Plane → ℝ} (hf : Integrable f) {a : Plane}
    (hc : ContinuousAt f a) :
    Tendsto (fun z => (1 / (2 * π)) * ∫ s, poisson z (s - a) * f s) (𝓝[>] 0) (𝓝 (f a)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d,hd,hdist⟩ := Metric.continuousAt_iff.mp hc (ε / 2) (half_pos hε)
  let M := ∫ s, majorant f a d s
  have hm : Tendsto (fun z : ℝ => z * M) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ht.mul_const M
  have hπ := Real.pi_pos
  filter_upwards [self_mem_nhdsWithin, hm.eventually (gt_mem_nhds
      (show 0 < ε * π by positivity))] with z hz hsmall
  have h := approxIntegral hf (a := a) (half_pos hε) hd (fun s hs => by
    have he := hdist (x := s) (by rwa [dist_eq_norm])
    rwa [Real.dist_eq] at he) (show 0 < z from hz)
  change z * M < ε * π at hsmall
  dsimp only [M] at hsmall
  rw [Real.dist_eq, abs_lt, one_div, ← div_eq_inv_mul]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
    linarith [(abs_le.mp h).1]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
    linarith [(abs_le.mp h).2]

end PotentialField

theorem lem0_1_jump_proof (U : Set (Fin 2 → ℝ)) (hU : MeasurableSet U) (Bz : (Fin 2 → ℝ) → ℝ)
    (hBz : IntegrableOn Bz U) (s0 : Fin 2 → ℝ) (hs0 : s0 ∈ interior U) (hc : ContinuousAt Bz s0) :
    Tendsto (fun z : ℝ => potFieldOn U Bz (photo s0 + z • zhat) 2) (𝓝[>] 0) (𝓝 (Bz s0)) := by
  let f := U.indicator Bz
  have hf : Integrable f := (integrable_indicator_iff hU).mpr hBz
  have he : f =ᶠ[𝓝 s0] Bz := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hs0] with s hs
    exact Set.indicator_of_mem hs Bz
  have hc' : ContinuousAt f s0 := hc.congr he.symm
  have h := PotentialField.poissonLimit hf hc'
  rw [he.eq_of_nhds] at h
  exact h.congr' (by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (PotentialField.verticalFormula hU hBz s0 (show 0 < z from hz)).symm)

end SolarMHSVirial

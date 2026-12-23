-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs
public import SolarMHSVirial.Proofs.Harmonic
public import SolarMHSVirial.Proofs.Poisson
public import SolarMHSVirial.Proofs.Jump
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

public section

/-!
# The potential field on horizontal planes

The flux of vertical momentum `∫ (P_z² - P_x² - P_y²)` through the plane at height `z` has derivative zero in `z`, because the
field `P` is curl-free and divergence-free, and it tends to zero as `z → ∞`. So the horizontal and the vertical components of `P`
have the same norm in `L²` on every plane. The vertical component is a Poisson integral, a contraction in `L²`.
-/

namespace SolarMHSVirial

open Matrix Real MeasureTheory Set Filter Topology

namespace PlaneBound

open PotentialField

/-! ## Points on a plane -/

theorem lift_eq (s : Plane) (z : ℝ) : lift s z = photo s + z • zhat := by
  ext i
  fin_cases i <;> simp [lift, photo, zhat]

theorem eucl_lift_sub (s t : Plane) (z : ℝ) : eucl (lift s z - photo t) = radius (s - t) z := by
  unfold eucl radius
  congr 1
  simp [lift, photo, dotProduct, Fin.sum_univ_three]
  ring

theorem eucl_sq (v : Vec3) : eucl v ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [sqEucl]
  simp [dotProduct, Fin.sum_univ_three]
  ring

theorem lift_hasDerivAt (s : Plane) (z : ℝ) : HasDerivAt (lift s) (Pi.single 2 1) z := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [lift] using hasDerivAt_const z (s 0)
  · simpa [lift] using hasDerivAt_const z (s 1)
  · simpa [lift] using hasDerivAt_id' z

/-- The linear part of `s ↦ lift s z`. -/
noncomputable def liftL : Plane →L[ℝ] Vec3 :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1, 0]

theorem lift_hasFDerivAt (s : Plane) (z : ℝ) : HasFDerivAt (fun x => lift x z) liftL s := by
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · exact (ContinuousLinearMap.proj 0 : Plane →L[ℝ] ℝ).hasFDerivAt
  · exact (ContinuousLinearMap.proj 1 : Plane →L[ℝ] ℝ).hasFDerivAt
  · exact hasFDerivAt_const z s

theorem liftL_single (j : Fin 2) : liftL (Pi.single j 1) = Pi.single j.castSucc 1 := by
  ext i
  fin_cases i <;> fin_cases j <;> simp [liftL]

theorem lift_continuous (z : ℝ) : Continuous (fun s => lift s z) :=
  continuous_iff_continuousAt.mpr fun s => (lift_hasFDerivAt s z).continuousAt

/-! ## The weight `1/(1 + |s|²)` -/

/-- The weight `1/(1 + |s|²)`. -/
noncomputable def weight (s : Plane) : ℝ := (1 + ‖s‖ ^ 2)⁻¹

theorem weight_pos (s : Plane) : 0 < weight s := by
  unfold weight
  positivity

theorem weight_sq_integrable : Integrable (fun s : Plane => weight s ^ 2) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := Plane) (μ := volume) (r := 4) (by simp; norm_num)
  refine h.congr (Eventually.of_forall fun s => ?_)
  have hp : (0 : ℝ) < 1 + ‖s‖ ^ 2 := by positivity
  change (1 + ‖s‖ ^ 2) ^ (-4 / 2 : ℝ) = ((1 + ‖s‖ ^ 2)⁻¹) ^ 2
  rw [show (-4 / 2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp.le, Real.rpow_natCast, inv_pow]

theorem inv_radius_sq_le {R z₀ z : ℝ} (hz₀ : 0 < z₀) (hz : z₀ ≤ z) {s t : Plane} (ht : ‖t‖ ≤ R) :
    1 / radius (s - t) z ^ 2 ≤ (2 + (1 + 2 * R ^ 2) / z₀ ^ 2) * weight s := by
  have h1 : z₀ ≤ radius (s - t) z := hz.trans (heightBound _ _)
  have hp : 0 < radius (s - t) z := hz₀.trans_le h1
  have h2 : ‖s‖ ≤ radius (s - t) z + R := by
    calc ‖s‖ = ‖(s - t) + t‖ := by rw [sub_add_cancel]
      _ ≤ ‖s - t‖ + ‖t‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (planeBound _ _) ht
  have h3 : ‖s‖ ^ 2 ≤ 2 * radius (s - t) z ^ 2 + 2 * R ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg s) h2 2
    nlinarith [sq_nonneg (radius (s - t) z - R)]
  have h4 : (1 : ℝ) ≤ radius (s - t) z ^ 2 / z₀ ^ 2 := by
    rw [one_le_div (by positivity)]
    exact pow_le_pow_left₀ hz₀.le h1 2
  have h5 : 1 + ‖s‖ ^ 2 ≤ (2 + (1 + 2 * R ^ 2) / z₀ ^ 2) * radius (s - t) z ^ 2 := by
    have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 1 + 2 * R ^ 2)
    calc 1 + ‖s‖ ^ 2 ≤ 2 * radius (s - t) z ^ 2 + (1 + 2 * R ^ 2) * 1 := by linarith
      _ ≤ 2 * radius (s - t) z ^ 2 + (1 + 2 * R ^ 2) * (radius (s - t) z ^ 2 / z₀ ^ 2) := by linarith
      _ = _ := by ring
  unfold weight
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact h5

/-! ## Bounds for the potential field and its derivative -/

theorem lift_pos {z : ℝ} (hz : 0 < z) (s : Plane) : 0 < (lift s z) 2 := by simpa [lift] using hz

theorem bounds {S : Set Plane} (hS : MeasurableSet S) (hb : Bornology.IsBounded S) {f : Plane → ℝ}
    (hf : IntegrableOn f S) {z₀ : ℝ} (hz₀ : 0 < z₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, z₀ ≤ z → ∀ s, ‖potFieldOn S f (lift s z)‖ ≤ C * weight s ∧
      ‖fderiv ℝ (potFieldOn S f) (lift s z)‖ ≤ C * weight s := by
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  set A : ℝ := 2 + (1 + 2 * R ^ 2) / z₀ ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  set I : ℝ := ∫ t in S, |f t| with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  have hπ : 0 ≤ 1 / (2 * π) := by positivity
  refine ⟨1 / (2 * π) * (I * ((1 + 10 / z₀) * A)), by positivity, fun z hz s => ?_⟩
  have hzp : 0 < z := hz₀.trans_le hz
  have hw := weight_pos s
  have key (t : Plane) (ht : t ∈ S) : ‖kernel (lift s z - photo t)‖ ≤ (1 + 10 / z₀) * A * weight s ∧
      ‖jac (lift s z - photo t)‖ ≤ (1 + 10 / z₀) * A * weight s := by
    have h1 : z₀ ≤ radius (s - t) z := hz.trans (heightBound _ _)
    have hp : 0 < radius (s - t) z := hz₀.trans_le h1
    have hq := inv_radius_sq_le hz₀ hz (s := s) (hR t ht)
    rw [← hA] at hq
    have hpe : 0 < eucl (lift s z - photo t) := by rwa [eucl_lift_sub]
    have h10 : 0 ≤ 10 / z₀ := by positivity
    have hAw : 0 ≤ A * weight s := by positivity
    constructor
    · refine (kernelBound hpe).trans ?_
      rw [eucl_lift_sub]
      refine hq.trans ?_
      nlinarith [mul_nonneg h10 hAw]
    · refine (jacBound hpe).trans ?_
      rw [eucl_lift_sub]
      calc 10 / radius (s - t) z ^ 3 = 10 / radius (s - t) z * (1 / radius (s - t) z ^ 2) := by
            field_simp
        _ ≤ 10 / z₀ * (A * weight s) := by
            apply mul_le_mul _ hq (by positivity) h10
            exact div_le_div_of_nonneg_left (by norm_num) hz₀ h1
        _ ≤ _ := by nlinarith
  have hbd : Integrable (fun t => |f t| * ((1 + 10 / z₀) * A * weight s)) (volume.restrict S) :=
    hf.abs.mul_const _
  have hint : ∫ t in S, |f t| * ((1 + 10 / z₀) * A * weight s) = I * ((1 + 10 / z₀) * A * weight s) := by
    rw [integral_mul_const]
  constructor
  · rw [potential_eq]
    change ‖(1 / (2 * π)) • ∫ t in S, f t • kernel (lift s z - photo t)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hπ, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hπ
    refine (norm_integral_le_of_norm_le hbd ?_).trans_eq (hint.trans (by ring))
    filter_upwards [ae_restrict_mem hS] with t ht
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (key t ht).1 (abs_nonneg _)
  · rw [(potentialDerivative hf (lift_pos hzp s)).fderiv, norm_smul, Real.norm_of_nonneg hπ, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hπ
    refine (norm_integral_le_of_norm_le hbd ?_).trans_eq (hint.trans (by ring))
    filter_upwards [ae_restrict_mem hS] with t ht
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (key t ht).2 (abs_nonneg _)

theorem height_bound {S : Set Plane} {f : Plane → ℝ} (hf : IntegrableOn f S) {z : ℝ} (hz : 0 < z) (s : Plane) :
    ‖potFieldOn S f (lift s z)‖ ≤ 1 / (2 * π) * (∫ t in S, |f t|) * (1 / z ^ 2) := by
  have hπ : 0 ≤ 1 / (2 * π) := by positivity
  rw [potential_eq]
  change ‖(1 / (2 * π)) • ∫ t in S, f t • kernel (lift s z - photo t)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg hπ, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hπ
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hf.abs.mul_const _) (Eventually.of_forall fun t => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hp : 0 < radius (s - t) z := hz.trans_le (heightBound _ _)
  refine (kernelBound (by rwa [eucl_lift_sub])).trans ?_
  rw [eucl_lift_sub]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hz.le (heightBound _ _) 2)

/-- A product of two functions that decay like the weight is integrable. -/
theorem integrable_mul_of_weight {u v : Plane → ℝ} {C : ℝ} (hu : AEStronglyMeasurable u) (hv : AEStronglyMeasurable v)
    (hu' : ∀ s, |u s| ≤ C * weight s) (hv' : ∀ s, |v s| ≤ C * weight s) : Integrable (fun s => u s * v s) := by
  apply (weight_sq_integrable.const_mul (C ^ 2)).mono' (hu.mul hv)
  filter_upwards with s
  rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
  calc |u s| * |v s| ≤ (C * weight s) * (C * weight s) :=
        mul_le_mul (hu' s) (hv' s) (abs_nonneg _) ((abs_nonneg _).trans (hu' s))
    _ = _ := by ring

theorem pd_bound (F : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) : |pd F x i j| ≤ ‖fderiv ℝ F x‖ := by
  unfold pd
  rw [← Real.norm_eq_abs]
  refine (norm_le_pi_norm (fderiv ℝ F x (Pi.single j 1)) i).trans ?_
  refine ((fderiv ℝ F x).le_opNorm _).trans_eq ?_
  rw [Pi.norm_single, norm_one, mul_one]

/-! ## The flux of vertical momentum -/

section Flux

variable {S : Set Plane} {f : Plane → ℝ}

theorem field_differentiableAt (hf : IntegrableOn f S) {z : ℝ} (hz : 0 < z) (s : Plane) :
    DifferentiableAt ℝ (potFieldOn S f) (lift s z) := (harmonicField hf (lift_pos hz s)).1

theorem field_hasFDerivAt (hf : IntegrableOn f S) {z : ℝ} (hz : 0 < z) (i : Fin 3) (s : Plane) :
    HasFDerivAt (fun x => potFieldOn S f (lift x z) i)
      ((ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ).comp ((fderiv ℝ (potFieldOn S f) (lift s z)).comp liftL)) s := by
  have h1 : HasFDerivAt (fun x => potFieldOn S f (lift x z)) ((fderiv ℝ (potFieldOn S f) (lift s z)).comp liftL) s :=
    HasFDerivAt.comp (g := potFieldOn S f) (f := fun x => lift x z) s (field_differentiableAt hf hz s).hasFDerivAt
      (lift_hasFDerivAt s z)
  exact hasFDerivAt_pi'.mp h1 i

theorem field_fderiv (hf : IntegrableOn f S) {z : ℝ} (hz : 0 < z) (i : Fin 3) (j : Fin 2) (s : Plane) :
    fderiv ℝ (fun x => potFieldOn S f (lift x z) i) s (Pi.single j 1) =
      pd (potFieldOn S f) (lift s z) i j.castSucc := by
  rw [(field_hasFDerivAt hf hz i s).fderiv]
  simp only [ContinuousLinearMap.comp_apply, liftL_single, ContinuousLinearMap.proj_apply]
  rfl

theorem field_hasDerivAt (hf : IntegrableOn f S) {z : ℝ} (hz : 0 < z) (i : Fin 3) (s : Plane) :
    HasDerivAt (fun h => potFieldOn S f (lift s h) i) (pd (potFieldOn S f) (lift s z) i 2) z :=
  hasDerivAt_pi.mp ((field_differentiableAt hf hz s).hasFDerivAt.comp_hasDerivAt z (lift_hasDerivAt s z)) i

theorem field_measurable (hf : IntegrableOn f S) {z : ℝ} (hz : 0 < z) (i : Fin 3) :
    AEStronglyMeasurable (fun s => potFieldOn S f (lift s z) i) :=
  (continuous_iff_continuousAt.mpr fun s => (field_hasFDerivAt hf hz i s).continuousAt).aestronglyMeasurable

theorem pd_measurable (z : ℝ) (i j : Fin 3) :
    AEStronglyMeasurable (fun s => pd (potFieldOn S f) (lift s z) i j) :=
  ((measurable_pi_apply i).comp ((measurable_fderiv_apply_const ℝ (potFieldOn S f) (Pi.single j 1)).comp
    (lift_continuous z).measurable)).aestronglyMeasurable

/-- Componentwise bounds, uniform for all heights above `z₀`. -/
theorem component_bounds (hS : MeasurableSet S) (hb : Bornology.IsBounded S) (hf : IntegrableOn f S) {z₀ : ℝ} (hz₀ : 0 < z₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, z₀ ≤ z → ∀ s, (∀ i, |potFieldOn S f (lift s z) i| ≤ C * weight s) ∧
      ∀ i j, |pd (potFieldOn S f) (lift s z) i j| ≤ C * weight s := by
  obtain ⟨C, hC, h⟩ := bounds hS hb hf hz₀
  exact ⟨C, hC, fun z hz s => ⟨fun i => (norm_le_pi_norm (potFieldOn S f (lift s z)) i).trans (h z hz s).1,
    fun i j => (pd_bound _ _ i j).trans (h z hz s).2⟩⟩

theorem field_mul_integrable (hS : MeasurableSet S) (hb : Bornology.IsBounded S) (hf : IntegrableOn f S) {z : ℝ} (hz : 0 < z)
    (i j : Fin 3) : Integrable (fun s => potFieldOn S f (lift s z) i * potFieldOn S f (lift s z) j) := by
  obtain ⟨C, _, h⟩ := component_bounds hS hb hf hz
  exact integrable_mul_of_weight (field_measurable hf hz i) (field_measurable hf hz j)
    (fun s => (h z le_rfl s).1 i) (fun s => (h z le_rfl s).1 j)

theorem field_mul_pd_integrable (hS : MeasurableSet S) (hb : Bornology.IsBounded S) (hf : IntegrableOn f S) {z : ℝ}
    (hz : 0 < z) (i j k : Fin 3) :
    Integrable (fun s => potFieldOn S f (lift s z) i * pd (potFieldOn S f) (lift s z) j k) := by
  obtain ⟨C, _, h⟩ := component_bounds hS hb hf hz
  exact integrable_mul_of_weight (field_measurable hf hz i) (pd_measurable z j k)
    (fun s => (h z le_rfl s).1 i) (fun s => (h z le_rfl s).2 j k)

/-- Integration by parts in a horizontal direction. -/
theorem by_parts (hS : MeasurableSet S) (hb : Bornology.IsBounded S) (hf : IntegrableOn f S) {z : ℝ} (hz : 0 < z)
    (i k : Fin 3) (j : Fin 2) :
    ∫ s, potFieldOn S f (lift s z) i * pd (potFieldOn S f) (lift s z) k j.castSucc =
      -∫ s, potFieldOn S f (lift s z) k * pd (potFieldOn S f) (lift s z) i j.castSucc := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Plane)) (v := Pi.single j 1)
    (f := fun s => potFieldOn S f (lift s z) i) (g := fun s => potFieldOn S f (lift s z) k)
    (by simpa only [field_fderiv hf hz, mul_comm] using field_mul_pd_integrable hS hb hf hz k i j.castSucc)
    (by simpa only [field_fderiv hf hz] using field_mul_pd_integrable hS hb hf hz i k j.castSucc)
    (field_mul_integrable hS hb hf hz i k)
    (fun s _ => (field_hasFDerivAt hf hz i s).differentiableAt)
    (fun s _ => (field_hasFDerivAt hf hz k s).differentiableAt)
  simp only [field_fderiv hf hz] at h
  rw [h]
  simp only [mul_comm]

/-- The density `P_z² - P_x² - P_y²` of the flux of vertical momentum. -/
noncomputable def fluxDensity (S : Set Plane) (f : Plane → ℝ) (z : ℝ) (s : Plane) : ℝ :=
  potFieldOn S f (lift s z) 2 * potFieldOn S f (lift s z) 2 - potFieldOn S f (lift s z) 0 * potFieldOn S f (lift s z) 0 -
    potFieldOn S f (lift s z) 1 * potFieldOn S f (lift s z) 1

/-- The vertical derivative of `fluxDensity`. -/
noncomputable def fluxDeriv (S : Set Plane) (f : Plane → ℝ) (z : ℝ) (s : Plane) : ℝ :=
  2 * (potFieldOn S f (lift s z) 2 * pd (potFieldOn S f) (lift s z) 2 2) -
    2 * (potFieldOn S f (lift s z) 0 * pd (potFieldOn S f) (lift s z) 0 2) -
    2 * (potFieldOn S f (lift s z) 1 * pd (potFieldOn S f) (lift s z) 1 2)

theorem fluxDensity_hasDerivAt (hf : IntegrableOn f S) {z : ℝ} (hz : 0 < z) (s : Plane) :
    HasDerivAt (fun h => fluxDensity S f h s) (fluxDeriv S f z s) z := by
  have h (i : Fin 3) := (field_hasDerivAt hf hz i s).mul (field_hasDerivAt hf hz i s)
  refine (((h 2).sub (h 0)).sub (h 1)).congr_deriv ?_
  unfold fluxDeriv
  ring

theorem fluxDensity_integrable (hS : MeasurableSet S) (hb : Bornology.IsBounded S) (hf : IntegrableOn f S) {z : ℝ}
    (hz : 0 < z) : Integrable (fluxDensity S f z) :=
  ((field_mul_integrable hS hb hf hz 2 2).sub (field_mul_integrable hS hb hf hz 0 0)).sub
    (field_mul_integrable hS hb hf hz 1 1)

theorem fluxDeriv_integrable (hS : MeasurableSet S) (hb : Bornology.IsBounded S) (hf : IntegrableOn f S) {z : ℝ}
    (hz : 0 < z) : Integrable (fluxDeriv S f z) :=
  (((field_mul_pd_integrable hS hb hf hz 2 2 2).const_mul 2).sub
    ((field_mul_pd_integrable hS hb hf hz 0 0 2).const_mul 2)).sub
    ((field_mul_pd_integrable hS hb hf hz 1 1 2).const_mul 2)

/-- For a curl-free and divergence-free field the vertical derivative of the density is a horizontal divergence, so its integral
is zero. -/
theorem integral_fluxDeriv (hS : MeasurableSet S) (hb : Bornology.IsBounded S) (hf : IntegrableOn f S) {z : ℝ}
    (hz : 0 < z) : ∫ s, fluxDeriv S f z s = 0 := by
  have hrw (s : Plane) : fluxDeriv S f z s =
      -2 * (potFieldOn S f (lift s z) 2 * pd (potFieldOn S f) (lift s z) 0 (Fin.castSucc (0 : Fin 2)) +
        potFieldOn S f (lift s z) 0 * pd (potFieldOn S f) (lift s z) 2 (Fin.castSucc (0 : Fin 2))) +
      -2 * (potFieldOn S f (lift s z) 2 * pd (potFieldOn S f) (lift s z) 1 (Fin.castSucc (1 : Fin 2)) +
        potFieldOn S f (lift s z) 1 * pd (potFieldOn S f) (lift s z) 2 (Fin.castSucc (1 : Fin 2))) := by
    obtain ⟨_, hd, hc⟩ := harmonicField hf (lift_pos hz s)
    have h0 : pd (potFieldOn S f) (lift s z) 2 1 - pd (potFieldOn S f) (lift s z) 1 2 = 0 := congrFun hc 0
    have h1 : pd (potFieldOn S f) (lift s z) 0 2 - pd (potFieldOn S f) (lift s z) 2 0 = 0 := congrFun hc 1
    unfold div at hd
    rw [Fin.sum_univ_three] at hd
    have e0 : Fin.castSucc (0 : Fin 2) = (0 : Fin 3) := rfl
    have e1 : Fin.castSucc (1 : Fin 2) = (1 : Fin 3) := rfl
    rw [e0, e1]
    unfold fluxDeriv
    linear_combination 2 * potFieldOn S f (lift s z) 2 * hd + 2 * potFieldOn S f (lift s z) 1 * h0 -
      2 * potFieldOn S f (lift s z) 0 * h1
  have hi (i k : Fin 3) (j : Fin 2) := field_mul_pd_integrable hS hb hf hz i k j.castSucc
  have hzero (i : Fin 3) (j : Fin 2) :
      ∫ s, (potFieldOn S f (lift s z) 2 * pd (potFieldOn S f) (lift s z) i j.castSucc +
        potFieldOn S f (lift s z) i * pd (potFieldOn S f) (lift s z) 2 j.castSucc) = 0 := by
    rw [integral_add (hi 2 i j) (hi i 2 j), by_parts hS hb hf hz 2 i j, neg_add_cancel]
  simp only [hrw]
  rw [integral_add (((hi 2 0 0).fun_add (hi 0 2 0)).const_mul (-2)) (((hi 2 1 1).fun_add (hi 1 2 1)).const_mul (-2)),
    integral_const_mul, integral_const_mul, hzero 0 0, hzero 1 1]
  simp

/-- The flux of vertical momentum does not depend on the height. -/
theorem flux_hasDerivAt (hS : MeasurableSet S) (hb : Bornology.IsBounded S) (hf : IntegrableOn f S) {z : ℝ}
    (hz : 0 < z) : HasDerivAt (fun h => ∫ s, fluxDensity S f h s) 0 z := by
  obtain ⟨C, hC, h⟩ := component_bounds hS hb hf (half_pos hz)
  have hnhds : Ioi (z / 2) ∈ 𝓝 z := Ioi_mem_nhds (half_lt_self hz)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure Plane))
    (F := fluxDensity S f) (F' := fluxDeriv S f) (bound := fun s => 6 * C ^ 2 * weight s ^ 2) hnhds
    (by
      filter_upwards [hnhds] with x hx
      exact (fluxDensity_integrable hS hb hf ((half_pos hz).trans hx)).aestronglyMeasurable)
    (fluxDensity_integrable hS hb hf hz) (fluxDeriv_integrable hS hb hf hz).aestronglyMeasurable
    (Eventually.of_forall fun s x hx => ?_) (weight_sq_integrable.const_mul _)
    (Eventually.of_forall fun s x hx => fluxDensity_hasDerivAt hf ((half_pos hz).trans hx) s)).2
  · rwa [integral_fluxDeriv hS hb hf hz] at hd
  · have hb' := h x (le_of_lt hx) s
    have hm (i : Fin 3) : |potFieldOn S f (lift s x) i * pd (potFieldOn S f) (lift s x) i 2| ≤ C ^ 2 * weight s ^ 2 := by
      rw [abs_mul]
      calc _ ≤ (C * weight s) * (C * weight s) :=
            mul_le_mul (hb'.1 i) (hb'.2 i 2) (abs_nonneg _) ((abs_nonneg _).trans (hb'.1 i))
        _ = _ := by ring
    have h0 := abs_le.mp (hm 0)
    have h1 := abs_le.mp (hm 1)
    have h2 := abs_le.mp (hm 2)
    rw [Real.norm_eq_abs, abs_le]
    unfold fluxDeriv
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

/-- The flux of vertical momentum vanishes at infinity. -/
theorem flux_tendsto (hS : MeasurableSet S) (hb : Bornology.IsBounded S) (hf : IntegrableOn f S) :
    Tendsto (fun h => ∫ s, fluxDensity S f h s) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := component_bounds hS hb hf one_pos
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure Plane)) (l := atTop)
    (F := fluxDensity S f) (f := fun _ => (0 : ℝ)) (fun s => 3 * C ^ 2 * weight s ^ 2)
    (by
      filter_upwards [eventually_ge_atTop 1] with x hx
      exact (fluxDensity_integrable hS hb hf (one_pos.trans_le hx)).aestronglyMeasurable)
    (by
      filter_upwards [eventually_ge_atTop 1] with x hx
      filter_upwards with s
      have hm (i : Fin 3) : potFieldOn S f (lift s x) i * potFieldOn S f (lift s x) i ≤ C ^ 2 * weight s ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) ((h x hx s).1 i) 2
        rw [sq_abs] at this
        linarith [this, mul_pow C (weight s) 2, sq (potFieldOn S f (lift s x) i)]
      have hn (i : Fin 3) := mul_self_nonneg (potFieldOn S f (lift s x) i)
      rw [Real.norm_eq_abs, abs_le]
      unfold fluxDensity
      constructor <;> linarith [hm 0, hm 1, hm 2, hn 0, hn 1, hn 2])
    (weight_sq_integrable.const_mul _)
    (Eventually.of_forall fun s => ?_)
  · simpa using hlim
  · have hc (i : Fin 3) : Tendsto (fun x => potFieldOn S f (lift s x) i) atTop (𝓝 0) := by
      have ht : Tendsto (fun x : ℝ => 1 / (2 * π) * (∫ t in S, |f t|) * (1 / x ^ 2)) atTop (𝓝 0) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_pow_atTop (α := ℝ) two_ne_zero)
        simpa using this.const_mul (1 / (2 * π) * (∫ t in S, |f t|))
      refine squeeze_zero_norm' ?_ ht
      filter_upwards [eventually_gt_atTop 0] with x hx
      exact (norm_le_pi_norm (potFieldOn S f (lift s x)) i).trans (height_bound hf hx s)
    have := (((hc 2).mul (hc 2)).sub ((hc 0).mul (hc 0))).sub ((hc 1).mul (hc 1))
    simpa [fluxDensity] using this

/-- The flux of vertical momentum through every plane above the photosphere is zero. -/
theorem flux_eq_zero (hS : MeasurableSet S) (hb : Bornology.IsBounded S) (hf : IntegrableOn f S) {z : ℝ} (hz : 0 < z) :
    ∫ s, fluxDensity S f z s = 0 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := z) (f := fun h => ∫ s, fluxDensity S f h s) (f' := fun _ => 0)
    (fun x hx => flux_hasDerivAt hS hb hf (hz.trans_le hx)) integrableOn_zero (flux_tendsto hS hb hf)
  simp only [integral_zero, zero_sub] at h
  linarith

end Flux

/-! ## The Poisson integral is a contraction in `L²` -/

/-- Cauchy-Schwarz for the probability density `poisson z (· - a) / (2π)`. -/
theorem poisson_sq_le {z : ℝ} (hz : 0 < z) {g : Plane → ℝ} (hg : Integrable g) (hg2 : Integrable fun s => g s ^ 2) (a : Plane) :
    (1 / (2 * π) * ∫ s, poisson z (s - a) * g s) ^ 2 ≤ 1 / (2 * π) * ∫ s, poisson z (s - a) * g s ^ 2 := by
  set m : ℝ := 1 / (2 * π) * ∫ s, poisson z (s - a) * g s with hm
  have hπ := Real.pi_pos
  have h1 := weightedIntegrable hz hg a
  have h2 := weightedIntegrable hz hg2 a
  have h0 := poissonIntegrable hz a
  have hpos : 0 ≤ ∫ s, poisson z (s - a) * (g s - m) ^ 2 :=
    integral_nonneg fun s => mul_nonneg (poissonNonneg hz _) (sq_nonneg _)
  have hexp : ∫ s, poisson z (s - a) * (g s - m) ^ 2 =
      (∫ s, poisson z (s - a) * g s ^ 2) - 2 * m * (∫ s, poisson z (s - a) * g s) + m ^ 2 * (2 * π) := by
    rw [← massAt hz a, ← integral_const_mul, ← integral_const_mul, ← integral_sub h2 (h1.const_mul _),
      ← integral_add (h2.sub' (h1.const_mul _)) (h0.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun s => by ring)
  have hI : ∫ s, poisson z (s - a) * g s = 2 * π * m := by
    rw [hm]
    field_simp
  rw [hexp, hI] at hpos
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  linarith

theorem poisson_symm (z : ℝ) (s a : Plane) : poisson z (a - s) = poisson z (s - a) := by
  unfold poisson
  congr 3
  simp only [Pi.sub_apply]
  ring

/-- The Poisson integral keeps the total mass. -/
theorem integral_poisson {z : ℝ} (hz : 0 < z) {g : Plane → ℝ} (hg : Integrable g) :
    Integrable (fun a => ∫ s, poisson z (s - a) * g s) ∧ ∫ a, ∫ s, poisson z (s - a) * g s = 2 * π * ∫ s, g s := by
  have hp : Integrable (poisson z) := by simpa using poissonIntegrable hz 0
  have hc : (fun a => ∫ s, poisson z (s - a) * g s) =
      convolution g (poisson z) (ContinuousLinearMap.mul ℝ ℝ) volume := by
    funext a
    unfold convolution
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [ContinuousLinearMap.mul_apply', poisson_symm z s a]
    ring
  rw [hc]
  refine ⟨hg.integrable_convolution _ hp, ?_⟩
  rw [integral_convolution _ hg hp, mass hz, ContinuousLinearMap.mul_apply']
  ring

/-- The vertical component of the potential field on a plane is bounded in `L²` by the source. -/
theorem vertical_sq_le {S : Set Plane} (hS : MeasurableSet S) (hb : Bornology.IsBounded S) {f : Plane → ℝ}
    (hf : IntegrableOn f S) (hf2 : IntegrableOn (fun s => f s ^ 2) S) {z : ℝ} (hz : 0 < z) :
    ∫ s, potFieldOn S f (lift s z) 2 * potFieldOn S f (lift s z) 2 ≤ ∫ s in S, f s ^ 2 := by
  have hπ := Real.pi_pos
  have hg : Integrable (S.indicator f) := (integrable_indicator_iff hS).mpr hf
  have he : (fun s => S.indicator f s ^ 2) = S.indicator fun s => f s ^ 2 := by
    funext s
    by_cases hs : s ∈ S <;> simp [hs]
  have hg2 : Integrable (fun s => S.indicator f s ^ 2) := by
    rw [he]
    exact (integrable_indicator_iff hS).mpr hf2
  obtain ⟨hi, hm⟩ := integral_poisson hz hg2
  calc ∫ s, potFieldOn S f (lift s z) 2 * potFieldOn S f (lift s z) 2
      ≤ ∫ a, 1 / (2 * π) * ∫ s, poisson z (s - a) * S.indicator f s ^ 2 := by
        refine integral_mono (field_mul_integrable hS hb hf hz 2 2) (hi.const_mul _) fun a => ?_
        change potFieldOn S f (lift a z) 2 * potFieldOn S f (lift a z) 2 ≤ _
        rw [lift_eq, verticalFormula hS hf a hz, ← sq]
        exact poisson_sq_le hz hg hg2 a
    _ = ∫ s in S, f s ^ 2 := by
        rw [integral_const_mul, hm, he, integral_indicator hS]
        field_simp

end PlaneBound

/-- On every plane above the photosphere, the potential field of a source `f` in a bounded set is bounded in `L²` by `f`:
the vertical component is a Poisson integral, and the horizontal component has the same norm as the vertical one, because the
flux of vertical momentum through the plane does not depend on the height and vanishes at infinity. -/
theorem potFieldOn_plane_le {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S) (hb : Bornology.IsBounded S) {f : (Fin 2 → ℝ) → ℝ}
    (hf : MemLp f 2 (volume.restrict S)) {z : ℝ} (hz : 0 < z) :
    ∫⁻ s, ENNReal.ofReal (eucl (potFieldOn S f (lift s z)) ^ 2) ≤ 2 * ENNReal.ofReal (∫ s in S, f s ^ 2) := by
  have hfin : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hb.measure_lt_top⟩
  have hf1 : IntegrableOn f S := hf.integrable one_le_two
  have hf2 : IntegrableOn (fun s => f s ^ 2) S := hf.integrable_sq
  have hi (i : Fin 3) := PlaneBound.field_mul_integrable hS hb hf1 hz i i
  have hflux := PlaneBound.flux_eq_zero hS hb hf1 hz
  unfold PlaneBound.fluxDensity at hflux
  rw [integral_sub ((hi 2).sub' (hi 0)) (hi 1), integral_sub (hi 2) (hi 0)] at hflux
  have hv := PlaneBound.vertical_sq_le hS hb hf1 hf2 hz
  have he (s : Fin 2 → ℝ) : eucl (potFieldOn S f (lift s z)) ^ 2 =
      potFieldOn S f (lift s z) 0 * potFieldOn S f (lift s z) 0 + potFieldOn S f (lift s z) 1 * potFieldOn S f (lift s z) 1 +
        potFieldOn S f (lift s z) 2 * potFieldOn S f (lift s z) 2 := by
    rw [PlaneBound.eucl_sq]
    ring
  simp only [he]
  rw [← ofReal_integral_eq_lintegral_ofReal (((hi 0).fun_add (hi 1)).fun_add (hi 2)) (Eventually.of_forall fun s =>
      add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)),
    integral_add ((hi 0).fun_add (hi 1)) (hi 2), integral_add (hi 0) (hi 1),
    show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end SolarMHSVirial

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs
public import SolarMHSVirial.Main.PlaneBound
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.ContinuousMapDense

public section

/-!
# Boundary values of the potential field of a cutout
-/

namespace SolarMHSVirial

open Matrix Real MeasureTheory Set Filter Topology

namespace Trace

open PotentialField

/-! ## The kernel over a point of the plane -/

theorem lift_sub_photo (s t : Plane) (z : ℝ) : lift s z - photo t = lift (s - t) z := by
  ext i
  fin_cases i <;> simp [lift, photo]

theorem eucl_lift (v : Plane) (z : ℝ) : eucl (lift v z) = radius v z := by
  unfold eucl radius
  congr 1
  simp [lift, dotProduct, Fin.sum_univ_three]
  ring

theorem norm_le_eucl_lift (v : Plane) (z : ℝ) : ‖v‖ ≤ eucl (lift v z) :=
  (planeBound v z).trans_eq (eucl_lift v z).symm

theorem eucl_lift_pos {v : Plane} (hv : v ≠ 0) (z : ℝ) : 0 < eucl (lift v z) :=
  (norm_pos_iff.mpr hv).trans_le (norm_le_eucl_lift v z)

theorem kernel_lift_two (v : Plane) (z : ℝ) : kernel (lift v z) 2 = poisson z v := by
  rw [kernel, eucl_lift]
  simp only [Pi.smul_apply, smul_eq_mul, lift, poisson, radius]
  rw [div_eq_inv_mul]
  rfl

theorem kernel_diff_near {v : Plane} (hv : v ≠ 0) (z : ℝ) :
    ‖kernel (lift v z) - kernel (lift v 0)‖ ≤ 2 / ‖v‖ ^ 2 := by
  have h (t : ℝ) : ‖kernel (lift v t)‖ ≤ 1 / ‖v‖ ^ 2 :=
    (kernelBound (eucl_lift_pos hv t)).trans (one_div_le_one_div_of_le
      (pow_pos (norm_pos_iff.mpr hv) 2) (pow_le_pow_left₀ (norm_nonneg _) (norm_le_eucl_lift v t) 2))
  refine (norm_sub_le _ _).trans ((add_le_add (h z) (h 0)).trans_eq ?_)
  ring

theorem kernel_diff_far {v : Plane} (hv : v ≠ 0) {z : ℝ} (hz : 0 ≤ z) :
    ‖kernel (lift v z) - kernel (lift v 0)‖ ≤ 10 * z / ‖v‖ ^ 3 := by
  let L : Set Vec3 := {r | r 0 = v 0 ∧ r 1 = v 1}
  have hL : Convex ℝ L := by
    rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ a b _ _ hab
    constructor
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx0, hy0]
      rw [← add_mul, hab, one_mul]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx1, hy1]
      rw [← add_mul, hab, one_mul]
  have hform {r : Vec3} (hr : r ∈ L) : r = lift v (r 2) := by
    ext i
    fin_cases i
    · exact hr.1
    · exact hr.2
    · rfl
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hmem (t : ℝ) : lift v t ∈ L := ⟨rfl, rfl⟩
  have h := hL.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := kernel) (f' := jac)
    (C := 10 / ‖v‖ ^ 3) (x := lift v 0) (y := lift v z)
    (fun r hr => by
      have hr' : 0 < eucl r := by rw [hform hr]; exact eucl_lift_pos hv _
      exact (kernelDerivative hr').hasFDerivWithinAt)
    (fun r hr => by
      have hr' : ‖v‖ ≤ eucl r := by rw [hform hr]; exact norm_le_eucl_lift v _
      exact (jacBound (hpos.trans_le hr')).trans (div_le_div_of_nonneg_left (by norm_num)
        (by positivity) (pow_le_pow_left₀ hpos.le hr' 3)))
    (hmem 0) (hmem z)
  have hd : ‖lift v z - lift v 0‖ ≤ z := by
    apply (pi_norm_le_iff_of_nonneg hz).mpr
    intro i
    fin_cases i <;> simp [lift, hz, abs_of_nonneg hz]
  refine h.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_)
  ring

theorem continuous_lift (z : ℝ) : Continuous fun v : Plane => lift v z := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [lift] <;> fun_prop

theorem measurable_kernel : Measurable kernel := by
  have h : Measurable eucl := euclContinuous.measurable
  exact (h.pow_const 3).inv.smul measurable_id

theorem measurable_kernel_lift (z : ℝ) : Measurable fun v : Plane => kernel (lift v z) :=
  measurable_kernel.comp (continuous_lift z).measurable

theorem kernel_lift_bound {z : ℝ} (hz : 0 < z) (v : Plane) : ‖kernel (lift v z)‖ ≤ 1 / z ^ 2 := by
  have h : z ≤ eucl (lift v z) := by rw [eucl_lift]; exact heightBound v z
  exact (kernelBound (hz.trans_le h)).trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ hz.le h 2))

theorem integrable_smul_kernel {g : Plane → ℝ} (hg : Integrable g) {z : ℝ} (hz : 0 < z) :
    Integrable fun v => g v • kernel (lift v z) := by
  apply (hg.abs.mul_const (1 / z ^ 2)).mono'
    (hg.aestronglyMeasurable.smul (measurable_kernel_lift z).aestronglyMeasurable)
  filter_upwards with v
  change ‖g v • kernel (lift v z)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (kernel_lift_bound hz v) (abs_nonneg _)

/-- The potential field over the point `s`, with the source shifted to the point `s`. -/
theorem potFieldOn_lift (f : Plane → ℝ) (s : Plane) (z : ℝ) :
    potFieldOn univ f (lift s z) = (1 / (2 * π)) • ∫ v, f (s - v) • kernel (lift v z) := by
  rw [potential_eq]
  beta_reduce
  rw [setIntegral_univ,
    ← integral_sub_left_eq_self (fun t => f t • kernel (lift s z - photo t)) volume s]
  simp only [lift_sub_photo, sub_sub_cancel]

/-! ## Majorants -/

/-- The majorant of the difference between the kernels at the heights `z` and `0`, multiplied with the variation of the
source. -/
noncomputable def major (K M : ℝ) (y : ℝ) : ℝ := if y ≤ 1 then 2 * K / y else 10 * M / y ^ 3

theorem integrable_major (K M : ℝ) : Integrable fun v : Plane => major K M ‖v‖ := by
  rw [integrable_fun_norm_addHaar volume (f := major K M)]
  have hd : Module.finrank ℝ Plane - 1 = 1 := by simp [Plane]
  rw [hd, ← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := 2 * K) measure_Ioc_lt_top.ne).congr_fun ?_ measurableSet_Ioc
    intro y hy
    have : y ≠ 0 := hy.1.ne'
    simp only [major, ite_eq_left hy.2, pow_one, smul_eq_mul]
    field_simp
  · have h : IntegrableOn (fun y : ℝ => 10 * M * y ^ (-2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul (10 * M)
    refine h.congr_fun ?_ measurableSet_Ioi
    intro y hy
    have hy1 : 1 < y := hy
    have hy0 : 0 < y := one_pos.trans hy1
    simp only [major, ite_eq_right (not_le.mpr hy1), pow_one, smul_eq_mul]
    rw [Real.rpow_neg hy0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp

/-- A bound for the variation of the source. -/
noncomputable def amp (K M : ℝ) (v : Plane) : ℝ := if ‖v‖ ≤ 1 then K * ‖v‖ else M

theorem amp_nonneg {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (v : Plane) : 0 ≤ amp K M v := by
  unfold amp
  split_ifs
  · positivity
  · exact hM

theorem measurable_amp (K M : ℝ) : Measurable (amp K M) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) (measurable_norm.const_mul K)
    measurable_const

theorem amp_mul_le {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) {v : Plane} (hv : v ≠ 0) {z : ℝ} (hz : 0 ≤ z)
    (hz1 : z ≤ 1) : amp K M v * ‖kernel (lift v z) - kernel (lift v 0)‖ ≤ major K M ‖v‖ := by
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  unfold amp major
  split_ifs with h
  · refine (mul_le_mul_of_nonneg_left (kernel_diff_near hv z) (by positivity)).trans_eq ?_
    field_simp
  · refine (mul_le_mul_of_nonneg_left (kernel_diff_far hv hz) hM).trans ?_
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith

/-- The uniform error between the heights `z` and `0`. -/
noncomputable def err (K M z : ℝ) : ℝ :=
  ∫ v : Plane, amp K M v * ‖kernel (lift v z) - kernel (lift v 0)‖

theorem integrable_amp_mul {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    Integrable fun v : Plane => amp K M v * ‖kernel (lift v z) - kernel (lift v 0)‖ := by
  apply (integrable_major K M).mono'
    ((measurable_amp K M).mul ((measurable_kernel_lift z).sub (measurable_kernel_lift 0)).norm).aestronglyMeasurable
  filter_upwards [Measure.ae_ne volume (0 : Plane)] with v hv
  change ‖amp K M v * ‖kernel (lift v z) - kernel (lift v 0)‖‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (amp_nonneg hK hM v) (norm_nonneg _))]
  exact amp_mul_le hK hM hv hz hz1

theorem tendsto_err {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) : Tendsto (err K M) (𝓝[>] 0) (𝓝 0) := by
  have hz1 : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z ∧ z < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with z hz using hz
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure Plane)) (l := 𝓝[>] (0 : ℝ))
    (F := fun z v => amp K M v * ‖kernel (lift v z) - kernel (lift v 0)‖) (f := fun _ => 0)
    (fun v => major K M ‖v‖) ?_ ?_ (integrable_major K M) ?_
  · rw [integral_zero] at h
    exact h
  · filter_upwards [hz1] with z hz using (integrable_amp_mul hK hM hz.1.le hz.2.le).aestronglyMeasurable
  · filter_upwards [hz1] with z hz
    filter_upwards [Measure.ae_ne volume (0 : Plane)] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (amp_nonneg hK hM v) (norm_nonneg _))]
    exact amp_mul_le hK hM hv hz.1.le hz.2.le
  · filter_upwards [Measure.ae_ne volume (0 : Plane)] with v hv
    have hb : Tendsto (fun z : ℝ => amp K M v * (10 * z / ‖v‖ ^ 3)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun z : ℝ => amp K M v * (10 * z / ‖v‖ ^ 3) := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    refine squeeze_zero' ?_ ?_ hb
    · filter_upwards with z using mul_nonneg (amp_nonneg hK hM v) (norm_nonneg _)
    · filter_upwards [hz1] with z hz
      exact mul_le_mul_of_nonneg_left (kernel_diff_far hv hz.1.le) (amp_nonneg hK hM v)

/-! ## The boundary values for a Lipschitz continuous source -/

/-- The source around `s`, with its value at `s` subtracted in the unit ball. -/
noncomputable def osc (f : Plane → ℝ) (s v : Plane) : ℝ :=
  f (s - v) - (Metric.closedBall (0 : Plane) 1).indicator (fun _ => f s) v

theorem abs_osc_le {f : Plane → ℝ} {K : NNReal} (hf : LipschitzWith K f) {M : ℝ} (hM : ∀ t, |f t| ≤ M)
    (s v : Plane) : |osc f s v| ≤ amp K M v := by
  unfold osc amp
  by_cases h : ‖v‖ ≤ 1
  · rw [Set.indicator_of_mem (by simpa using h), ite_eq_left h]
    have := hf.dist_le_mul (s - v) s
    rwa [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg] at this
  · rw [Set.indicator_of_notMem (by simpa using h), ite_eq_right h, sub_zero]
    exact hM _

theorem integrable_indicator_ball (c : ℝ) :
    Integrable ((Metric.closedBall (0 : Plane) 1).indicator fun _ => c) :=
  (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)

theorem integrable_osc {f : Plane → ℝ} (hf : Integrable f) (s : Plane) : Integrable (osc f s) :=
  (hf.comp_sub_left s).sub (integrable_indicator_ball _)

/-- The boundary values: a singular integral, and the source as the vertical component. -/
noncomputable def limitField (f : Plane → ℝ) (s : Plane) : Vec3 :=
  (1 / (2 * π)) • (∫ v, osc f s v • kernel (lift v 0)) + f s • zhat

theorem integrable_osc_diff {f : Plane → ℝ} {K : NNReal} (hf : LipschitzWith K f) (hi : Integrable f) {M : ℝ}
    (hM : ∀ t, |f t| ≤ M) (s : Plane) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    Integrable fun v => osc f s v • (kernel (lift v z) - kernel (lift v 0)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  apply (integrable_amp_mul K.coe_nonneg hM0 hz.le hz1).mono'
    ((integrable_osc hi s).aestronglyMeasurable.smul
      ((measurable_kernel_lift z).sub (measurable_kernel_lift 0)).aestronglyMeasurable)
  filter_upwards with v
  change ‖osc f s v • (kernel (lift v z) - kernel (lift v 0))‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_osc_le hf hM s v) (norm_nonneg _)

theorem integrable_osc_zero {f : Plane → ℝ} {K : NNReal} (hf : LipschitzWith K f) (hi : Integrable f) {M : ℝ}
    (hM : ∀ t, |f t| ≤ M) (s : Plane) : Integrable fun v => osc f s v • kernel (lift v 0) := by
  refine ((integrable_smul_kernel (integrable_osc hi s) one_pos).sub
    (integrable_osc_diff hf hi hM s one_pos le_rfl)).congr ?_
  filter_upwards with v
  simp only [Pi.sub_apply]
  rw [← smul_sub, sub_sub_cancel]

theorem limitField_two {f : Plane → ℝ} {K : NNReal} (hf : LipschitzWith K f) (hi : Integrable f) {M : ℝ}
    (hM : ∀ t, |f t| ≤ M) (s : Plane) : limitField f s 2 = f s := by
  have h := (ContinuousLinearMap.proj 2 : Vec3 →L[ℝ] ℝ).integral_comp_comm (integrable_osc_zero hf hi hM s)
  have h0 : (∫ v, osc f s v • kernel (lift v 0)) 2 = 0 := by
    change (ContinuousLinearMap.proj 2 : Vec3 →L[ℝ] ℝ) (∫ v, osc f s v • kernel (lift v 0)) = 0
    rw [← h]
    apply integral_eq_zero_of_ae
    filter_upwards with v
    change osc f s v * kernel (lift v 0) 2 = 0
    rw [kernel_lift_two]
    simp [poisson]
  simp [limitField, h0, zhat]

theorem kernel_lift_neg (v : Plane) (z : ℝ) {i : Fin 3} (hi : i ≠ 2) :
    kernel (lift (-v) z) i = -kernel (lift v z) i := by
  have he : eucl (lift (-v) z) = eucl (lift v z) := by simp [eucl_lift, radius]
  simp only [kernel, he, Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · simp [lift]
  · simp [lift]
  · exact absurd rfl hi

theorem integral_ball_kernel {z : ℝ} (hz : 0 < z) :
    ∫ v in Metric.closedBall (0 : Plane) 1, kernel (lift v z) =
      (∫ v in Metric.closedBall (0 : Plane) 1, poisson z v) • zhat := by
  have hm : MeasurableSet (Metric.closedBall (0 : Plane) 1) := Metric.isClosed_closedBall.measurableSet
  have hint : IntegrableOn (fun v => kernel (lift v z)) (Metric.closedBall (0 : Plane) 1) := by
    refine Measure.integrableOn_of_bounded (M := 1 / z ^ 2) (isCompact_closedBall _ _).measure_lt_top.ne
      (measurable_kernel_lift z).aestronglyMeasurable ?_
    filter_upwards with v using kernel_lift_bound hz v
  ext i
  have h := (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ).integral_comp_comm hint
  change (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ) _ = _
  rw [← h]
  by_cases hi : i = 2
  · subst hi
    simp only [ContinuousLinearMap.proj_apply, kernel_lift_two, Pi.smul_apply, smul_eq_mul]
    simp [zhat]
  · have hz0 : zhat i = 0 := by
      fin_cases i
      · rfl
      · rfl
      · exact absurd rfl hi
    rw [Pi.smul_apply, hz0, smul_zero]
    simp only [ContinuousLinearMap.proj_apply]
    rw [← integral_indicator hm]
    have ho := integral_neg_eq_self ((Metric.closedBall (0 : Plane) 1).indicator fun v => kernel (lift v z) i) volume
    have he : (fun v : Plane => (Metric.closedBall (0 : Plane) 1).indicator (fun v => kernel (lift v z) i) (-v)) =
        fun v => -(Metric.closedBall (0 : Plane) 1).indicator (fun v => kernel (lift v z) i) v := by
      ext v
      by_cases hv : v ∈ Metric.closedBall (0 : Plane) 1
      · have hv' : -v ∈ Metric.closedBall (0 : Plane) 1 := by simpa using hv
        rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv', kernel_lift_neg v z hi]
      · have hv' : -v ∉ Metric.closedBall (0 : Plane) 1 := by simpa using hv
        rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv', neg_zero]
    rw [he, integral_neg] at ho
    linarith

theorem ball_mass {z : ℝ} (hz : 0 < z) :
    |1 / (2 * π) * (∫ v in Metric.closedBall (0 : Plane) 1, poisson z v) - 1| ≤ 8 * z := by
  have hm : MeasurableSet (Metric.closedBall (0 : Plane) 1) := Metric.isClosed_closedBall.measurableSet
  have hi {t : ℝ} (ht : 0 < t) : Integrable (poisson t) := by simpa using poissonIntegrable ht 0
  have hs := integral_add_compl hm (hi hz)
  rw [mass hz] at hs
  have h0 : 0 ≤ ∫ v in (Metric.closedBall (0 : Plane) 1)ᶜ, poisson z v :=
    integral_nonneg fun v => poissonNonneg hz v
  have h1 : ∫ v in (Metric.closedBall (0 : Plane) 1)ᶜ, poisson z v ≤ z * (8 * (2 * π)) := by
    calc
      _ ≤ ∫ v in (Metric.closedBall (0 : Plane) 1)ᶜ, z * (8 * poisson 1 v) := by
        refine setIntegral_mono_on (hi hz).integrableOn
          (((hi one_pos).const_mul 8).const_mul z).integrableOn hm.compl fun v hv => ?_
        have hv' : 1 ≤ ‖v‖ := by
          have : ¬ ‖v‖ ≤ 1 := by simpa using hv
          exact (not_le.mp this).le
        refine (poissonBound hz one_pos hv').2.trans_eq ?_
        norm_num
      _ ≤ ∫ v, z * (8 * poisson 1 v) := by
        refine setIntegral_le_integral (((hi one_pos).const_mul 8).const_mul z) ?_
        filter_upwards with v
        have := poissonNonneg one_pos v
        change 0 ≤ z * (8 * poisson 1 v)
        positivity
      _ = _ := by rw [integral_const_mul, integral_const_mul, mass one_pos]
  have hπ := Real.pi_pos
  have he : 1 / (2 * π) * (∫ v in Metric.closedBall (0 : Plane) 1, poisson z v) - 1 =
      -(1 / (2 * π) * ∫ v in (Metric.closedBall (0 : Plane) 1)ᶜ, poisson z v) := by
    rw [← sub_eq_iff_eq_add.mpr hs.symm]
    field_simp
    ring
  rw [he, abs_neg, abs_of_nonneg (by positivity)]
  calc
    _ ≤ 1 / (2 * π) * (z * (8 * (2 * π))) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by field_simp

theorem potFieldOn_sub_limitField {f : Plane → ℝ} {K : NNReal} (hf : LipschitzWith K f) (hi : Integrable f) {M : ℝ}
    (hM : ∀ t, |f t| ≤ M) (s : Plane) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    ‖potFieldOn univ f (lift s z) - limitField f s‖ ≤ 1 / (2 * π) * err K M z + M * (8 * z) := by
  have hm : MeasurableSet (Metric.closedBall (0 : Plane) 1) := Metric.isClosed_closedBall.measurableSet
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hsplit : ∫ v, f (s - v) • kernel (lift v z) =
      (∫ v, osc f s v • kernel (lift v z)) +
        f s • ((∫ v in Metric.closedBall (0 : Plane) 1, poisson z v) • zhat) := by
    rw [← integral_ball_kernel hz, ← integral_smul, ← integral_indicator hm,
      ← integral_add (integrable_smul_kernel (integrable_osc hi s) hz)]
    · apply integral_congr_ae
      filter_upwards with v
      unfold osc
      by_cases hv : v ∈ Metric.closedBall (0 : Plane) 1
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, ← add_smul, sub_add_cancel]
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, sub_zero, add_zero]
    · refine (integrable_smul_kernel (integrable_indicator_ball (f s)) hz).congr ?_
      filter_upwards with v
      by_cases hv : v ∈ Metric.closedBall (0 : Plane) 1
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv]
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, zero_smul]
  have hdiff : (∫ v, osc f s v • kernel (lift v z)) - ∫ v, osc f s v • kernel (lift v 0) =
      ∫ v, osc f s v • (kernel (lift v z) - kernel (lift v 0)) := by
    rw [← integral_sub (integrable_smul_kernel (integrable_osc hi s) hz) (integrable_osc_zero hf hi hM s)]
    simp only [smul_sub]
  have hbound : ‖∫ v, osc f s v • (kernel (lift v z) - kernel (lift v 0))‖ ≤ err K M z := by
    refine norm_integral_le_of_norm_le (integrable_amp_mul K.coe_nonneg hM0 hz.le hz1) ?_
    filter_upwards with v
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_osc_le hf hM s v) (norm_nonneg _)
  have hzhat : ‖zhat‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    fin_cases i <;> simp [zhat]
  have he : potFieldOn univ f (lift s z) - limitField f s =
      (1 / (2 * π)) • (∫ v, osc f s v • (kernel (lift v z) - kernel (lift v 0))) +
        (f s * (1 / (2 * π) * (∫ v in Metric.closedBall (0 : Plane) 1, poisson z v) - 1)) • zhat := by
    rw [potFieldOn_lift, hsplit, limitField, ← hdiff]
    module
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hbound (by positivity)
  · rw [norm_smul, Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ M * (8 * z) * 1 := mul_le_mul (mul_le_mul (hM s) (ball_mass hz) (abs_nonneg _) hM0) hzhat
        (norm_nonneg _) (by positivity)
      _ = _ := mul_one _

/-! ## The potential field on planes -/

theorem potFieldOn_continuousAt {U : Set Plane} {f : Plane → ℝ} (hf : IntegrableOn f U) {r : Vec3} (hr : 0 < r 2) :
    ContinuousAt (potFieldOn U f) r :=
  (potentialDerivative hf hr).continuousAt

theorem potFieldOn_lift_continuous {U : Set Plane} {f : Plane → ℝ} (hf : IntegrableOn f U) {z : ℝ} (hz : 0 < z) :
    Continuous fun s => potFieldOn U f (lift s z) :=
  continuous_iff_continuousAt.mpr fun s =>
    (potFieldOn_continuousAt hf (show 0 < (lift s z) 2 from hz)).comp (f := fun s => lift s z)
      (continuous_lift z).continuousAt

end Trace

/-- For a Lipschitz continuous source with compact support the potential field converges uniformly at the photosphere, and
the limit of its vertical component is the source. -/
theorem potFieldOn_uniform {f : (Fin 2 → ℝ) → ℝ} {K : NNReal} (hf : LipschitzWith K f) (hs : HasCompactSupport f) :
    ∃ F : (Fin 2 → ℝ) → Vec3, Continuous F ∧ (∀ s, F s 2 = f s) ∧
      TendstoUniformly (fun z s => potFieldOn univ f (lift s z)) F (𝓝[>] 0) := by
  have hi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hs
  obtain ⟨M, hM⟩ := hf.continuous.bounded_above_of_compact_support hs
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hlim : TendstoUniformly (fun z s => potFieldOn univ f (lift s z)) (Trace.limitField f) (𝓝[>] 0) := by
    have hb : Tendsto (fun z => 1 / (2 * π) * Trace.err K M z + M * (8 * z)) (𝓝[>] 0) (𝓝 0) := by
      have h1 := (Trace.tendsto_err K.coe_nonneg hM0).const_mul (1 / (2 * π))
      have h2 : Tendsto (fun z : ℝ => M * (8 * z)) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous fun z : ℝ => M * (8 * z) := by fun_prop
        simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h1.add h2
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hb.eventually (gt_mem_nhds hε), Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with z hz hz1 s
    rw [dist_comm, dist_eq_norm]
    exact (Trace.potFieldOn_sub_limitField hf hi hM s hz1.1 hz1.2.le).trans_lt hz
  refine ⟨Trace.limitField f, hlim.continuous ?_, Trace.limitField_two hf hi hM, hlim⟩
  refine Eventually.frequently ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact Trace.potFieldOn_lift_continuous hi.integrableOn hz

namespace Trace

open PotentialField

/-! ## Square integrals and the `L²` seminorm -/

theorem eucl_sq_le (v : Vec3) : eucl v ^ 2 ≤ 3 * ‖v‖ ^ 2 := by
  have h (i : Fin 3) : v i * v i ≤ ‖v‖ ^ 2 := by
    have := norm_le_pi_norm v i
    rw [Real.norm_eq_abs] at this
    calc
      v i * v i = |v i| ^ 2 := by rw [sq_abs, sq]
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) this 2
  rw [sqEucl, dotProduct, Fin.sum_univ_three]
  linarith [h 0, h 1, h 2]

theorem enorm_sq_le (v : Vec3) : ‖v‖ₑ ^ 2 ≤ ENNReal.ofReal (eucl v ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (normBound v) 2)

theorem ofReal_eucl_sq_le (v : Vec3) : ENNReal.ofReal (eucl v ^ 2) ≤ 3 * ‖v‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_ofNat 3,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (eucl_sq_le v)

theorem eLpNorm_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α} {F : α → E}
    (hF : AEStronglyMeasurable F μ) : eLpNorm F 2 μ ^ 2 = ∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hF
  simpa using h

theorem lintegral_sq_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α} (F : α → E) :
    ∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ ≤ eLpNorm F 2 μ ^ 2 := by
  by_cases hF : AEStronglyMeasurable F μ
  · exact (eLpNorm_sq hF).ge
  · simp [eLpNorm_of_not_aestronglyMeasurable hF]

theorem lintegral_eucl_le {α : Type*} [MeasurableSpace α] {μ : Measure α} (F : α → Vec3) :
    ∫⁻ x, ENNReal.ofReal (eucl (F x) ^ 2) ∂μ ≤ 3 * eLpNorm F 2 μ ^ 2 := by
  calc
    _ ≤ ∫⁻ x, 3 * ‖F x‖ₑ ^ 2 ∂μ := lintegral_mono fun x => ofReal_eucl_sq_le (F x)
    _ = 3 * ∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ := lintegral_const_mul' _ _ (by norm_num)
    _ ≤ _ := by gcongr; exact lintegral_sq_le F

theorem eLpNorm_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → Vec3}
    (hF : AEStronglyMeasurable F μ) : eLpNorm F 2 μ ^ 2 ≤ ∫⁻ x, ENNReal.ofReal (eucl (F x) ^ 2) ∂μ := by
  rw [eLpNorm_sq hF]
  exact lintegral_mono fun x => enorm_sq_le (F x)

/-- A field has `L²` boundary values if its distance to them tends to zero in the `L²` seminorm. -/
theorem hasTrace_of_eLpNorm {S : Set Plane} {F : Vec3 → Vec3} {F₀ : Plane → Vec3}
    (hF₀ : AEStronglyMeasurable F₀ (volume.restrict S))
    (h : Tendsto (fun z => eLpNorm (fun s => F (lift s z) - F₀ s) 2 (volume.restrict S)) toPhotosphere (𝓝 0)) :
    HasTrace S F F₀ := by
  refine ⟨hF₀, ?_⟩
  have h2 : Tendsto (fun z => 3 * eLpNorm (fun s => F (lift s z) - F₀ s) 2 (volume.restrict S) ^ 2) toPhotosphere
      (𝓝 0) := by
    have h3 := ENNReal.Tendsto.const_mul (a := 3) (ENNReal.Tendsto.pow (n := 2) h) (Or.inr (by norm_num))
    simpa using h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun z => lintegral_eucl_le _

/-- The distance to the boundary values tends to zero in the `L²` seminorm. -/
theorem eLpNorm_of_hasTrace {S : Set Plane} {F : Vec3 → Vec3} {F₀ : Plane → Vec3} (h : HasTrace S F F₀)
    (hF : ∀ᶠ z in toPhotosphere, AEStronglyMeasurable (fun s => F (lift s z)) (volume.restrict S)) :
    Tendsto (fun z => eLpNorm (fun s => F (lift s z) - F₀ s) 2 (volume.restrict S)) toPhotosphere (𝓝 0) := by
  have h1 : Tendsto (fun z => (∫⁻ s in S, ENNReal.ofReal (eucl (F (lift s z) - F₀ s) ^ 2)) ^ (1 / 2 : ℝ))
      toPhotosphere (𝓝 0) := by
    have h2 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
    exact h2.comp h.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hF] with z hz
  have hm : AEStronglyMeasurable (fun s => F (lift s z) - F₀ s) (volume.restrict S) := hz.sub h.1
  have h3 := ENNReal.rpow_le_rpow (eLpNorm_sq_le hm) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one] at h3
  exact h3

instance toPhotosphere_neBot : toPhotosphere.NeBot := by
  unfold toPhotosphere
  rw [Filter.inf_neBot_iff]
  intro U hU V hV
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  have hu0 : (0 : ℝ) < u := hu
  by_contra hne
  have hVU : V ⊆ (Ioo 0 u)ᶜ := fun x hx hxu => hne ⟨x, hsub hxu, hx⟩
  have h0 : volume (Ioo 0 u) = 0 := by
    have := mem_ae_iff.mp (mem_of_superset hV hVU)
    rwa [compl_compl] at this
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
  linarith

/-! ## The potential field of a square-integrable source -/

theorem potFieldOn_eq_univ {S : Set Plane} {f : Plane → ℝ} (h : ∀ s, s ∉ S → f s = 0) :
    potFieldOn S f = potFieldOn univ f := by
  funext r
  unfold potFieldOn
  rw [setIntegral_univ, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro s hs
  rw [h s hs, zero_div, zero_smul]

theorem integrable_of_bounded {S : Set Plane} (hb : Bornology.IsBounded S) {f : Plane → ℝ} (hf : MemLp f 2 volume)
    (h : ∀ s, s ∉ S → f s = 0) : Integrable f := by
  have hfin : volume (closure S) < ⊤ := (Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure).measure_lt_top
  have : IsFiniteMeasure (volume.restrict (closure S)) := ⟨by simpa using hfin⟩
  have h1 : IntegrableOn f (closure S) := (hf.restrict (closure S)).integrable (by norm_num)
  exact (integrableOn_iff_integrable_of_support_subset fun s hs => by
    by_contra hn
    exact hs (h s fun hS => hn (subset_closure hS))).mp h1

theorem eLpNorm_potFieldOn_le {S : Set Plane} (hb : Bornology.IsBounded S) {f : Plane → ℝ} (hf : MemLp f 2 volume)
    (h : ∀ s, s ∉ S → f s = 0) {z : ℝ} (hz : 0 < z) :
    eLpNorm (fun s => potFieldOn univ f (lift s z)) 2 volume ≤ 2 * eLpNorm f 2 volume := by
  have h' : ∀ s, s ∉ closure S → f s = 0 := fun s hs => h s fun hS => hs (subset_closure hS)
  have hi := integrable_of_bounded hb hf h
  have h1 := potFieldOn_plane_le (isClosed_closure (s := S)).measurableSet hb.closure (hf.restrict (closure S)) hz
  rw [potFieldOn_eq_univ h'] at h1
  have h2 : ENNReal.ofReal (∫ s in closure S, f s ^ 2) ≤ eLpNorm f 2 volume ^ 2 := by
    rw [ofReal_integral_eq_lintegral_ofReal (hf.restrict (closure S)).integrable_sq
      (Eventually.of_forall fun s => sq_nonneg (f s)), eLpNorm_sq hf.aestronglyMeasurable]
    refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun s => ?_)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  refine (ENNReal.pow_right_strictMono two_ne_zero).le_iff_le.mp ?_
  calc
    _ ≤ _ := eLpNorm_sq_le (potFieldOn_lift_continuous hi.integrableOn hz).aestronglyMeasurable
    _ ≤ _ := h1
    _ ≤ 2 * eLpNorm f 2 volume ^ 2 := by gcongr
    _ ≤ 4 * eLpNorm f 2 volume ^ 2 := by gcongr; norm_num
    _ = _ := by rw [mul_pow]; norm_num

theorem potFieldOn_sub {f g : Plane → ℝ} (hf : Integrable f) (hg : Integrable g) {r : Vec3} (hr : 0 < r 2) :
    potFieldOn univ (fun s => f s - g s) r = potFieldOn univ f r - potFieldOn univ g r := by
  simp only [potential_eq]
  rw [← smul_sub, ← integral_sub (kernelIntegrable hf.integrableOn hr) (kernelIntegrable hg.integrableOn hr)]
  simp only [sub_smul]

/-- Lipschitz continuous functions with compact support are dense in `L²`. -/
theorem exists_lipschitz_approx {f : Plane → ℝ} (hf : MemLp f 2 volume) {ε : ENNReal} (hε : ε ≠ 0) :
    ∃ (g : Plane → ℝ) (K : NNReal), LipschitzWith K g ∧ HasCompactSupport g ∧
      eLpNorm (fun s => f s - g s) 2 volume ≤ ε := by
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  obtain ⟨g₀, hg₀s, hg₀, hg₀c, -⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε2
  obtain ⟨R, hR⟩ := hg₀s.isBounded.subset_closedBall (0 : Plane)
  let B := Metric.closedBall (0 : Plane) (R + 1)
  have hBfin : volume B ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hBpow : volume B ^ (1 / (2 : ENNReal).toReal) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hBfin
  obtain ⟨η, hη, hηlt⟩ := ENNReal.exists_nnreal_pos_mul_lt hBpow hε2
  obtain ⟨δ, hδ, hgδ⟩ := Metric.uniformContinuous_iff.mp (hg₀s.uniformContinuous_of_continuous hg₀c) η hη
  obtain ⟨g, hg, hgg⟩ := hg₀c.exists_contDiff_dist_le_of_forall_mem_ball_dist_le (lt_min one_pos hδ)
  have hzero₀ : ∀ s, s ∉ Metric.closedBall (0 : Plane) R → g₀ s = 0 := fun s hs =>
    image_eq_zero_of_notMem_tsupport fun h => hs (hR h)
  have hzero : ∀ s, s ∉ B → g s = 0 := by
    intro s hs
    have hsR : R + 1 < ‖s‖ := by simpa [B] using hs
    have hs0 : g₀ s = 0 := hzero₀ s (by simp; linarith)
    have := hgg s 0 fun x hx => by
      have hx1 : dist x s < 1 := (Metric.mem_ball.mp hx).trans_le (min_le_left _ _)
      have hxR : R < ‖x‖ := by
        rw [dist_comm, dist_eq_norm] at hx1
        linarith [norm_sub_norm_le s x]
      rw [hs0, hzero₀ x (by simpa using hxR), dist_self]
    rw [hs0, dist_zero_right] at this
    exact norm_le_zero_iff.mp this
  have hgs : HasCompactSupport g := HasCompactSupport.intro (isCompact_closedBall _ _) hzero
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgs hg (by simp)
  refine ⟨g, K, hK, hgs, ?_⟩
  have h2 : eLpNorm (g₀ - g) 2 volume ≤ ε / 2 := by
    refine (eLpNorm_sub_le_of_dist_bdd volume (by norm_num) Metric.isClosed_closedBall.nullMeasurableSet (s := B)
      η.coe_nonneg (hg₀c.sub hg.continuous).aestronglyMeasurable (fun s => ?_) ?_ ?_).trans ?_
    · rw [dist_comm]
      exact hgg s η fun x hx => (hgδ ((Metric.mem_ball.mp hx).trans_le (min_le_right _ _))).le
    · intro s hs
      by_contra hn
      exact hs (hzero₀ s fun h => hn (Metric.closedBall_subset_closedBall (by linarith) h))
    · intro s hs
      by_contra hn
      exact hs (hzero s hn)
    · rw [ENNReal.ofReal_coe_nnreal]
      exact hηlt.le
  have he : (fun s => f s - g s) = (f - g₀) + (g₀ - g) := by
    ext s
    simp
  rw [he]
  calc
    _ ≤ _ := eLpNorm_add_le (by norm_num)
    _ ≤ ε / 2 + ε / 2 := add_le_add hg₀ h2
    _ = ε := ENNReal.add_halves ε

/-- Near the photosphere the potential field is close to a continuous field, whose vertical component is close to the
source. -/
theorem exists_approx {S : Set Plane} (hb : Bornology.IsBounded S) {f : Plane → ℝ} (hf : MemLp f 2 volume)
    (h : ∀ s, s ∉ S → f s = 0) {T : Set Plane} (hT : volume T ≠ ⊤) {ε : ENNReal} (hε : ε ≠ 0) :
    ∃ G : Plane → Vec3, Continuous G ∧ eLpNorm (fun s => G s 2 - f s) 2 (volume.restrict T) ≤ ε ∧
      ∀ᶠ z in 𝓝[>] 0, eLpNorm (fun s => potFieldOn univ f (lift s z) - G s) 2 (volume.restrict T) ≤ ε := by
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  have hε4 : ε / 2 / 2 ≠ 0 := (ENNReal.half_pos hε2).ne'
  have hle : ε / 2 / 2 ≤ ε := (ENNReal.half_le_self).trans ENNReal.half_le_self
  obtain ⟨g, K, hK, hgs, hfg⟩ := exists_lipschitz_approx hf hε4
  obtain ⟨G, hG, hG2, hGlim⟩ := potFieldOn_uniform hK hgs
  have hgL : MemLp g 2 volume := hK.continuous.memLp_of_hasCompactSupport hgs
  have hfi := integrable_of_bounded hb hf h
  have hgi : Integrable g := hK.continuous.integrable_of_hasCompactSupport hgs
  refine ⟨G, hG, ?_, ?_⟩
  · simp only [hG2]
    have he : (fun s => g s - f s) = -fun s => f s - g s := by
      ext s
      simp
    rw [he, eLpNorm_neg]
    exact ((eLpNorm_restrict_le _ _ _ _).trans hfg).trans hle
  have hTpow : volume T ^ (2 : ENNReal).toReal⁻¹ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hT
  obtain ⟨η, hη, hηlt⟩ := ENNReal.exists_nnreal_pos_mul_lt hTpow hε2
  filter_upwards [Metric.tendstoUniformly_iff.mp hGlim η hη, self_mem_nhdsWithin] with z hz hz0
  have hz0 : 0 < z := hz0
  have he : (fun s => potFieldOn univ f (lift s z) - G s) =
      (fun s => potFieldOn univ (fun t => f t - g t) (lift s z)) + fun s => potFieldOn univ g (lift s z) - G s := by
    ext1 s
    simp only [Pi.add_apply]
    rw [potFieldOn_sub hfi hgi (show 0 < (lift s z) 2 from hz0)]
    abel
  rw [he]
  have h1 : eLpNorm (fun s => potFieldOn univ (fun t => f t - g t) (lift s z)) 2 (volume.restrict T) ≤ ε / 2 := by
    refine (eLpNorm_restrict_le _ _ _ _).trans ((eLpNorm_potFieldOn_le (S := S ∪ tsupport g)
      (hb.union hgs.isBounded) (hf.sub hgL) (fun s hs => ?_) hz0).trans ?_)
    · rw [mem_union, not_or] at hs
      simp [h s hs.1, image_eq_zero_of_notMem_tsupport hs.2]
    · calc
        _ ≤ 2 * (ε / 2 / 2) := mul_le_mul_right hfg 2
        _ = ε / 2 := ENNReal.mul_div_cancel two_ne_zero (by norm_num)
  have h2 : eLpNorm (fun s => potFieldOn univ g (lift s z) - G s) 2 (volume.restrict T) ≤ ε / 2 := by
    refine (eLpNorm_le_of_ae_bound (C := η) ((potFieldOn_lift_continuous hgi.integrableOn hz0).sub
      hG).aestronglyMeasurable (Eventually.of_forall fun s => ?_)).trans ?_
    · change ‖potFieldOn univ g (lift s z) - G s‖ ≤ _
      rw [← dist_eq_norm, dist_comm]
      exact (hz s).le
    · rw [ENNReal.ofReal_coe_nnreal, Measure.restrict_apply_univ, mul_comm]
      exact hηlt.le
  calc
    _ ≤ _ := eLpNorm_add_le (by norm_num)
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := ENNReal.add_halves ε

theorem memLp_potFieldOn {S : Set Plane} (hb : Bornology.IsBounded S) {f : Plane → ℝ} (hf : MemLp f 2 volume)
    (h : ∀ s, s ∉ S → f s = 0) (T : Set Plane) {z : ℝ} (hz : 0 < z) :
    MemLp (fun s => potFieldOn univ f (lift s z)) 2 (volume.restrict T) :=
  ((eLpNorm_restrict_le _ _ _ _).trans (eLpNorm_potFieldOn_le hb hf h hz)).trans_lt
    (ENNReal.mul_lt_top (by norm_num) hf)

/-- The potential field converges in `L²` at the photosphere. -/
theorem exists_boundary_values {S : Set Plane} (hb : Bornology.IsBounded S) {f : Plane → ℝ} (hf : MemLp f 2 volume)
    (h : ∀ s, s ∉ S → f s = 0) {T : Set Plane} (hT : volume T ≠ ⊤) :
    ∃ F₀ : Plane → Vec3, MemLp F₀ 2 (volume.restrict T) ∧
      Tendsto (fun z => eLpNorm (fun s => potFieldOn univ f (lift s z) - F₀ s) 2 (volume.restrict T)) (𝓝[>] 0)
        (𝓝 0) := by
  classical
  let q : ℝ → Lp Vec3 2 (volume.restrict T) := fun z =>
    if hz : 0 < z then (memLp_potFieldOn hb hf h T hz).toLp _ else 0
  have hq {z : ℝ} (hz : 0 < z) : q z = (memLp_potFieldOn hb hf h T hz).toLp _ := dite_eq_left hz
  have hc : Cauchy (map q (𝓝[>] 0)) := by
    rw [EMetric.cauchy_iff]
    refine ⟨NeBot.ne inferInstance, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hδε⟩ := exists_between hε
    obtain ⟨G, hG, -, hGz⟩ := exists_approx hb hf h hT (ENNReal.half_pos hδ.ne').ne'
    refine ⟨q '' {z | 0 < z ∧ eLpNorm (fun s => potFieldOn univ f (lift s z) - G s) 2 (volume.restrict T) ≤ δ / 2},
      image_mem_map (inter_mem self_mem_nhdsWithin hGz), ?_⟩
    rintro _ ⟨z, ⟨hz, hzG⟩, rfl⟩ _ ⟨y, ⟨hy, hyG⟩, rfl⟩
    rw [hq hz, hq hy, Lp.edist_toLp_toLp]
    have he : ((fun s => potFieldOn univ f (lift s z)) - fun s => potFieldOn univ f (lift s y)) =
        (fun s => potFieldOn univ f (lift s z) - G s) - fun s => potFieldOn univ f (lift s y) - G s := by
      ext1 s
      simp
    rw [he]
    calc
      _ ≤ _ := eLpNorm_sub_le (by norm_num)
      _ ≤ δ / 2 + δ / 2 := add_le_add hzG hyG
      _ = δ := ENNReal.add_halves δ
      _ < ε := hδε
  obtain ⟨F₀, hF₀⟩ := cauchy_map_iff_exists_tendsto.mp hc
  refine ⟨F₀, Lp.memLp F₀, ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' q F₀).mp hF₀).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [hq hz]
  apply eLpNorm_congr_ae
  filter_upwards [(memLp_potFieldOn hb hf h T hz).coeFn_toLp] with s hs
  simp only [Pi.sub_apply, hs]

/-- The vertical component of the boundary values is the source. -/
theorem boundary_values_two {S : Set Plane} (hb : Bornology.IsBounded S) {f : Plane → ℝ} (hf : MemLp f 2 volume)
    (h : ∀ s, s ∉ S → f s = 0) {T : Set Plane} (hT : volume T ≠ ⊤) {F₀ : Plane → Vec3}
    (hF₀ : AEStronglyMeasurable F₀ (volume.restrict T))
    (hlim : Tendsto (fun z => eLpNorm (fun s => potFieldOn univ f (lift s z) - F₀ s) 2 (volume.restrict T))
      toPhotosphere (𝓝 0)) : ∀ᵐ s ∂volume.restrict T, F₀ s 2 = f s := by
  have hcoord {F : Plane → Vec3} (hF : AEStronglyMeasurable F (volume.restrict T)) :
      eLpNorm (fun s => F s 2) 2 (volume.restrict T) ≤ eLpNorm F 2 (volume.restrict T) :=
    eLpNorm_mono ((continuous_apply (2 : Fin 3)).comp_aestronglyMeasurable hF) fun s => norm_le_pi_norm (F s) 2
  have hle : ∀ ε : ENNReal, ε ≠ 0 → eLpNorm (fun s => F₀ s 2 - f s) 2 (volume.restrict T) ≤ ε + ε + ε := by
    intro ε hε
    obtain ⟨G, hG, hG2, hGz⟩ := exists_approx hb hf h hT hε
    have h1 : ∀ᶠ z in toPhotosphere,
        eLpNorm (fun s => potFieldOn univ f (lift s z) - F₀ s) 2 (volume.restrict T) ≤ ε :=
      (hlim.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr hε))).mono fun _ hz => hz.le
    have h2 := hGz.filter_mono (inf_le_left : toPhotosphere ≤ 𝓝[>] 0)
    have h3 : ∀ᶠ z in toPhotosphere, 0 < z :=
      Eventually.filter_mono (inf_le_left : toPhotosphere ≤ 𝓝[>] 0) self_mem_nhdsWithin
    obtain ⟨z, hz1, hz2, hz⟩ := (h1.and (h2.and h3)).exists
    have hm := (memLp_potFieldOn hb hf h T hz).aestronglyMeasurable
    have he : (fun s => F₀ s 2 - f s) = ((fun s => (potFieldOn univ f (lift s z) - G s) 2) -
        fun s => (potFieldOn univ f (lift s z) - F₀ s) 2) + fun s => G s 2 - f s := by
      ext s
      simp
    rw [he]
    calc
      _ ≤ _ := eLpNorm_add_le (by norm_num)
      _ ≤ _ := add_le_add (eLpNorm_sub_le (by norm_num)) le_rfl
      _ ≤ _ := add_le_add (add_le_add ((hcoord (hm.sub hG.aestronglyMeasurable)).trans hz2)
        ((hcoord (hm.sub hF₀)).trans hz1)) hG2
  have h0 : eLpNorm (fun s => F₀ s 2 - f s) 2 (volume.restrict T) = 0 := by
    by_contra hne
    obtain ⟨δ, hδ, hδε⟩ := exists_between (pos_iff_ne_zero.mpr hne)
    have := hle (δ / 3) (ENNReal.div_pos hδ.ne' (by norm_num)).ne'
    rw [ENNReal.add_thirds] at this
    exact absurd (this.trans_lt hδε) (lt_irrefl _)
  filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).mp h0] with s hs
  exact sub_eq_zero.mp hs

/-! ## Energy in a slab -/

theorem lintegral_slab_le {F : Vec3 → Vec3} (hF : ContinuousOn F corona) {H : ℝ} {c : ENNReal}
    (hc : ∀ z, 0 < z → ∫⁻ s, ENNReal.ofReal (eucl (F (lift s z)) ^ 2) ≤ c) :
    ∫⁻ r in {r : Vec3 | 0 < r 2 ∧ r 2 < H}, ENNReal.ofReal (F r ⬝ᵥ F r) ≤ c * ENNReal.ofReal H := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  let g : ℝ × Plane → ENNReal := fun p => ENNReal.ofReal (eucl (F (lift p.2 p.1)) ^ 2)
  have hge (r : Vec3) : ENNReal.ofReal (F r ⬝ᵥ F r) = g (e r) := by
    have hr : lift (e r).2 (e r).1 = r := by
      ext i
      fin_cases i <;> rfl
    simp only [g, hr, sqEucl]
  have hset : {r : Vec3 | 0 < r 2 ∧ r 2 < H} = e ⁻¹' (Ioo 0 H ×ˢ univ) := by
    ext r
    simp only [mem_preimage, mem_prod, mem_univ, and_true, mem_Ioo]
    rfl
  have hlift : Continuous fun p : ℝ × Plane => lift p.2 p.1 := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [lift] <;> fun_prop
  have hms : MeasurableSet (Ioo (0 : ℝ) H ×ˢ (univ : Set Plane)) := measurableSet_Ioo.prod MeasurableSet.univ
  have hgm : AEMeasurable g ((volume : Measure (ℝ × Plane)).restrict (Ioo 0 H ×ˢ univ)) := by
    have hcont : ContinuousOn (fun p : ℝ × Plane => eucl (F (lift p.2 p.1)) ^ 2) (Ioo 0 H ×ˢ univ) :=
      ((euclContinuous.comp_continuousOn (hF.comp hlift.continuousOn fun p hp => hp.1.1)).pow 2)
    exact (hcont.aemeasurable hms).ennreal_ofReal
  simp only [hge]
  rw [hset, he.setLIntegral_comp_preimage_emb e.measurableEmbedding g, Measure.volume_eq_prod,
    setLIntegral_prod g hgm]
  calc
    _ ≤ ∫⁻ _ in Ioo (0 : ℝ) H, c := by
      refine setLIntegral_mono measurable_const fun z hz => ?_
      rw [Measure.restrict_univ]
      exact hc z hz.1
    _ = _ := by rw [setLIntegral_const, Real.volume_Ioo, sub_zero]

end Trace

/-- **Lemma 0 (1)**, boundary values: the potential field of the cutout has boundary values in `L²(Σ₀)`, for every
square-integrable vertical field. Their vertical component is the given one almost everywhere, and the field has finite energy in
the box. -/
theorem cutout_trace (C : Cutout) {Bobs : (Fin 2 → ℝ) → Vec3} (h : MemLp (fun s => Bobs s 2) 2 (volume.restrict C.base)) :
    HasTrace C.base (C.pot Bobs) (C.potTrace Bobs) ∧
      (∀ᵐ s ∂volume.restrict C.base, C.potTrace Bobs s 2 = Bobs s 2) ∧
      IntegrableOn (fun r => C.pot Bobs r ⬝ᵥ C.pot Bobs r) C.box := by
  let f : (Fin 2 → ℝ) → ℝ := C.base.indicator fun s => Bobs s 2
  have hbase : IsCompact C.base := isCompact_Icc
  have hm : MeasurableSet C.base := hbase.measurableSet
  have hf : MemLp f 2 volume := (memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr h
  have hf0 : ∀ s, s ∉ C.base → f s = 0 := fun s hs => Set.indicator_of_notMem hs _
  have hfi := Trace.integrable_of_bounded hbase.isBounded hf hf0
  have hpot : C.pot Bobs = potFieldOn univ f := by
    rw [← Trace.potFieldOn_eq_univ hf0]
    funext r
    unfold Cutout.pot potFieldOn
    congr 1
    refine setIntegral_congr_fun hm fun s hs => ?_
    simp only [f, Set.indicator_of_mem hs]
  have hex : ∃ F₀, HasTrace C.base (C.pot Bobs) F₀ := by
    obtain ⟨F₀, hF₀, hlim⟩ := Trace.exists_boundary_values hbase.isBounded hf hf0 hbase.measure_lt_top.ne
    refine ⟨F₀, Trace.hasTrace_of_eLpNorm hF₀.aestronglyMeasurable ?_⟩
    rw [hpot]
    exact hlim.mono_left inf_le_left
  have htr : HasTrace C.base (C.pot Bobs) (C.potTrace Bobs) := Classical.epsilon_spec hex
  refine ⟨htr, ?_, ?_⟩
  · have hlim := Trace.eLpNorm_of_hasTrace htr (by
      have h3 : ∀ᶠ z in toPhotosphere, 0 < z :=
        Eventually.filter_mono (inf_le_left : toPhotosphere ≤ 𝓝[>] 0) self_mem_nhdsWithin
      filter_upwards [h3] with z hz
      rw [hpot]
      exact (Trace.potFieldOn_lift_continuous hfi.integrableOn hz).aestronglyMeasurable)
    rw [hpot] at hlim
    filter_upwards [Trace.boundary_values_two hbase.isBounded hf hf0 hbase.measure_lt_top.ne htr.1 hlim,
      ae_restrict_mem hm] with s hs hsb
    rw [hs]
    exact Set.indicator_of_mem hsb _
  · have hcont : ContinuousOn (C.pot Bobs) corona := by
      rw [hpot]
      exact fun r hr => (Trace.potFieldOn_continuousAt hfi.integrableOn hr).continuousWithinAt
    have hsub : C.box ⊆ {r : Vec3 | 0 < r 2 ∧ r 2 < C.H} := fun r hr => hr 2 (mem_univ _)
    have hbm : MeasurableSet C.box := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    have hslab := Trace.lintegral_slab_le hcont (H := C.H) (c := 2 * ENNReal.ofReal (∫ s in C.base, Bobs s 2 ^ 2))
      fun z hz => potFieldOn_plane_le hm hbase.isBounded h hz
    have hdot : ContinuousOn (fun r => C.pot Bobs r ⬝ᵥ C.pot Bobs r) C.box := by
      have hc := hcont.mono fun r hr => (hsub hr).1
      exact (Continuous.dotProduct continuous_id continuous_id).comp_continuousOn hc
    refine ⟨hdot.aestronglyMeasurable hbm, ?_⟩
    have hnn (r : Vec3) : 0 ≤ C.pot Bobs r ⬝ᵥ C.pot Bobs r := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)]
    refine ((lintegral_mono_set hsub).trans hslab).trans_lt ?_
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top

end SolarMHSVirial

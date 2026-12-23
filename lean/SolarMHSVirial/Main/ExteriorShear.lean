-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Main.Decomposition
public import SolarMHSVirial.Main.QuadraticBound
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
# Lemma 0 (2): flux outside the cutout can look like shear
-/

namespace SolarMHSVirial

open Matrix Real MeasureTheory Set Filter Topology

namespace ExteriorShear

open PotentialField

/-! ## The field away from its sources -/

/-- The points of space with a positive distance to the sources in `U`. -/
def away (U : Set Plane) : Set Vec3 := {r | ∃ d, 0 < d ∧ ∀ t ∈ U, d ≤ eucl (r - photo t)}

theorem eucl_le_two_norm (v : Vec3) : eucl v ≤ 2 * ‖v‖ := by
  refine le_of_sq_le_sq ((Trace.eucl_sq_le v).trans ?_) (by positivity)
  nlinarith [sq_nonneg ‖v‖]

theorem eucl_add_le (u v : Vec3) : eucl (u + v) ≤ eucl u + eucl v := by
  refine le_of_sq_le_sq ?_ (add_nonneg (QuadraticBound.eucl_nonneg u) (QuadraticBound.eucl_nonneg v))
  have h := (le_abs_self _).trans (QuadraticBound.abs_dot_le u v)
  rw [sqEucl, add_sq, sqEucl, sqEucl, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm v u]
  linarith

/-- In a ball around a point away from the sources, the distances to the sources have a uniform lower bound. -/
theorem uniform_bound {U : Set Plane} {r₀ : Vec3} (hr : r₀ ∈ away U) :
    ∃ δ c K : ℝ, 0 < δ ∧ 0 < c ∧ 0 < K ∧ ∀ r ∈ Metric.ball r₀ δ, ∀ t ∈ U,
      c ≤ eucl (r - photo t) ∧ 1 + t ⬝ᵥ t ≤ K * eucl (r - photo t) ^ 2 := by
  obtain ⟨d, hd, h⟩ := hr
  let M : ℝ := 2 * (r₀ ⬝ᵥ r₀) + 2 * (d / 2) ^ 2
  have hM : 0 ≤ M := by
    have := dotSelfNN r₀
    positivity
  refine ⟨d / 4, d / 2, (1 + 2 * M) / (d / 2) ^ 2 + 2, by positivity, by positivity, by positivity, fun r hrb t ht => ?_⟩
  have hn : ‖r - r₀‖ < d / 4 := by rwa [Metric.mem_ball, dist_eq_norm] at hrb
  have h1 : eucl (r₀ - r) ≤ d / 2 := by
    refine (eucl_le_two_norm _).trans ?_
    rw [norm_sub_rev]
    linarith
  have h2 : d / 2 ≤ eucl (r - photo t) := by
    have h3 := eucl_add_le (r₀ - r) (r - photo t)
    rw [sub_add_sub_cancel] at h3
    linarith [h t ht]
  refine ⟨h2, ?_⟩
  have h4 : r ⬝ᵥ r ≤ M := by
    have h5 : eucl (r₀ - r) ^ 2 ≤ (d / 2) ^ 2 := pow_le_pow_left₀ (QuadraticBound.eucl_nonneg _) h1 2
    rw [sqEucl] at h5
    change _ ≤ 2 * (r₀ ⬝ᵥ r₀) + 2 * (d / 2) ^ 2
    simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply] at h5 ⊢
    nlinarith [sq_nonneg (2 * r₀ 0 - r 0), sq_nonneg (2 * r₀ 1 - r 1), sq_nonneg (2 * r₀ 2 - r 2)]
  have h6 : (d / 2) ^ 2 ≤ eucl (r - photo t) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have h7 : 1 + 2 * M ≤ (1 + 2 * M) / (d / 2) ^ 2 * eucl (r - photo t) ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h6 (by linarith)
  have h8 : t ⬝ᵥ t ≤ 2 * (r ⬝ᵥ r) + 2 * eucl (r - photo t) ^ 2 := by
    rw [sqEucl]
    simp only [dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, Pi.sub_apply, photo, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [sq_nonneg (2 * r 0 - t 0), sq_nonneg (2 * r 1 - t 1), sq_nonneg (r 2)]
  linarith

theorem isOpen_away (U : Set Plane) : IsOpen (away U) := by
  refine Metric.isOpen_iff.mpr fun r₀ hr => ?_
  obtain ⟨δ, c, K, hδ, hc, -, h⟩ := uniform_bound hr
  exact ⟨δ, hδ, fun r hrb => ⟨c, hc, fun t ht => (h r hrb t ht).1⟩⟩

theorem corona_away {U : Set Plane} {r : Vec3} (hr : 0 < r 2) : r ∈ away U := ⟨r 2, hr, fun t _ => zBound r t⟩

/-- An inner point of the footprint is away from the flux outside. -/
theorem photo_away {S : Set Plane} {s : Plane} (hs : s ∈ interior S) : photo s ∈ away Sᶜ := by
  obtain ⟨d, hd, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hs)
  refine ⟨d, hd, fun t ht => ?_⟩
  have h1 : d ≤ ‖t - s‖ := by
    by_contra! h
    exact ht (hsub (by rwa [Metric.mem_ball, dist_eq_norm]))
  refine h1.trans ?_
  refine le_trans ?_ (normBound _)
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [Pi.sub_apply, norm_sub_rev]
  fin_cases i
  · simpa [photo] using norm_le_pi_norm (photo s - photo t) 0
  · simpa [photo] using norm_le_pi_norm (photo s - photo t) 1

/-- The derivative of the field of the flux in `U`. -/
noncomputable def jacField (U : Set Plane) (f : Plane → ℝ) (r : Vec3) : Vec3 →L[ℝ] Vec3 :=
  (1 / (2 * π)) • ∫ t in U, f t • jac (r - photo t)

theorem flux_pos (t : Plane) : 0 < 1 + t ⬝ᵥ t := by
  simp only [dotProduct, Fin.sum_univ_two]
  nlinarith [mul_self_nonneg (t 0), mul_self_nonneg (t 1)]

theorem flux_measurable {f : Plane → ℝ} (hf : Integrable fun t : Plane => f t / (1 + t ⬝ᵥ t)) :
    AEStronglyMeasurable f volume := by
  have hc : Continuous fun t : Plane => 1 + t ⬝ᵥ t := by
    unfold Plane
    fun_prop
  refine (hf.aestronglyMeasurable.mul hc.aestronglyMeasurable).congr (Eventually.of_forall fun t => ?_)
  exact div_mul_cancel₀ _ (flux_pos t).ne'

theorem stronglyMeasurable_jac : StronglyMeasurable jac := by
  have he : Measurable eucl := euclContinuous.measurable
  have hp : Continuous fun v : Vec3 => projection v :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have hc : Continuous fun v : Vec3 => (projection v).smulRight v :=
    ((ContinuousLinearMap.smulRightL ℝ Vec3 Vec3).continuous.comp hp).clm_apply continuous_id
  exact ((he.pow_const 3).inv.stronglyMeasurable.smul stronglyMeasurable_const).sub
    ((measurable_const.div (he.pow_const 5)).stronglyMeasurable.smul hc.stronglyMeasurable)

theorem measurable_shift (r : Vec3) : Measurable fun t : Plane => r - photo t :=
  (continuous_const.sub photoContinuous).measurable

theorem kernel_measurable {f : Plane → ℝ} (hf : Integrable fun t : Plane => f t / (1 + t ⬝ᵥ t)) (U : Set Plane) (r : Vec3) :
    AEStronglyMeasurable (fun t => f t • kernel (r - photo t)) (volume.restrict U) :=
  (flux_measurable hf).restrict.smul
    (Trace.measurable_kernel.comp (measurable_shift r)).stronglyMeasurable.aestronglyMeasurable

theorem jac_measurable {f : Plane → ℝ} (hf : Integrable fun t : Plane => f t / (1 + t ⬝ᵥ t)) (U : Set Plane) (r : Vec3) :
    AEStronglyMeasurable (fun t => f t • jac (r - photo t)) (volume.restrict U) :=
  (flux_measurable hf).restrict.smul (stronglyMeasurable_jac.comp_measurable (measurable_shift r)).aestronglyMeasurable

theorem kernel_dominated {e c K : ℝ} (hc : 0 < c) (f : Plane → ℝ) {t : Plane} (h1 : c ≤ e)
    (h2 : 1 + t ⬝ᵥ t ≤ K * e ^ 2) : |f t| * (1 / e ^ 2) ≤ K * |f t / (1 + t ⬝ᵥ t)| := by
  have he : 0 < e := hc.trans_le h1
  have hp := flux_pos t
  rw [abs_div, abs_of_pos hp, mul_one_div, mul_div_assoc', div_le_div_iff₀ (by positivity) hp]
  calc |f t| * (1 + t ⬝ᵥ t) ≤ |f t| * (K * e ^ 2) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = _ := by ring

theorem kernel_norm_le {v : Vec3} {c K : ℝ} (hc : 0 < c) (f : Plane → ℝ) {t : Plane} (h1 : c ≤ eucl v)
    (h2 : 1 + t ⬝ᵥ t ≤ K * eucl v ^ 2) : ‖f t • kernel v‖ ≤ K * |f t / (1 + t ⬝ᵥ t)| := by
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (kernelBound (hc.trans_le h1)) (abs_nonneg _)).trans (kernel_dominated hc f h1 h2)

theorem jac_norm_le {v : Vec3} {c K : ℝ} (hc : 0 < c) (f : Plane → ℝ) {t : Plane} (h1 : c ≤ eucl v)
    (h2 : 1 + t ⬝ᵥ t ≤ K * eucl v ^ 2) : ‖f t • jac v‖ ≤ 10 / c * (K * |f t / (1 + t ⬝ᵥ t)|) := by
  have he : 0 < eucl v := hc.trans_le h1
  rw [norm_smul, Real.norm_eq_abs]
  have h3 : 10 / eucl v ^ 3 ≤ 10 / c * (1 / eucl v ^ 2) := by
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (eucl v))]
  calc _ ≤ |f t| * (10 / c * (1 / eucl v ^ 2)) :=
        mul_le_mul_of_nonneg_left ((jacBound he).trans h3) (abs_nonneg _)
    _ = 10 / c * (|f t| * (1 / eucl v ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (kernel_dominated hc f h1 h2) (by positivity)

section Field

variable {U : Set Plane} (hU : MeasurableSet U) {f : Plane → ℝ} (hf : Integrable fun t : Plane => f t / (1 + t ⬝ᵥ t))
  {r : Vec3} (hr : r ∈ away U)

include hU hf hr

theorem jac_integrable : IntegrableOn (fun t => f t • jac (r - photo t)) U := by
  obtain ⟨δ, c, K, hδ, hc, -, h⟩ := uniform_bound hr
  refine ((hf.abs.const_mul K).const_mul (10 / c)).integrableOn.mono' (jac_measurable hf U r)
    (ae_restrict_of_forall_mem hU fun t ht => ?_)
  obtain ⟨h1, h2⟩ := h r (Metric.mem_ball_self hδ) t ht
  exact jac_norm_le hc f h1 h2

/-- The field of the flux in `U` is differentiable away from `U`, also on the photosphere. -/
theorem hasFDerivAt_field : HasFDerivAt (potFieldOn U f) (jacField U f r) r := by
  obtain ⟨δ, c, K, hδ, hc, -, h⟩ := uniform_bound hr
  rw [potential_eq]
  refine HasFDerivAt.const_smul (f := fun x => ∫ t in U, f t • kernel (x - photo t))
    (f' := ∫ t in U, f t • jac (r - photo t)) ?_ (1 / (2 * π))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x t => f t • kernel (x - photo t))
    (F' := fun x t => f t • jac (x - photo t)) (bound := fun t => 10 / c * (K * |f t / (1 + t ⬝ᵥ t)|))
    (Metric.ball_mem_nhds r hδ) (Eventually.of_forall fun x => kernel_measurable hf U x) ?_ (jac_measurable hf U r) ?_
    ((hf.abs.const_mul K).const_mul (10 / c)).integrableOn ?_
  · refine (hf.abs.const_mul K).integrableOn.mono' (kernel_measurable hf U r) (ae_restrict_of_forall_mem hU fun t ht => ?_)
    obtain ⟨h1, h2⟩ := h r (Metric.mem_ball_self hδ) t ht
    exact kernel_norm_le hc f h1 h2
  · refine ae_restrict_of_forall_mem hU fun t ht x hx => ?_
    obtain ⟨h1, h2⟩ := h x hx t ht
    exact jac_norm_le hc f h1 h2
  · refine ae_restrict_of_forall_mem hU fun t ht x hx => ?_
    have h3 := (kernelDerivative (hc.trans_le (h x hx t ht).1)).comp x ((hasFDerivAt_id x).sub_const (photo t))
    simp only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] at h3
    exact h3.const_smul (f t)

theorem continuousAt_jacField : ContinuousAt (jacField U f) r := by
  obtain ⟨δ, c, K, hδ, hc, -, h⟩ := uniform_bound hr
  refine ContinuousAt.const_smul ?_ (1 / (2 * π))
  refine continuousAt_of_dominated (bound := fun t => 10 / c * (K * |f t / (1 + t ⬝ᵥ t)|))
    (Eventually.of_forall fun x => jac_measurable hf U x) ?_ ((hf.abs.const_mul K).const_mul (10 / c)).integrableOn ?_
  · filter_upwards [Metric.ball_mem_nhds r hδ] with x hx
    refine ae_restrict_of_forall_mem hU fun t ht => ?_
    obtain ⟨h1, h2⟩ := h x hx t ht
    exact jac_norm_le hc f h1 h2
  · refine ae_restrict_of_forall_mem hU fun t ht => ?_
    have hpos := hc.trans_le (h r (Metric.mem_ball_self hδ) t ht).1
    have hd : ContinuousAt (fun x : Vec3 => x - photo t) r := (continuous_id.sub continuous_const).continuousAt
    have hn : ContinuousAt (fun x : Vec3 => eucl (x - photo t)) r := euclContinuous.continuousAt.comp hd
    have hp : ContinuousAt (fun x : Vec3 => projection (x - photo t)) r := by
      have hp' : Continuous fun v : Vec3 => projection v :=
        continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
      exact hp'.continuousAt.comp hd
    have hs : ContinuousAt (fun x : Vec3 => (projection (x - photo t)).smulRight (x - photo t)) r :=
      ((ContinuousLinearMap.smulRightL ℝ Vec3 Vec3).continuous.continuousAt.comp hp).clm_apply hd
    exact ((((hn.pow 3).inv₀ (pow_ne_zero 3 hpos.ne')).smul continuousAt_const).sub
      ((continuousAt_const.div (hn.pow 5) (pow_ne_zero 5 hpos.ne')).smul hs)).const_smul (f t)

/-- The derivative of the field is symmetric: the field has no curl. -/
theorem jacField_symm (i j : Fin 3) : jacField U f r (Pi.single j 1) i = jacField U f r (Pi.single i 1) j := by
  have h1 : entry i j (jacField U f r) = entry j i (jacField U f r) := by
    have hi := jac_integrable hU hf hr
    simp only [jacField, map_smul]
    rw [← (entry i j).integral_comp_comm hi, ← (entry j i).integral_comp_comm hi]
    simp only [map_smul, symmJac _ i j]
  exact h1

end Field

theorem continuousOn_field {U : Set Plane} (hU : MeasurableSet U) {f : Plane → ℝ}
    (hf : Integrable fun t : Plane => f t / (1 + t ⬝ᵥ t)) : ContinuousOn (potFieldOn U f) (away U) := fun _ hr =>
  (hasFDerivAt_field hU hf hr).continuousAt.continuousWithinAt

/-! ## The boundary values and the limit from above -/

/-- If a field has boundary values in `L²` and converges almost everywhere, the two limits agree. -/
theorem trace_eq_limit {S : Set Plane} {F : Vec3 → Vec3} {D G : Plane → Vec3} (h : HasTrace S F D)
    (hm : ∀ z, 0 < z → AEStronglyMeasurable (fun s => F (lift s z)) (volume.restrict S))
    (hl : ∀ᵐ s ∂volume.restrict S, Tendsto (fun z => F (lift s z)) (𝓝[>] 0) (𝓝 (G s))) :
    ∀ᵐ s ∂volume.restrict S, D s = G s := by
  let I : ℝ → ENNReal := fun z => ∫⁻ s in S, ENNReal.ofReal (eucl (F (lift s z) - D s) ^ 2)
  have hex (n : ℕ) : ∃ z : ℝ, z ∈ Ioo 0 (1 / ((n : ℝ) + 1)) ∧ I z < ((n : ENNReal) + 1)⁻¹ := by
    have h1 : ∀ᶠ z in toPhotosphere, z ∈ Ioo 0 (1 / ((n : ℝ) + 1)) := mem_inf_of_left (Ioo_mem_nhdsGT (by positivity))
    have h2 := h.2.eventually (gt_mem_nhds (show (0 : ENNReal) < ((n : ENNReal) + 1)⁻¹ by simp))
    exact (h1.and h2).exists
  choose z hz hIz using hex
  have hz0 : Tendsto z atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => (hz n).1⟩
    exact squeeze_zero (fun n => (hz n).1.le) (fun n => (hz n).2.le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hI0 : Tendsto (fun n => I (z n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ENNReal) + 1)⁻¹) atTop (𝓝 0) := by
      have h2 := (tendsto_add_atTop_iff_nat 1).mpr ENNReal.tendsto_inv_nat_nhds_zero
      simpa using h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun n => (hIz n).le
  let q : ℕ → Plane → ENNReal := fun n s => ENNReal.ofReal (eucl (F (lift s (z n)) - D s) ^ 2)
  have hqm (n : ℕ) : AEMeasurable (q n) (volume.restrict S) := by
    have h1 : AEStronglyMeasurable (fun s => eucl (F (lift s (z n)) - D s) ^ 2) (volume.restrict S) :=
      (euclContinuous.pow 2).comp_aestronglyMeasurable ((hm (z n) (hz n).1).sub h.1)
    exact h1.aemeasurable.ennreal_ofReal
  have hql : ∀ᵐ s ∂volume.restrict S, Tendsto (fun n => q n s) atTop (𝓝 (ENNReal.ofReal (eucl (G s - D s) ^ 2))) := by
    filter_upwards [hl] with s hs
    have h1 : Continuous fun v : Vec3 => ENNReal.ofReal (eucl (v - D s) ^ 2) :=
      ENNReal.continuous_ofReal.comp ((euclContinuous.comp (continuous_id.sub continuous_const)).pow 2)
    exact (h1.tendsto _).comp (hs.comp hz0)
  have hQm := aemeasurable_of_tendsto_metrizable_ae atTop hqm hql
  have h0 : ∫⁻ s in S, ENNReal.ofReal (eucl (G s - D s) ^ 2) = 0 := by
    refine le_antisymm ?_ zero_le
    calc _ = ∫⁻ s in S, liminf (fun n => q n s) atTop := lintegral_congr_ae (hql.mono fun s hs => hs.liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ s in S, q n s) atTop := lintegral_liminf_le' hqm
      _ = 0 := hI0.liminf_eq
  filter_upwards [(lintegral_eq_zero_iff' hQm).mp h0] with s hs
  have h1 : eucl (G s - D s) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hs
  have h2 : eucl (G s - D s) = 0 := by
    have := sq_nonneg (eucl (G s - D s))
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h1 this)
  exact (sub_eq_zero.mp (QuadraticBound.eq_zero_of_eucl h2)).symm

/-! ## The rectangle -/

theorem mem_interior_base (C : Cutout) {s : Plane} : s ∈ interior C.base ↔ ∀ i, s i ∈ Ioo (C.lo i) (C.hi i) := by
  rw [Cutout.base, ← Set.pi_univ_Icc, interior_pi_set finite_univ]
  simp [Set.mem_pi]

theorem ae_interior (C : Cutout) : ∀ᵐ s ∂volume.restrict C.base, s ∈ interior C.base := by
  have h : volume.restrict C.base = volume.restrict (interior C.base) := by
    refine Measure.restrict_congr_set ?_
    have h1 : interior C.base = Set.pi univ fun i => Ioo (C.lo i) (C.hi i) := by
      ext s
      rw [mem_interior_base]
      simp [Set.mem_pi]
    rw [h1, volume_pi]
    exact Measure.univ_pi_Ioo_ae_eq_Icc.symm
  rw [h]
  exact ae_restrict_mem isOpen_interior.measurableSet

/-- The boundary values of the cutout field differ from those of the field in the half-space by the exterior field. -/
theorem trace_difference (C : Cutout) {B₀ : Plane → Vec3} (hf : Integrable fun s : Plane => B₀ s 2 / (1 + s ⬝ᵥ s))
    (hobs : MemLp B₀ 2 (volume.restrict C.base)) (ht : HasTrace C.base (potField B₀) B₀) :
    ∀ᵐ s ∂volume.restrict C.base, B₀ s - C.potTrace B₀ s = potFieldOn C.baseᶜ (fun s => B₀ s 2) (photo s) := by
  have hbase : MeasurableSet C.base := measurableSet_Icc
  have hdiff {r : Vec3} (hr : 0 < r 2) : potField B₀ r - C.pot B₀ r = potFieldOn C.baseᶜ (fun s => B₀ s 2) r := by
    rw [potField, Cutout.pot, Decomposition.potFieldOn_split hbase hf hr, add_sub_cancel_left]
  have hcont := continuousOn_field hbase.compl hf
  have hmeas : AEStronglyMeasurable (potField B₀) (volume.restrict C.box) :=
    Decomposition.aestronglyMeasurable_potFieldOn (Decomposition.aestronglyMeasurable_of_flux hf).restrict _
  refine trace_eq_limit (cutout_remainder_trace C hmeas ht hobs).1 (fun z hz => ?_) ?_
  · have h1 : Continuous fun s : Plane => potFieldOn C.baseᶜ (fun s => B₀ s 2) (lift s z) :=
      hcont.comp_continuous (Trace.continuous_lift z) fun s => corona_away hz
    refine h1.aestronglyMeasurable.congr (Eventually.of_forall fun s => ?_)
    exact (hdiff (r := lift s z) hz).symm
  · filter_upwards [ae_interior C] with s hs
    have h1 : ContinuousAt (potFieldOn C.baseᶜ fun s => B₀ s 2) (photo s) :=
      hcont.continuousAt ((isOpen_away _).mem_nhds (photo_away hs))
    have h2 : Tendsto (fun z => lift s z) (𝓝[>] 0) (𝓝 (photo s)) := by
      have h3 : Continuous fun z : ℝ => lift s z := by
        refine continuous_pi fun i => ?_
        fin_cases i <;> simp [lift] <;> fun_prop
      exact (h3.tendsto' 0 (photo s) rfl).mono_left nhdsWithin_le_nhds
    refine (h1.tendsto.comp h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hdiff (r := lift s z) hz).symm

/-! ## Integration by parts on the footprint -/

/-- The embedding of the photosphere as a linear map. -/
noncomputable def photoL : Plane →L[ℝ] Vec3 :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1, 0]

theorem photoL_apply (s : Plane) : photoL s = photo s := by
  ext i
  fin_cases i <;> simp [photoL, photo]

theorem hasFDerivAt_photo (s : Plane) : HasFDerivAt photo photoL s := by
  have h := photoL.hasFDerivAt (x := s)
  rwa [show (photoL : Plane → Vec3) = photo from funext photoL_apply] at h

theorem photoL_single_zero : photoL (Pi.single 0 1) = Pi.single 0 1 := by
  rw [photoL_apply]
  ext i
  fin_cases i <;> simp [photo]

theorem photoL_single_one : photoL (Pi.single 1 1) = Pi.single 1 1 := by
  rw [photoL_apply]
  ext i
  fin_cases i <;> simp [photo]

/-- A component of the field on the photosphere. -/
theorem hasFDerivAt_component {U : Set Plane} (hU : MeasurableSet U) {f : Plane → ℝ}
    (hf : Integrable fun t : Plane => f t / (1 + t ⬝ᵥ t)) {s : Plane} (hs : photo s ∈ away U) (i : Fin 3) :
    HasFDerivAt (fun s => potFieldOn U f (photo s) i)
      ((ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ).comp ((jacField U f (photo s)).comp photoL)) s :=
  (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp s
    ((hasFDerivAt_field hU hf hs).comp s (hasFDerivAt_photo s))

theorem contDiffOn_component {U : Set Plane} (hU : MeasurableSet U) {f : Plane → ℝ}
    (hf : Integrable fun t : Plane => f t / (1 + t ⬝ᵥ t)) {W : Set Plane} (hW : IsOpen W) (hWU : ∀ s ∈ W, photo s ∈ away U)
    (i : Fin 3) : ContDiffOn ℝ 1 (fun s => potFieldOn U f (photo s) i) W := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hW]
  refine ⟨fun s hs => (hasFDerivAt_component hU hf (hWU s hs) i).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  refine ContinuousOn.congr ?_ fun s hs => (hasFDerivAt_component hU hf (hWU s hs) i).fderiv
  intro s hs
  have h1 : ContinuousAt (fun s => jacField U f (photo s)) s :=
    (continuousAt_jacField hU hf (hWU s hs)).comp photoContinuous.continuousAt
  exact (continuousAt_const.clm_comp (h1.clm_comp continuousAt_const)).continuousWithinAt

/-- A function that is continuous on an open set, times a continuous function supported in a compact part of it. -/
theorem integrable_mul_bump {W K : Set Plane} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) {a b : Plane → ℝ}
    (ha : ContinuousOn a W) (hb : Continuous b) (h0 : ∀ s, s ∉ K → b s = 0) :
    Continuous (fun s => a s * b s) ∧ HasCompactSupport (fun s => a s * b s) ∧ Integrable fun s => a s * b s := by
  have h1 : ∀ s, s ∉ K → a s * b s = 0 := fun s hs => by rw [h0 s hs, mul_zero]
  have h2 := WeakIdentity.continuous_of_vanish hK.isClosed hW hKW (ha.mul hb.continuousOn) h1
  have h3 := HasCompactSupport.intro hK h1
  exact ⟨h2, h3, h2.integrable_of_hasCompactSupport h3⟩

/-- Integration by parts against a horizontal field `(e₀, e₁)` without curl. -/
theorem integral_curlFree {W : Set Plane} (hW : IsOpen W) {φ f e₀ e₁ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφW : tsupport φ ⊆ W) (hf : ContDiffOn ℝ 1 f W) (h0 : ContDiffOn ℝ 1 e₀ W)
    (h1 : ContDiffOn ℝ 1 e₁ W)
    (hcurl : ∀ s ∈ W, fderiv ℝ e₁ s (Pi.single 0 1) = fderiv ℝ e₀ s (Pi.single 1 1)) :
    ∫ s, (-(fderiv ℝ φ s (Pi.single 1 1)) * e₀ s + fderiv ℝ φ s (Pi.single 0 1) * e₁ s) * f s =
      -∫ s, (fderiv ℝ f s (Pi.single 0 1) * e₁ s - fderiv ℝ f s (Pi.single 1 1) * e₀ s) * φ s := by
  have hφ0 : ∀ s, s ∉ tsupport φ → φ s = 0 := fun s hs => image_eq_zero_of_notMem_tsupport hs
  have hdφ (v : Plane) : Continuous fun s => fderiv ℝ φ s v := (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdφ0 (v : Plane) : ∀ s, s ∉ tsupport φ → fderiv ℝ φ s v = 0 := fun s hs => by
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hs, _root_.zero_apply]
  have hd {q : Plane → ℝ} (hq : ContDiffOn ℝ 1 q W) {s : Plane} (hs : s ∈ W) : DifferentiableAt ℝ q s :=
    (hq.contDiffAt (hW.mem_nhds hs)).differentiableAt one_ne_zero
  have hdq {q : Plane → ℝ} (hq : ContDiffOn ℝ 1 q W) (v : Plane) : ContinuousOn (fun s => fderiv ℝ q s v) W :=
    (hq.continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply continuousOn_const
  have hparts {q : Plane → ℝ} (hq : ContDiffOn ℝ 1 q W) (v : Plane) :
      Integrable (fun s => q s * fderiv ℝ φ s v) ∧ Integrable (fun s => fderiv ℝ q s v * φ s) ∧
        ∫ s, q s * fderiv ℝ φ s v = -∫ s, fderiv ℝ q s v * φ s := by
    have i1 := (integrable_mul_bump hW hφc hφW hq.continuousOn (hdφ v) (hdφ0 v)).2.2
    have i2 := (integrable_mul_bump hW hφc hφW (hdq hq v) hφ.continuous hφ0).2.2
    have i3 := (integrable_mul_bump hW hφc hφW hq.continuousOn hφ.continuous hφ0).2.2
    exact ⟨i1, i2, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i2 i1 i3 (fun s hs => hd hq (hφW hs))
      fun s _ => hφ.differentiable one_ne_zero s⟩
  obtain ⟨a1, a2, a3⟩ := hparts (hf.mul h1) (Pi.single 0 1)
  obtain ⟨b1, b2, b3⟩ := hparts (hf.mul h0) (Pi.single 1 1)
  have hl : ∫ s, (-(fderiv ℝ φ s (Pi.single 1 1)) * e₀ s + fderiv ℝ φ s (Pi.single 0 1) * e₁ s) * f s =
      (∫ s, (f s * e₁ s) * fderiv ℝ φ s (Pi.single 0 1)) - ∫ s, (f s * e₀ s) * fderiv ℝ φ s (Pi.single 1 1) := by
    rw [← integral_sub a1 b1]
    exact integral_congr_ae (Eventually.of_forall fun s => by ring)
  rw [hl]
  refine (congrArg₂ (· - ·) a3 b3).trans ?_
  rw [neg_sub_neg, ← integral_sub b2 a2, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  by_cases hs : s ∈ tsupport φ
  · have hsW := hφW hs
    have hm {q : Plane → ℝ} (hq : ContDiffOn ℝ 1 q W) (v : Plane) :
        fderiv ℝ (f * q) s v = f s * fderiv ℝ q s v + q s * fderiv ℝ f s v := by
      rw [fderiv_mul (hd hf hsW) (hd hq hsW)]
      simp
    have hm1 := hm h1 (Pi.single 0 1)
    have hm0 := hm h0 (Pi.single 1 1)
    have hc := hcurl s hsW
    dsimp only at hm1 hm0 ⊢
    change fderiv ℝ (f * e₀) s (Pi.single 1 1) * φ s - fderiv ℝ (f * e₁) s (Pi.single 0 1) * φ s = _
    rw [hm1, hm0, hc]
    ring
  · simp [hφ0 s hs]

/-- The integral of a function that keeps its sign on the support of a bump is not zero. -/
theorem integral_ne_zero_of_sign {W : Set Plane} (hW : IsOpen W) {q φ : Plane → ℝ} {s₀ : Plane} (hq : ContinuousOn q W)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφW : tsupport φ ⊆ W) (hφ0 : ∀ s, 0 ≤ φ s) (hφs : φ s₀ ≠ 0)
    (hs : ∀ s ∈ W, 0 < q s * q s₀) (hq0 : q s₀ ≠ 0) : ∫ s, q s * φ s ≠ 0 := by
  have hz : ∀ s, s ∉ tsupport φ → φ s = 0 := fun s hs => image_eq_zero_of_notMem_tsupport hs
  obtain ⟨h1, h2, -⟩ := integrable_mul_bump hW hφc hφW (hq.mul (continuousOn_const (c := q s₀))) hφ hz
  have h3 : 0 < ∫ s, q s * q s₀ * φ s := by
    refine h1.integral_pos_of_hasCompactSupport_nonneg_nonzero h2 (fun s => ?_) (x := s₀)
      (mul_ne_zero (mul_ne_zero hq0 hq0) hφs)
    by_cases hsφ : s ∈ tsupport φ
    · exact mul_nonneg (hs s (hφW hsφ)).le (hφ0 s)
    · simp [hz s hsφ]
  intro h0
  have h4 : ∫ s, q s * q s₀ * φ s = (∫ s, q s * φ s) * q s₀ := by
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun s => by ring)
  rw [h4, h0, zero_mul] at h3
  exact lt_irrefl _ h3

/-! ## The stream function -/

theorem contDiff_coord {n : WithTop ℕ∞} (i : Fin 3) : ContDiff ℝ n fun r : Vec3 => r i :=
  (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ).contDiff

/-- The horizontal position. -/
def horizontal (r : Vec3) : Plane := ![r 0, r 1]

theorem contDiff_horizontal {n : WithTop ℕ∞} : ContDiff ℝ n horizontal := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact contDiff_coord 0
  · exact contDiff_coord 1

theorem horizontal_photo (s : Plane) : horizontal (photo s) = s := by
  ext i
  fin_cases i <;> rfl

/-- A bump on the footprint times a cutoff in height. -/
def stream (φ : Plane → ℝ) (χ : ℝ → ℝ) (r : Vec3) : ℝ := φ (horizontal r) * χ (r 2)

theorem stream_isTest (C : Cutout) {φ : Plane → ℝ} {χ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hχ : ContDiff ℝ 2 χ)
    (hφC : tsupport φ ⊆ interior C.base) {c : ℝ} (hc : c < C.H) (hχc : ∀ z, c < z → χ z = 0) :
    C.IsTest (stream φ χ) := by
  have h2 : Continuous fun r : Vec3 => r 2 := continuous_apply 2
  have hh : Continuous horizontal := (contDiff_horizontal (n := 0)).continuous
  refine ⟨(hφ.comp contDiff_horizontal).mul (hχ.comp (contDiff_coord 2)), fun r hr hrb hr2 => ?_⟩
  have hev : stream φ χ =ᶠ[𝓝 r] fun _ => 0 := by
    by_cases htop : r 2 = C.H
    · filter_upwards [(isOpen_Ioi.preimage h2).mem_nhds (show c < r 2 by rw [htop]; exact hc)] with x hx
      rw [stream, hχc _ hx, mul_zero]
    · have hnot : horizontal r ∉ tsupport φ := by
        intro hmem
        have h3 := (mem_interior_base C).mp (hφC hmem)
        refine hrb fun i _ => ?_
        have hlo := hr.1 2
        have hhi := hr.2 2
        fin_cases i
        · exact h3 0
        · exact h3 1
        · exact ⟨lt_of_le_of_ne hlo (Ne.symm hr2), lt_of_le_of_ne hhi htop⟩
      filter_upwards [((isClosed_tsupport φ).isOpen_compl.preimage hh).mem_nhds hnot] with x hx
      rw [stream, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  refine ⟨hev.self_of_nhds, ?_⟩
  rw [hev.fderiv_eq]
  simp

/-- The test field on the photosphere. -/
theorem stream_testField {φ : Plane → ℝ} {χ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hχ : ContDiff ℝ 2 χ) (hχ0 : χ 0 = 1) (s : Plane) :
    testField (stream φ χ) (photo s) = ![-(fderiv ℝ φ s (Pi.single 1 1)), fderiv ℝ φ s (Pi.single 0 1), 0] := by
  have hd : DifferentiableAt ℝ (stream φ χ) (photo s) :=
    ((hφ.comp contDiff_horizontal).mul (hχ.comp (contDiff_coord 2))).differentiable two_ne_zero _
  have hcomp : (fun s => stream φ χ (photo s)) = φ := by
    funext t
    have h2 : photo t 2 = 0 := rfl
    rw [stream, horizontal_photo, h2, hχ0, mul_one]
  have h1 := (hd.hasFDerivAt.comp s (hasFDerivAt_photo s)).fderiv
  have h2 (v : Plane) : fderiv ℝ φ s v = fderiv ℝ (stream φ χ) (photo s) (photoL v) := by
    have h3 : fderiv ℝ (stream φ χ ∘ photo) s = fderiv ℝ φ s := congrArg (fun q => fderiv ℝ q s) hcomp
    rw [← h3, h1]
    rfl
  rw [testField, h2, h2, photoL_single_zero, photoL_single_one]

/-! ## The bound is positive -/

/-- A test field without strain is zero on the photosphere. -/
theorem testField_eq_zero (C : Cutout) {ψ : Vec3 → ℝ} (hψ : C.IsTest ψ) (h : C.C₂ ψ = 0) {s : Plane}
    (hs : s ∈ interior C.base) : testField ψ (photo s) = 0 := by
  have hsi := (mem_interior_base C).mp hs
  have hw : ContDiff ℝ 1 (testField ψ) := WeakIdentity.contDiff_testField hψ.contDiff
  have hwd (r : Vec3) : DifferentiableAt ℝ (testField ψ) r := hw.differentiable one_ne_zero r
  have h2 (r : Vec3) : testField ψ r 2 = 0 := rfl
  have hbox {z : ℝ} (hz : z ∈ Ioo 0 C.H) : lift s z ∈ C.box := by
    intro i _
    fin_cases i
    · exact hsi 0
    · exact hsi 1
    · exact hz
  have hpd2 (r : Vec3) (j : Fin 3) : pd (testField ψ) r 2 j = 0 := by
    have h3 := fderiv_apply (hwd r) 2
    have h4 : fderiv ℝ (fun x => testField ψ x 2) r = 0 := by
      simp only [h2]
      exact fderiv_const_apply 0
    have h5 : (ContinuousLinearMap.proj 2 : Vec3 →L[ℝ] ℝ).comp (fderiv ℝ (testField ψ) r) = 0 := h3.symm.trans h4
    exact DFunLike.congr_fun h5 (Pi.single j 1)
  have hpd {z : ℝ} (hz : z ∈ Ioo 0 C.H) (i : Fin 3) : pd (testField ψ) (lift s z) i 2 = 0 := by
    have h3 : strain ψ (lift s z) i 2 = 0 := by rw [QuadraticBound.strain_eq_zero hψ.contDiff h (hbox hz)]; rfl
    have h4 : (pd (testField ψ) (lift s z) i 2 + pd (testField ψ) (lift s z) 2 i) / 2 = 0 := h3
    rw [hpd2] at h4
    linarith
  have htop : testField ψ (lift s C.H) = 0 := by
    have h3 : lift s C.H ∈ C.closedBox := by
      constructor <;> intro i <;> fin_cases i
      · exact (hsi 0).1.le
      · exact (hsi 1).1.le
      · exact C.H_pos.le
      · exact (hsi 0).2.le
      · exact (hsi 1).2.le
      · exact le_rfl
    have h4 := (hψ.wall _ h3 (fun hb => lt_irrefl _ (hb 2 (mem_univ _)).2) C.H_pos.ne').2
    simp [testField, h4]
  have hline (z : ℝ) : HasDerivAt (fun z => lift s z) (Pi.single 2 1 : Vec3) z := by
    refine hasDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · simpa [lift] using hasDerivAt_const z (s 0)
    · simpa [lift] using hasDerivAt_const z (s 1)
    · simpa [lift] using hasDerivAt_id' z
  ext i
  have hder (z : ℝ) : HasDerivAt (fun z => testField ψ (lift s z) i) (pd (testField ψ) (lift s z) i 2) z :=
    hasDerivAt_pi.mp ((hwd (lift s z)).hasFDerivAt.comp_hasDerivAt z (hline z)) i
  obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope (fun z => testField ψ (lift s z) i)
    (fun z => pd (testField ψ) (lift s z) i 2) C.H_pos (fun z _ => (hder z).continuousAt.continuousWithinAt) fun z _ => hder z
  rw [hpd hz, htop, sub_zero, eq_comm, div_eq_zero_iff] at hslope
  have h5 : testField ψ (lift s 0) i = 0 := by
    rcases hslope with h5 | h5
    · simpa using h5
    · exact absurd h5 C.H_pos.ne'
  exact h5

/-- The bound (8) is positive if the boundary functional is not zero; no equilibrium is needed. -/
theorem quadraticBound_pos (C : Cutout) {Bobs : Plane → Vec3} {ψ : Vec3 → ℝ} (hψ : C.IsTest ψ) (h : C.shear Bobs ψ ≠ 0) :
    0 < C.quadraticBound Bobs ψ := by
  have h1 : 0 ≤ C.C₁ Bobs ψ := Real.sqrt_nonneg _
  have h2 : 0 ≤ C.C₂ ψ := mul_nonneg zero_le_two (QuadraticBound.strainNorm_nonneg C ψ)
  have h3 : 0 < C.C₂ ψ := by
    refine h2.lt_of_ne fun h0 => h ?_
    rw [Cutout.shear, integral_eq_zero_of_ae, mul_zero]
    filter_upwards [ae_interior C] with s hs
    rw [testField_eq_zero C hψ h0.symm hs, zero_dotProduct, zero_mul, Pi.zero_apply]
  have h4 : 0 < |C.shear Bobs ψ| := abs_pos.mpr h
  have h5 : C.C₁ Bobs ψ < √(C.C₁ Bobs ψ ^ 2 + 4 * C.C₂ ψ * |C.shear Bobs ψ|) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have : 0 < 4 * C.C₂ ψ * |C.shear Bobs ψ| := by positivity
    linarith
  rw [QuadraticBound.quadraticBound_eq]
  exact pow_pos (div_pos (sub_pos.mpr h5) (by positivity)) 2

end ExteriorShear

/-- **Lemma 0 (2)**, a potential field with flux outside the cutout. The field is `B_pot` in the whole half-space, for a `B_z` with
`B_z/(1 + |s|²)` integrable over the plane, and with square-integrable boundary values `B₀` on the footprint. So its free energy is
zero. On the footprint the difference between its boundary values and those of the cutout field is `B_ext`. If at one inner point of
the footprint, near which `B_z` is continuously differentiable, `∇_H B_z` is not collinear with the horizontal part of `B_ext`, then
the bound (8) is positive for some test field. So it is a bound for the energy in the box and not for the free energy in the half-space. -/
theorem exterior_shear (C : Cutout) {B₀ : (Fin 2 → ℝ) → Vec3} (hf : Integrable fun s : Fin 2 → ℝ => B₀ s 2 / (1 + s ⬝ᵥ s))
    (hobs : MemLp B₀ 2 (volume.restrict C.base)) (ht : HasTrace C.base (potField B₀) B₀) :
    freeEnergy (potField B₀) B₀ = 0 ∧
      (∀ᵐ s ∂volume.restrict C.base, B₀ s - C.potTrace B₀ s = potFieldOn C.baseᶜ (fun s => B₀ s 2) (photo s)) ∧
      ∀ s₀ ∈ interior C.base, ContDiffAt ℝ 1 (fun s => B₀ s 2) s₀ →
        fderiv ℝ (fun s => B₀ s 2) s₀ (Pi.single 0 1) * potFieldOn C.baseᶜ (fun s => B₀ s 2) (photo s₀) 1 -
          fderiv ℝ (fun s => B₀ s 2) s₀ (Pi.single 1 1) * potFieldOn C.baseᶜ (fun s => B₀ s 2) (photo s₀) 0 ≠ 0 →
        ∃ ψ, C.IsTest ψ ∧ 0 < C.quadraticBound B₀ ψ := by
  classical
  have hbase : MeasurableSet C.base := measurableSet_Icc
  have htr := ExteriorShear.trace_difference C hf hobs ht
  refine ⟨by simp [freeEnergy, energy], htr, fun s₀ hs hd hne => ?_⟩
  set f : (Fin 2 → ℝ) → ℝ := fun s => B₀ s 2 with hfdef
  let e : Fin 3 → (Fin 2 → ℝ) → ℝ := fun i s => potFieldOn C.baseᶜ f (photo s) i
  -- an open set around the point on which all functions are continuously differentiable
  obtain ⟨V, hV, hfV⟩ := hd.contDiffOn le_rfl (by simp)
  let W₀ : Set (Fin 2 → ℝ) := interior V ∩ interior C.base
  have hW₀ : IsOpen W₀ := isOpen_interior.inter isOpen_interior
  have hs₀ : s₀ ∈ W₀ := ⟨mem_interior_iff_mem_nhds.mpr hV, hs⟩
  have hfW : ContDiffOn ℝ 1 f W₀ := hfV.mono fun s hs => interior_subset hs.1
  have haway : ∀ s ∈ W₀, photo s ∈ ExteriorShear.away C.baseᶜ := fun s hs => ExteriorShear.photo_away hs.2
  have he (i : Fin 3) : ContDiffOn ℝ 1 (e i) W₀ := ExteriorShear.contDiffOn_component hbase.compl hf hW₀ haway i
  have hcurl : ∀ s ∈ W₀, fderiv ℝ (e 1) s (Pi.single 0 1) = fderiv ℝ (e 0) s (Pi.single 1 1) := fun s hs => by
    rw [(ExteriorShear.hasFDerivAt_component hbase.compl hf (haway s hs) 1).fderiv,
      (ExteriorShear.hasFDerivAt_component hbase.compl hf (haway s hs) 0).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ExteriorShear.photoL_single_zero, ExteriorShear.photoL_single_one]
    exact ExteriorShear.jacField_symm hbase.compl hf (haway s hs) 1 0
  -- the density keeps its sign near the point
  let q : (Fin 2 → ℝ) → ℝ := fun s => fderiv ℝ f s (Pi.single 0 1) * e 1 s - fderiv ℝ f s (Pi.single 1 1) * e 0 s
  have hq : ContinuousOn q W₀ := by
    have h1 (v : Fin 2 → ℝ) : ContinuousOn (fun s => fderiv ℝ f s v) W₀ :=
      (hfW.continuousOn_fderiv_of_isOpen hW₀ le_rfl).clm_apply continuousOn_const
    exact ((h1 _).mul (he 1).continuousOn).sub ((h1 _).mul (he 0).continuousOn)
  have hq0 : q s₀ ≠ 0 := hne
  let W : Set (Fin 2 → ℝ) := W₀ ∩ (fun s => q s * q s₀) ⁻¹' Ioi 0
  have hW : IsOpen W := (hq.mul continuousOn_const).isOpen_inter_preimage hW₀ isOpen_Ioi
  have hWs : s₀ ∈ W := ⟨hs₀, mul_self_pos.mpr hq0⟩
  obtain ⟨d, hd0, hdW⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds hWs)
  let φ : ContDiffBump s₀ := ⟨d / 2, d, by positivity, by linarith⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨C.H / 4, C.H / 2, by linarith [C.H_pos], by linarith [C.H_pos]⟩
  have hφW : tsupport φ ⊆ W := by rw [φ.tsupport_eq]; exact hdW
  have hφC : tsupport φ ⊆ interior C.base := fun s hs => (hφW hs).1.2
  have hχ0 : χ 0 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)
  have hχc : ∀ z, C.H / 2 < z → χ z = 0 := fun z hz => χ.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero]
    exact hz.le.trans (le_abs_self z))
  have htest : C.IsTest (ExteriorShear.stream φ χ) :=
    ExteriorShear.stream_isTest C φ.contDiff χ.contDiff hφC (by linarith [C.H_pos]) hχc
  refine ⟨_, htest, ExteriorShear.quadraticBound_pos C htest ?_⟩
  -- the boundary functional
  have hI : ∫ s in C.base, (testField (ExteriorShear.stream φ χ) (photo s) ⬝ᵥ (B₀ s - C.potTrace B₀ s)) * B₀ s 2 =
      -∫ s, q s * φ s := by
    have h1 : ∫ s in C.base, (testField (ExteriorShear.stream φ χ) (photo s) ⬝ᵥ (B₀ s - C.potTrace B₀ s)) * B₀ s 2 =
        ∫ s in C.base, (-(fderiv ℝ φ s (Pi.single 1 1)) * e 0 s + fderiv ℝ φ s (Pi.single 0 1) * e 1 s) * f s := by
      refine integral_congr_ae ?_
      filter_upwards [htr] with s hs
      rw [hs, ExteriorShear.stream_testField φ.contDiff χ.contDiff hχ0]
      simp [dotProduct, Fin.sum_univ_three, e, f]
    rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero, ExteriorShear.integral_curlFree hW₀ φ.contDiff φ.hasCompactSupport
      (fun s hs => (hφW hs).1) hfW (he 0) (he 1) hcurl]
    intro s hs
    have h2 : s ∉ tsupport φ := fun h => hs (interior_subset (hφC h))
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) h2]
    simp
  have hne' : ∫ s, q s * φ s ≠ 0 :=
    ExteriorShear.integral_ne_zero_of_sign hW (hq.mono inter_subset_left) φ.continuous φ.hasCompactSupport hφW
      (fun s => φ.nonneg) (φ.pos_of_mem_ball (Metric.mem_ball_self φ.rOut_pos)).ne' (fun s hs => hs.2) hq0
  rw [Cutout.shear, hI]
  exact mul_ne_zero (by positivity) (neg_ne_zero.mpr hne')

end SolarMHSVirial

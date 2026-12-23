-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Main.Trace
public import SolarMHSVirial.Main.WeakIdentity
public import SolarMHSVirial.Proofs.Harmonic
public import SolarMHSVirial.Proofs.Jump
public import SolarMHSVirial.Proofs.Lemma0Sec2
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public section

/-!
# Lemma 0 (1), (2): the potential field of a cutout and the exterior flux
-/

namespace SolarMHSVirial

open Matrix Real MeasureTheory Set Filter Topology

namespace Decomposition

open PotentialField

/-! ## The box -/

theorem measurableSet_box (C : Cutout) : MeasurableSet C.box := MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem volume_box_lt_top (C : Cutout) : volume C.box < ⊤ := by
  have h : C.box ⊆ C.closedBox := fun r hr => ⟨fun i => (hr i (mem_univ i)).1.le, fun i => (hr i (mem_univ i)).2.le⟩
  exact (measure_mono h).trans_lt isCompact_Icc.measure_lt_top

theorem box_subset_corona (C : Cutout) : C.box ⊆ corona := fun _ hr => (hr 2 (mem_univ _)).1

/-! ## The Poisson integral at a Lebesgue point -/

/-- The Poisson kernel lies below a sum of multiples of indicators of balls whose radii double. -/
theorem poisson_le_sum {z d : ℝ} (hz : 0 < z) {N : ℕ} (hN : d ≤ 2 ^ N * z) {v : Plane} (hv : ‖v‖ ≤ d) :
    poisson z v ≤ ∑ j ∈ Finset.range (N + 1),
      if ‖v‖ ≤ min (2 ^ j * z) d then 8 / z ^ 2 * (1 / 8) ^ j else 0 := by
  classical
  have hex : ∃ j : ℕ, ‖v‖ ≤ 2 ^ j * z := ⟨N, hv.trans hN⟩
  have hj := Nat.find_spec hex
  have hjN : Nat.find hex ≤ N := Nat.find_min' hex (hv.trans hN)
  have hstep : poisson z v ≤ 8 / z ^ 2 * (1 / 8) ^ Nat.find hex := by
    change z / radius v z ^ 3 ≤ _
    rcases h0 : Nat.find hex with _ | k
    · refine (div_le_div_of_nonneg_left hz.le (by positivity) (pow_le_pow_left₀ hz.le (heightBound v z) 3)).trans ?_
      rw [pow_zero, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hz 3]
    · have hk : 2 ^ k * z < ‖v‖ := not_le.mp (Nat.find_min hex (h0 ▸ Nat.lt_succ_self k))
      have hp : (2 ^ k * z) ^ 3 ≤ radius v z ^ 3 := pow_le_pow_left₀ (by positivity) (hk.le.trans (planeBound v z)) 3
      refine (div_le_div_of_nonneg_left hz.le (by positivity) hp).trans_eq ?_
      have h8 : (8 : ℝ) ^ k = (2 ^ k) ^ 3 := by rw [← pow_mul, mul_comm k 3, pow_mul]; norm_num
      rw [_root_.one_div_pow, mul_pow, pow_succ (8 : ℝ), h8]
      field_simp
  refine hstep.trans ?_
  refine (le_of_eq ?_).trans (Finset.single_le_sum (f := fun j : ℕ =>
    if ‖v‖ ≤ min (2 ^ j * z) d then 8 / z ^ 2 * (1 / 8 : ℝ) ^ j else 0) (fun j _ => by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hjN)))
  exact (ite_eq_left (le_min hj hv)).symm

/-- The part of the Poisson integral near a point, for a function with small means over the balls around it. -/
theorem near_le {h : Plane → ℝ} (h0 : ∀ t, 0 ≤ h t) {a : Plane} {d : ℝ} (hd : 0 < d)
    (hint : IntegrableOn h (Metric.closedBall a d)) {η : ℝ} (hη : 0 ≤ η)
    (hav : ∀ δ, 0 < δ → δ ≤ d → ∫ t in Metric.closedBall a δ, h t ≤ η * (2 * δ) ^ 2) {z : ℝ} (hz : 0 < z) :
    ∫ t in Metric.closedBall a d, poisson z (t - a) * h t ≤ 64 * η := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (d / z) (one_lt_two : (1 : ℝ) < 2)
  have hN' : d ≤ 2 ^ N * z := ((div_lt_iff₀ hz).mp hN).le
  let δ : ℕ → ℝ := fun j => min (2 ^ j * z) d
  have hδ (j : ℕ) : 0 < δ j := lt_min (by positivity) hd
  have hδd (j : ℕ) : δ j ≤ d := min_le_right _ _
  have hball (j : ℕ) : MeasurableSet (Metric.closedBall a (δ j)) := Metric.isClosed_closedBall.measurableSet
  have hi (j : ℕ) : IntegrableOn (fun t => 8 / z ^ 2 * (1 / 8) ^ j * (Metric.closedBall a (δ j)).indicator h t)
      (Metric.closedBall a d) :=
    (Integrable.indicator hint (hball j)).const_mul _
  have hle : ∫ t in Metric.closedBall a d, poisson z (t - a) * h t ≤
      ∫ t in Metric.closedBall a d, ∑ j ∈ Finset.range (N + 1),
        8 / z ^ 2 * (1 / 8) ^ j * (Metric.closedBall a (δ j)).indicator h t := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun t => mul_nonneg (poissonNonneg hz _) (h0 t))
      (integrable_finsetSum _ fun j _ => hi j)
      (ae_restrict_of_forall_mem Metric.isClosed_closedBall.measurableSet fun t ht => ?_)
    have ht' : ‖t - a‖ ≤ d := by rwa [← dist_eq_norm]
    refine (mul_le_mul_of_nonneg_right (poisson_le_sum hz hN' ht') (h0 t)).trans_eq ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : ‖t - a‖ ≤ δ j
    · rw [ite_eq_left hj, indicator_of_mem (by rwa [Metric.mem_closedBall, dist_eq_norm])]
    · rw [ite_eq_right hj, indicator_of_notMem (by rwa [Metric.mem_closedBall, dist_eq_norm]), zero_mul, mul_zero]
  refine hle.trans ?_
  rw [integral_finsetSum _ fun j _ => hi j]
  have hterm (j : ℕ) : ∫ t in Metric.closedBall a d,
      8 / z ^ 2 * (1 / 8) ^ j * (Metric.closedBall a (δ j)).indicator h t ≤ 32 * η * (1 / 2) ^ j := by
    rw [integral_const_mul, setIntegral_indicator (hball j),
      inter_eq_right.mpr (Metric.closedBall_subset_closedBall (hδd j))]
    have h2 : (2 * δ j) ^ 2 ≤ (2 * (2 ^ j * z)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg zero_le_two (hδ j).le) (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two) 2
    refine (mul_le_mul_of_nonneg_left ((hav (δ j) (hδ j) (hδd j)).trans (mul_le_mul_of_nonneg_left h2 hη))
      (by positivity)).trans_eq ?_
    have h8 : (8 : ℝ) ^ j = 2 ^ j * (2 ^ j * 2 ^ j) := by rw [← mul_pow, ← mul_pow]; norm_num
    rw [_root_.one_div_pow, _root_.one_div_pow, h8]
    field_simp
    ring
  refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_geometric_two_le (N + 1)) (by positivity)).trans_eq ?_
  ring

/-- The Poisson integral converges to the source at every Lebesgue point. -/
theorem poisson_lebesgue {F : Plane → ℝ} (hF : Integrable F) {a : Plane}
    (hL : Tendsto (fun δ => ⨍ t in Metric.closedBall a δ, |F t - F a|) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun z => 1 / (2 * π) * ∫ s, poisson z (s - a) * F s) (𝓝[>] 0) (𝓝 (F a)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d, hd, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hL.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 64 by positivity)))
  replace hd : 0 < d := hd
  have hball : MeasurableSet (Metric.closedBall a d) := Metric.isClosed_closedBall.measurableSet
  have hint : IntegrableOn (fun t => |F t - F a|) (Metric.closedBall a d) :=
    (hF.integrableOn.sub (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)).abs
  have hav : ∀ δ, 0 < δ → δ ≤ d → ∫ t in Metric.closedBall a δ, |F t - F a| ≤ ε / 64 * (2 * δ) ^ 2 := by
    intro δ hδ hδd
    have h1 : ⨍ t in Metric.closedBall a δ, |F t - F a| < ε / 64 := hsub ⟨hδ, hδd⟩
    have hv : volume.real (Metric.closedBall a δ) = (2 * δ) ^ 2 := by
      rw [Measure.real, Real.volume_pi_closedBall a hδ.le, ENNReal.toReal_ofReal (by positivity), Fintype.card_fin]
    rw [setAverage_eq, hv, smul_eq_mul, inv_mul_lt_iff₀ (by positivity)] at h1
    linarith
  let M := ∫ s, majorant F a d s
  have hm : Tendsto (fun z : ℝ => z * M) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ht.mul_const M
  filter_upwards [self_mem_nhdsWithin, hm.eventually (gt_mem_nhds hε)] with z hz hsmall
  replace hz : 0 < z := hz
  have hp := poissonIntegrable hz a
  have hw := weightedIntegrable hz hF a
  have hdiff : ∫ s, poisson z (s - a) * (F s - F a) = (∫ s, poisson z (s - a) * F s) - 2 * π * F a := by
    simp only [mul_sub]
    rw [integral_sub hw (hp.mul_const _), integral_mul_const, massAt hz]
  have hia : Integrable fun s => poisson z (s - a) * |F s - F a| := by
    have h1 := (hw.sub (hp.mul_const (F a))).abs
    refine h1.congr (Eventually.of_forall fun s => ?_)
    simp only [Pi.sub_apply]
    rw [← mul_sub, abs_mul, abs_of_nonneg (poissonNonneg hz _)]
  have hfar : ∫ s in (Metric.closedBall a d)ᶜ, poisson z (s - a) * |F s - F a| ≤ z * M := by
    have hmaj := (majorantIntegrable hF a d).const_mul z
    have hmaj0 : ∀ s, 0 ≤ z * majorant F a d s := fun s => by
      have := poissonNonneg zero_lt_one (s - a)
      unfold majorant
      positivity
    rw [← integral_const_mul]
    refine le_trans ?_ (setIntegral_le_integral (s := (Metric.closedBall a d)ᶜ) hmaj (Eventually.of_forall hmaj0))
    refine setIntegral_mono_on hia.integrableOn hmaj.integrableOn hball.compl fun s hs => ?_
    have hs' : d ≤ ‖s - a‖ := by
      rw [mem_compl_iff, Metric.mem_closedBall, not_le, dist_eq_norm] at hs
      exact hs.le
    obtain ⟨h1, h2⟩ := poissonBound hz hd hs'
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (poissonNonneg hz _)).trans ?_
    rw [mul_add]
    refine (add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg (F s)))
      (mul_le_mul_of_nonneg_right h2 (abs_nonneg (F a)))).trans_eq ?_
    unfold majorant
    ring
  have hnear := near_le (fun t => abs_nonneg (F t - F a)) hd hint (by positivity) hav hz
  have habs : |(∫ s, poisson z (s - a) * F s) - 2 * π * F a| ≤ ε + z * M := by
    rw [← hdiff]
    refine (abs_integral_le_integral_abs).trans ?_
    have he : ∀ s, |poisson z (s - a) * (F s - F a)| = poisson z (s - a) * |F s - F a| := fun s => by
      rw [abs_mul, abs_of_nonneg (poissonNonneg hz _)]
    simp only [he]
    rw [← integral_add_compl hball hia]
    linarith
  have hπ := Real.two_le_pi
  have hr : 1 / (2 * π) * (∫ s, poisson z (s - a) * F s) - F a =
      1 / (2 * π) * ((∫ s, poisson z (s - a) * F s) - 2 * π * F a) := by field_simp
  rw [Real.dist_eq, hr, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * π)), one_div, inv_mul_lt_iff₀ (by positivity)]
  have : z * M < ε := hsmall
  nlinarith

theorem lift_eq (s : Plane) (z : ℝ) : lift s z = photo s + z • zhat := by
  ext i
  fin_cases i <;> simp [lift, photo, zhat]

/-- The vertical component of the field at a Lebesgue point of the source, which is extended by zero. -/
theorem normal_of_lebesgue {U : Set Plane} (hU : MeasurableSet U) {f : Plane → ℝ} (hf : IntegrableOn f U) {s : Plane}
    (hs : s ∈ U)
    (hL : Tendsto (fun δ => ⨍ t in Metric.closedBall s δ, |U.indicator f t - U.indicator f s|) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun z => potFieldOn U f (lift s z) 2) (𝓝[>] 0) (𝓝 (f s)) := by
  have h := poisson_lebesgue ((integrable_indicator_iff hU).mpr hf) hL
  rw [indicator_of_mem hs] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [lift_eq, verticalFormula hU hf s hz]

end Decomposition

/-- **Lemma 0 (1)**, inside the corona: the potential field of a measurable part `S` of the photosphere with an integrable
vertical field is free of divergence and curl, and `∇·T_M = 0`. -/
theorem cutoutField_exact {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S) {f : (Fin 2 → ℝ) → ℝ} (hf : IntegrableOn f S) {r : Vec3}
    (hr : r ∈ corona) :
    DifferentiableAt ℝ (potFieldOn S f) r ∧ div (potFieldOn S f) r = 0 ∧ curl (potFieldOn S f) r = 0 ∧
      divMat (fun y => maxwellStress (potFieldOn S f y)) r = 0 := by
  exact lem0_1_cutout_potential_proof S hS f hf r hr

/-- **Lemma 0 (1)**, the limit from above, for a vertical field that is integrable on `Σ₀`: at every Lebesgue point of it in the interior of `Σ₀`, hence almost
everywhere on `Σ₀`, the vertical component of the potential field tends to the vertical field. -/
theorem cutoutField_normal (C : Cutout) {f : (Fin 2 → ℝ) → ℝ} (hf : IntegrableOn f C.base) :
    (∀ s ∈ interior C.base, Tendsto (fun δ => ⨍ t in Metric.closedBall s δ, |f t - f s|) (𝓝[>] 0) (𝓝 0) →
        Tendsto (fun z => potFieldOn C.base f (lift s z) 2) (𝓝[>] 0) (𝓝 (f s))) ∧
      ∀ᵐ s ∂volume.restrict C.base, Tendsto (fun z => potFieldOn C.base f (lift s z) 2) (𝓝[>] 0) (𝓝 (f s)) := by
  have hU : MeasurableSet C.base := measurableSet_Icc
  constructor
  · intro s hs hL
    refine Decomposition.normal_of_lebesgue hU hf (interior_subset hs) (hL.congr' ?_)
    obtain ⟨d, hd, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hs)
    filter_upwards [Ioc_mem_nhdsGT hd] with δ hδ
    refine setAverage_congr_fun Metric.isClosed_closedBall.measurableSet (Eventually.of_forall fun t ht => ?_)
    rw [indicator_of_mem (hsub (Metric.closedBall_subset_closedBall hδ.2 ht)), indicator_of_mem (interior_subset hs)]
  · have hF := (integrable_indicator_iff hU).mpr hf
    have hae := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hF.locallyIntegrable 1
    refine (ae_restrict_iff' hU).mpr ?_
    filter_upwards [hae] with s hs hsU
    refine Decomposition.normal_of_lebesgue hU hf hsU ?_
    refine hs (fun _ : ℝ => s) (fun δ => δ) tendsto_id ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact Metric.mem_closedBall_self (by simpa using (show (0 : ℝ) < δ from hδ).le)

namespace Decomposition

open PotentialField

theorem eucl_sq_sub_le (u v : Vec3) : eucl (u - v) ^ 2 ≤ 2 * eucl u ^ 2 + 2 * eucl v ^ 2 := by
  simp only [← dot_self_eq_eucl_sq, dotProduct, Fin.sum_univ_three, Pi.sub_apply]
  nlinarith [sq_nonneg (u 0 + v 0), sq_nonneg (u 1 + v 1), sq_nonneg (u 2 + v 2)]

theorem ofReal_eucl_sq_sub_le (u v : Vec3) : ENNReal.ofReal (eucl (u - v) ^ 2) ≤
    2 * ENNReal.ofReal (eucl u ^ 2) + 2 * ENNReal.ofReal (eucl v ^ 2) := by
  refine (ENNReal.ofReal_le_ofReal (eucl_sq_sub_le u v)).trans_eq ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

/-- Boundary values of a difference, if one of the two fields is measurable on the planes over `S`. -/
theorem hasTrace_sub {S : Set Plane} {F G : Vec3 → Vec3} {F₀ G₀ : Plane → Vec3} (hF : HasTrace S F F₀)
    (hG : HasTrace S G G₀)
    (hm : ∀ᶠ z in toPhotosphere, AEStronglyMeasurable (fun s => G (lift s z)) (volume.restrict S)) :
    HasTrace S (fun r => F r - G r) (fun s => F₀ s - G₀ s) := by
  refine ⟨hF.1.sub hG.1, ?_⟩
  have hlim := (ENNReal.Tendsto.const_mul (a := 2) hF.2 (Or.inr ENNReal.ofNat_ne_top)).add
    (ENNReal.Tendsto.const_mul (a := 2) hG.2 (Or.inr ENNReal.ofNat_ne_top))
  rw [mul_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hm] with z hz
  have hmeas : AEMeasurable (fun s => 2 * ENNReal.ofReal (eucl (G (lift s z) - G₀ s) ^ 2)) (volume.restrict S) := by
    have h1 : AEStronglyMeasurable (fun s => eucl (G (lift s z) - G₀ s) ^ 2) (volume.restrict S) :=
      (euclContinuous.pow 2).comp_aestronglyMeasurable (hz.sub hG.1)
    exact h1.aemeasurable.ennreal_ofReal.const_mul 2
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    ← lintegral_add_right' _ hmeas]
  refine lintegral_mono fun s => ?_
  have he : F (lift s z) - G (lift s z) - (F₀ s - G₀ s) = (F (lift s z) - F₀ s) - (G (lift s z) - G₀ s) := by abel
  dsimp only
  rw [he]
  exact ofReal_eucl_sq_sub_le _ _

/-! ## The splitting of the potential field, and the triangle inequality -/

/-- If `∫ |f|/(1 + |s|²)` is finite, then the integral (3) converges absolutely at each point of the corona. -/
theorem integrable_kernel_of_flux {f : Plane → ℝ} (hf : Integrable fun s : Plane => f s / (1 + s ⬝ᵥ s)) {r : Vec3}
    (hr : 0 < r 2) : Integrable fun s => f s • kernel (r - photo s) := by
  have hpos (s : Plane) : 0 < 1 + s ⬝ᵥ s := by
    simp only [dotProduct, Fin.sum_univ_two]
    nlinarith [mul_self_nonneg (s 0), mul_self_nonneg (s 1)]
  have hfm : AEStronglyMeasurable f volume := by
    have hc : Continuous fun s : Plane => 1 + s ⬝ᵥ s := by
      unfold Plane
      fun_prop
    refine (hf.aestronglyMeasurable.mul hc.aestronglyMeasurable).congr (Eventually.of_forall fun s => ?_)
    exact div_mul_cancel₀ _ (hpos s).ne'
  let K : ℝ := (1 + 2 * (r ⬝ᵥ r)) / r 2 ^ 2 + 2
  refine (hf.abs.const_mul K).mono' (hfm.smul (kernelContinuous hr).aestronglyMeasurable)
    (Eventually.of_forall fun s => ?_)
  have hv : 0 < eucl (r - photo s) := hr.trans_le (zBound r s)
  have hK : 1 + s ⬝ᵥ s ≤ K * eucl (r - photo s) ^ 2 := by
    have h1 : r 2 ^ 2 ≤ eucl (r - photo s) ^ 2 := pow_le_pow_left₀ hr.le (zBound r s) 2
    have h2 : 1 + 2 * (r ⬝ᵥ r) ≤ (1 + 2 * (r ⬝ᵥ r)) / r 2 ^ 2 * eucl (r - photo s) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left h1 (by linarith [dot_self_nonneg r])
    have h3 : s ⬝ᵥ s ≤ 2 * (r ⬝ᵥ r) + 2 * eucl (r - photo s) ^ 2 := by
      rw [← dot_self_eq_eucl_sq]
      simp only [dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, Pi.sub_apply, photo, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [sq_nonneg (2 * r 0 - s 0), sq_nonneg (2 * r 1 - s 1), sq_nonneg (r 2)]
    change _ ≤ ((1 + 2 * (r ⬝ᵥ r)) / r 2 ^ 2 + 2) * _
    linarith
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (hpos s)]
  refine (mul_le_mul_of_nonneg_left (kernelBound hv) (abs_nonneg _)).trans ?_
  rw [mul_one_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (hpos s)]
  calc |f s| * (1 + s ⬝ᵥ s) ≤ |f s| * (K * eucl (r - photo s) ^ 2) := mul_le_mul_of_nonneg_left hK (abs_nonneg _)
    _ = _ := by ring

theorem potFieldOn_split {U : Set Plane} (hU : MeasurableSet U) {f : Plane → ℝ}
    (hf : Integrable fun s : Plane => f s / (1 + s ⬝ᵥ s)) {r : Vec3} (hr : 0 < r 2) :
    potFieldOn univ f r = potFieldOn U f r + potFieldOn Uᶜ f r := by
  simp only [potential_eq]
  rw [← smul_add, integral_add_compl hU (integrable_kernel_of_flux hf hr), setIntegral_univ]

/-- The potential field of a measurable source is measurable. -/
theorem aestronglyMeasurable_potFieldOn {U : Set Plane} {f : Plane → ℝ} (hf : AEStronglyMeasurable f (volume.restrict U))
    (μ : Measure Vec3) [SFinite μ] : AEStronglyMeasurable (potFieldOn U f) μ := by
  have hd : Continuous fun q : Vec3 × Plane => q.1 - photo q.2 := continuous_fst.sub (photoContinuous.comp continuous_snd)
  have h1 : AEStronglyMeasurable (fun q : Vec3 × Plane => f q.2) (μ.prod (volume.restrict U)) := hf.comp_snd
  have h2 : AEStronglyMeasurable (fun q : Vec3 × Plane => (f q.2 / eucl (q.1 - photo q.2) ^ 3) • (q.1 - photo q.2))
      (μ.prod (volume.restrict U)) :=
    (h1.div₀ ((euclContinuous.comp hd).pow 3).aestronglyMeasurable).smul hd.aestronglyMeasurable
  exact h2.integral_prod_right'.const_smul (1 / (2 * π))

/-- The vertical field is measurable if the integral (3) converges. -/
theorem aestronglyMeasurable_of_flux {f : Plane → ℝ} (hf : Integrable fun s : Plane => f s / (1 + s ⬝ᵥ s)) :
    AEStronglyMeasurable f volume := by
  have hc : Continuous fun s : Plane => 1 + s ⬝ᵥ s := continuous_const.add (continuous_id.dotProduct continuous_id)
  refine (hf.aestronglyMeasurable.mul hc.aestronglyMeasurable).congr (Eventually.of_forall fun s => ?_)
  have h0 : 0 ≤ s ⬝ᵥ s := Finset.sum_nonneg fun i _ => mul_self_nonneg (s i)
  exact div_mul_cancel₀ _ (by positivity)

/-- Minkowski's inequality `√E(w) ≤ √E(b) + √E(e)` for `w = b + e`, where only `|b|²` and `|e|²` have to be integrable. -/
theorem sqrt_energy_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {b e w : α → Vec3}
    (hw : ∀ᵐ x ∂μ, w x = b x + e x) (hb : Integrable (fun x => b x ⬝ᵥ b x) μ)
    (he : Integrable (fun x => e x ⬝ᵥ e x) μ) : √(energy μ w) ≤ √(energy μ b) + √(energy μ e) := by
  have hA : 0 ≤ energy μ b := mul_nonneg (by positivity) (integral_nonneg fun x => dot_self_nonneg _)
  have hC : 0 ≤ energy μ e := mul_nonneg (by positivity) (integral_nonneg fun x => dot_self_nonneg _)
  have hquad (t : ℝ) (ht : 0 < t) : energy μ w ≤ (1 + t) * energy μ b + (1 + 1 / t) * energy μ e := by
    have h1 : ∫ x, w x ⬝ᵥ w x ∂μ ≤ ∫ x, ((1 + t) * (b x ⬝ᵥ b x) + (1 + 1 / t) * (e x ⬝ᵥ e x)) ∂μ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => dot_self_nonneg _)
        ((hb.const_mul _).add (he.const_mul _)) ?_
      filter_upwards [hw] with x hx
      have h2 : 0 ≤ (t • b x - e x) ⬝ᵥ (t • b x - e x) := dot_self_nonneg _
      rw [hx]
      simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, dotProduct_comm (e x) (b x)] at h2 ⊢
      have h3 : 2 * (b x ⬝ᵥ e x) ≤ t * (b x ⬝ᵥ b x) + 1 / t * (e x ⬝ᵥ e x) := by
        have h4 := div_nonneg h2 ht.le
        have h5 : (t * (t * (b x ⬝ᵥ b x) - b x ⬝ᵥ e x) - (t * (b x ⬝ᵥ e x) - e x ⬝ᵥ e x)) / t =
            t * (b x ⬝ᵥ b x) - 2 * (b x ⬝ᵥ e x) + 1 / t * (e x ⬝ᵥ e x) := by
          field_simp
          ring
        rw [h5] at h4
        linarith
      linarith
    rw [integral_add (hb.const_mul _) (he.const_mul _), integral_const_mul, integral_const_mul] at h1
    unfold energy
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    ring
  rw [Real.sqrt_le_left (by positivity)]
  set α := √(energy μ b)
  set γ := √(energy μ e)
  have hα : 0 ≤ α := Real.sqrt_nonneg _
  have hγ : 0 ≤ γ := Real.sqrt_nonneg _
  have hα2 : energy μ b = α ^ 2 := (Real.sq_sqrt hA).symm
  have hγ2 : energy μ e = γ ^ 2 := (Real.sq_sqrt hC).symm
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let η := δ / (α + γ + 1)
  have hη : 0 < η := by positivity
  have hηδ : η * (α + γ) ≤ δ := by
    have h1 : η * (α + γ + 1) = δ := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have h1 := hquad ((γ + η) / (α + η)) (by positivity)
  rw [hα2, hγ2] at h1
  have h2 : (γ + η) / (α + η) * α ^ 2 ≤ (γ + η) * α := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (add_nonneg hγ hη.le) hα) hη.le]
  have h3 : 1 / ((γ + η) / (α + η)) * γ ^ 2 ≤ (α + η) * γ := by
    rw [one_div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (add_nonneg hα hη.le) hγ) hη.le]
  nlinarith

end Decomposition

/-- **Lemma 0 (1)**, the boundary values of `b̃ = B - B_pot^{Σ₀}`: if the measurable field `B` has square-integrable boundary
values on `Σ₀`, so has `b̃`, and their vertical component is zero almost everywhere, whatever the net flux through `Σ₀` is. -/
theorem cutout_remainder_trace (C : Cutout) {B : Vec3 → Vec3} {Bobs : (Fin 2 → ℝ) → Vec3}
    (_hB : AEStronglyMeasurable B (volume.restrict C.box)) (h : HasTrace C.base B Bobs) (h₀ : MemLp Bobs 2 (volume.restrict C.base)) :
    HasTrace C.base (fun r => B r - C.pot Bobs r) (fun s => Bobs s - C.potTrace Bobs s) ∧
      ∀ᵐ s ∂volume.restrict C.base, (Bobs s - C.potTrace Bobs s) 2 = 0 := by
  have hz : MemLp (fun s => Bobs s 2) 2 (volume.restrict C.base) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).comp_memLp' h₀
  have hbase : IsCompact C.base := isCompact_Icc
  have : IsFiniteMeasure (volume.restrict C.base) := isFiniteMeasure_restrict.mpr hbase.measure_lt_top.ne
  have hint : IntegrableOn (fun s => Bobs s 2) C.base := hz.integrable one_le_two
  obtain ⟨htr, hv, -⟩ := cutout_trace C hz
  constructor
  · refine Decomposition.hasTrace_sub h htr ?_
    have h3 : ∀ᶠ z in toPhotosphere, 0 < z :=
      Eventually.filter_mono (inf_le_left : toPhotosphere ≤ 𝓝[>] 0) self_mem_nhdsWithin
    filter_upwards [h3] with z hz
    exact (Trace.potFieldOn_lift_continuous hint hz).aestronglyMeasurable
  · filter_upwards [hv] with s hs
    rw [Pi.sub_apply, hs, sub_self]

/-- **Lemma 0 (2)**, equation (4). Let the measurable field `B` have finite free energy in the half-space, measured from the potential
field of the vertical component of `B₀`; that `B₀` are the boundary values of `B` is not needed. Let `B_ext` be the potential field of
the flux outside `Σ₀`. Then `B_pot = B_pot^{Σ₀} + B_ext`. If `B_ext` has finite
energy in a measurable volume `Ω` above the photosphere, so has
`B - B_pot^{Σ₀}`, and `√E_free ≥ √E_free(Ω) ≥ max(0, √Ẽ_free(Ω) - √E_ext(Ω))`. For `Ω = Ω_B` the energy `Ẽ_free(Ω)` is
`C.freeEnergy B B₀`, and `Ω` can also be a box at a distance from the edge of `Σ₀`. -/
theorem exterior_triangle (C : Cutout) {B : Vec3 → Vec3} {B₀ : (Fin 2 → ℝ) → Vec3} (h : HasFreeEnergy B B₀) {Ω : Set Vec3}
    (hΩ : MeasurableSet Ω) (hsub : Ω ⊆ corona)
    (hext : IntegrableOn (fun r => potFieldOn C.baseᶜ (fun s => B₀ s 2) r ⬝ᵥ potFieldOn C.baseᶜ (fun s => B₀ s 2) r) Ω) :
    (∀ r ∈ corona, potField B₀ r = C.pot B₀ r + potFieldOn C.baseᶜ (fun s => B₀ s 2) r) ∧
      IntegrableOn (fun r => (B r - C.pot B₀ r) ⬝ᵥ (B r - C.pot B₀ r)) Ω ∧
      √(energy (volume.restrict Ω) fun r => B r - potField B₀ r) ≤ √(freeEnergy B B₀) ∧
      max 0 (√(energy (volume.restrict Ω) fun r => B r - C.pot B₀ r) -
          √(energy (volume.restrict Ω) (potFieldOn C.baseᶜ fun s => B₀ s 2))) ≤
        √(energy (volume.restrict Ω) fun r => B r - potField B₀ r) := by
  have hsplit : ∀ r ∈ corona, potField B₀ r = C.pot B₀ r + potFieldOn C.baseᶜ (fun s => B₀ s 2) r := fun r hr =>
    Decomposition.potFieldOn_split measurableSet_Icc h.flux hr
  have hsum : ∀ᵐ r ∂volume.restrict Ω, B r - C.pot B₀ r = (B r - potField B₀ r) + potFieldOn C.baseᶜ (fun s => B₀ s 2) r := by
    refine ae_restrict_of_forall_mem hΩ fun r hr => ?_
    rw [hsplit r (hsub hr)]
    abel
  have hf := Decomposition.aestronglyMeasurable_of_flux h.flux
  have hpot := Decomposition.aestronglyMeasurable_potFieldOn (U := univ) hf.restrict (volume.restrict Ω)
  have hout := Decomposition.aestronglyMeasurable_potFieldOn (U := C.baseᶜ) hf.restrict (volume.restrict Ω)
  have hB := h.measurable.mono_measure (Measure.restrict_mono hsub le_rfl)
  have h1 := WeakIdentity.memLp_of_dot (hB.sub hpot) (h.finite.mono_set hsub)
  have h2 := WeakIdentity.memLp_of_dot hout hext
  refine ⟨hsplit, ?_, ?_, max_le (Real.sqrt_nonneg _) ?_⟩
  · refine (integrable_dot_self (h1.add h2)).congr ?_
    filter_upwards [hsum] with r hr
    rw [hr]
    rfl
  · refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact setIntegral_mono_set h.finite (Eventually.of_forall fun r => dot_self_nonneg _) hsub.eventuallyLE
  · exact sub_le_iff_le_add.mpr (Decomposition.sqrt_energy_le hsum (h.finite.mono_set hsub) hext)

/-- **Lemma 0 (2)**, flux at a distance: if the flux outside comes from a measurable set `S` whose points have at least the distance `D > 0`
from the box, and the vertical field `B_z` is integrable on `S` with `Φ = ∫_S |B_z|`, then `|B_ext| ≤ Φ/(2π D²)` in the box and
`E_ext(Ω_B) ≤ Φ² |Ω_B|/(32 π³ D⁴)`. -/
theorem exterior_far (C : Cutout) {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S) {f : (Fin 2 → ℝ) → ℝ} (hf : IntegrableOn f S)
    {D : ℝ} (hD : 0 < D) (hd : ∀ r ∈ C.box, ∀ s ∈ S, D ≤ eucl (r - photo s)) :
    (∀ r ∈ C.box, eucl (potFieldOn S f r) ≤ (∫ s in S, |f s|) / (2 * π * D ^ 2)) ∧
      energy (volume.restrict C.box) (potFieldOn S f) ≤
        (∫ s in S, |f s|) ^ 2 * volume.real C.box / (32 * π ^ 3 * D ^ 4) := by
  exact ⟨fun r hr => lem0_2_dipole_tail_proof S hS f hf r D hD (hd r hr),
    lem0_2_ext_energy_proof C.box (Decomposition.measurableSet_box C) (Decomposition.volume_box_lt_top C) S hS f hf D hD hd⟩

namespace Decomposition

open PotentialField

/-! ## A quiet surrounding -/

/-- The profile of the annulus kernel at the height `z`, in polar coordinates. -/
theorem smul_annK_sqrt {a b z : ℝ} (ha : 0 < a) (hz : 0 < z) (hzb : z ≤ b) {y : ℝ} (hy : 0 < y) :
    y ^ (2 - 1) • annK a b √(y ^ 2 + z ^ 2) =
      (Icc √(a ^ 2 - z ^ 2) √(b ^ 2 - z ^ 2)).indicator (fun y => y / (y ^ 2 + z ^ 2)) y := by
  have hpos : 0 < y ^ 2 + z ^ 2 := by positivity
  have hb : 0 < b := hz.trans_le hzb
  have hiff : √(y ^ 2 + z ^ 2) ∈ Icc a b ↔ y ∈ Icc √(a ^ 2 - z ^ 2) √(b ^ 2 - z ^ 2) := by
    rw [mem_Icc, mem_Icc, Real.le_sqrt' ha, Real.sqrt_le_left hb.le, Real.sqrt_le_left hy.le, Real.le_sqrt' hy]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases h : √(y ^ 2 + z ^ 2) ∈ Icc a b
  · rw [annK_of_mem h, indicator_of_mem (hiff.mp h), Real.sq_sqrt hpos.le, smul_eq_mul,
      show (2 : ℕ) - 1 = 1 from rfl, pow_one, div_eq_mul_inv]
  · rw [annK, indicator_of_notMem h, indicator_of_notMem fun h' => h (hiff.mpr h'), smul_zero]

theorem eqOn_smul_annK_sqrt {a b z : ℝ} (ha : 0 < a) (hz : 0 < z) (hzb : z ≤ b) :
    EqOn (fun y : ℝ => y ^ (2 - 1) • annK a b √(y ^ 2 + z ^ 2))
      ((Icc √(a ^ 2 - z ^ 2) √(b ^ 2 - z ^ 2)).indicator fun y => y / (y ^ 2 + z ^ 2)) (Ioi 0) :=
  fun _ hy => smul_annK_sqrt ha hz hzb hy

theorem continuous_profile {z : ℝ} (hz : 0 < z) : Continuous fun y : ℝ => y / (y ^ 2 + z ^ 2) :=
  continuous_id.div (by fun_prop) fun y => by positivity

theorem integrableOn_smul_annK_sqrt {a b z : ℝ} (ha : 0 < a) (hz : 0 < z) (hzb : z ≤ b) :
    IntegrableOn (fun y : ℝ => y ^ (2 - 1) • annK a b √(y ^ 2 + z ^ 2)) (Ioi 0) := by
  rw [integrableOn_congr_fun (eqOn_smul_annK_sqrt ha hz hzb) measurableSet_Ioi]
  exact ((continuous_profile hz).continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc).integrableOn

theorem setIntegral_smul_annK_sqrt_le {a b z : ℝ} (ha : 0 < a) (hab : a ≤ b) (hz : 0 < z) (hzb : z ≤ b) :
    ∫ y in Ioi (0 : ℝ), y ^ (2 - 1) • annK a b √(y ^ 2 + z ^ 2) ≤ Real.log (b / a) := by
  have hb : 0 < b := ha.trans_le hab
  set y₁ := √(a ^ 2 - z ^ 2)
  set y₂ := √(b ^ 2 - z ^ 2)
  have hy : y₁ ≤ y₂ := Real.sqrt_le_sqrt (by nlinarith)
  have hnn : ∀ y ∈ Icc y₁ y₂, 0 ≤ y / (y ^ 2 + z ^ 2) := fun y hy =>
    div_nonneg ((Real.sqrt_nonneg _).trans hy.1) (by positivity)
  rw [setIntegral_congr_fun measurableSet_Ioi (eqOn_smul_annK_sqrt ha hz hzb)]
  refine (setIntegral_le_integral
    ((continuous_profile hz).continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc)
    (Eventually.of_forall fun y => indicator_nonneg hnn y)).trans ?_
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy]
  have hderiv : ∀ y ∈ uIcc y₁ y₂, HasDerivAt (fun y => Real.log (y ^ 2 + z ^ 2) / 2) (y / (y ^ 2 + z ^ 2)) y := by
    intro y _
    have hpos : y ^ 2 + z ^ 2 ≠ 0 := by positivity
    refine ((((hasDerivAt_pow 2 y).add_const (z ^ 2)).log hpos).div_const 2).congr_deriv ?_
    norm_num
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((continuous_profile hz).intervalIntegrable _ _)]
  have h2 : y₂ ^ 2 + z ^ 2 = b ^ 2 := by
    rw [Real.sq_sqrt (by nlinarith)]
    ring
  have h1 : a ^ 2 ≤ y₁ ^ 2 + z ^ 2 := by
    have : a ^ 2 - z ^ 2 ≤ y₁ ^ 2 := (Real.sqrt_le_left (Real.sqrt_nonneg _)).mp le_rfl
    linarith
  have h3 : Real.log (a ^ 2) ≤ Real.log (y₁ ^ 2 + z ^ 2) := Real.log_le_log (by positivity) h1
  rw [h2, Real.log_div hb.ne' ha.ne']
  rw [Real.log_pow] at h3 ⊢
  push_cast at h3 ⊢
  linarith

theorem eucl_sub_photo (r : Vec3) (s : Plane) :
    eucl (r - photo s) = √(‖(WithLp.toLp 2 (s - ![r 0, r 1]) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 + r 2 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
  simp only [eucl, photo, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
  congr 1
  simp
  ring

/-- The integral of `|r - s|⁻²` over the points `s` of the plane with `a ≤ |r - s| ≤ b` is at most `2π ln(b/a)`, at every height
of the point `r`. -/
theorem shell_integral {r : Vec3} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hr : 0 < r 2) (hrb : r 2 ≤ b) :
    Integrable (fun s : Plane => annK a b (eucl (r - photo s))) ∧
      ∫ s : Plane, annK a b (eucl (r - photo s)) ≤ 2 * π * Real.log (b / a) := by
  simp only [eucl_sub_photo]
  let g : ℝ → ℝ := fun y => annK a b √(y ^ 2 + r 2 ^ 2)
  have hmp := PiLp.volume_preserving_toLp (Fin 2)
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding
  have hE : Integrable fun x : EuclideanSpace ℝ (Fin 2) => g ‖x‖ := by
    rw [integrable_fun_norm_addHaar volume, finrank_E2]
    exact integrableOn_smul_annK_sqrt ha hr hrb
  have hI : Integrable fun t : Fin 2 → ℝ => g ‖(WithLp.toLp 2 t : EuclideanSpace ℝ (Fin 2))‖ :=
    (hmp.integrable_comp_emb hemb (g := fun x => g ‖x‖)).mpr hE
  refine ⟨hI.comp_sub_right ![r 0, r 1], ?_⟩
  change ∫ s : Fin 2 → ℝ, g ‖(WithLp.toLp 2 (s - ![r 0, r 1]) : EuclideanSpace ℝ (Fin 2))‖ ≤ _
  rw [integral_sub_right_eq_self (fun t : Fin 2 → ℝ => g ‖(WithLp.toLp 2 t : EuclideanSpace ℝ (Fin 2))‖) ![r 0, r 1],
    hmp.integral_comp hemb (fun x : EuclideanSpace ℝ (Fin 2) => g ‖x‖), integral_fun_norm_addHaar volume g, finrank_E2,
    volume_real_ball_E2, nsmul_eq_mul, smul_eq_mul]
  push_cast
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (setIntegral_smul_annK_sqrt_le ha hab hr hrb) (by positivity)

end Decomposition

/-- **Lemma 0 (2)**, a quiet surrounding: if `B_z` is integrable on a measurable set `S` with `|B_z| ≤ B_qs`, and all points of `S` have distances
between `D > 0` and `2 R ≥ D` from the points of the box, then `E_ext(Ω_B) ≤ B_qs² |Ω_B| ln²(2R/D)/(8π)`. -/
theorem exterior_quiet (C : Cutout) {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S) {f : (Fin 2 → ℝ) → ℝ} (hf : IntegrableOn f S)
    {Bqs R D : ℝ} (hD : 0 < D) (hDR : D ≤ 2 * R) (hq : ∀ s ∈ S, |f s| ≤ Bqs)
    (hd : ∀ r ∈ C.box, ∀ s ∈ S, D ≤ eucl (r - photo s) ∧ eucl (r - photo s) ≤ 2 * R) :
    energy (volume.restrict C.box) (potFieldOn S f) ≤
      1 / (8 * π) * Bqs ^ 2 * volume.real C.box * Real.log (2 * R / D) ^ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · have h0 : potFieldOn ∅ f = fun _ => 0 := by
      funext r
      simp [potFieldOn]
    rw [h0]
    simp only [energy, dotProduct_zero, integral_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (by positivity) measureReal_nonneg) (by positivity)
  have hB : 0 ≤ Bqs := (abs_nonneg _).trans (hq s₀ hs₀)
  refine (energy_le_of_eucl_le C.box (Decomposition.measurableSet_box C) (Decomposition.volume_box_lt_top C) _
    (Bqs * Real.log (2 * R / D)) fun r hr => ?_).trans_eq (by ring)
  have hr2 : 0 < r 2 := Decomposition.box_subset_corona C hr
  obtain ⟨hint, hval⟩ := Decomposition.shell_integral hD hDR hr2
    ((PotentialField.zBound r s₀).trans (hd r hr s₀ hs₀).2)
  have hg := hint.const_mul Bqs
  calc eucl (potFieldOn S f r)
      ≤ 1 / (2 * π) * ∫ s in S, |f s| / eucl (r - photo s) ^ 2 := eucl_potFieldOn_le S f r
    _ ≤ 1 / (2 * π) * ∫ s in S, Bqs * annK D (2 * R) (eucl (r - photo s)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine integral_mono_of_nonneg (Eventually.of_forall fun s => by positivity) hg.integrableOn
          (ae_restrict_of_forall_mem hS fun s hs => ?_)
        dsimp only
        rw [annK_of_mem (hd r hr s hs), ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (hq s hs) (by positivity)
    _ ≤ 1 / (2 * π) * ∫ s, Bqs * annK D (2 * R) (eucl (r - photo s)) :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral hg
          (Eventually.of_forall fun s => mul_nonneg hB (annK_nonneg _ _ _))) (by positivity)
    _ ≤ 1 / (2 * π) * (Bqs * (2 * π * Real.log (2 * R / D))) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hval hB) (by positivity)
    _ = Bqs * Real.log (2 * R / D) := by field_simp

end SolarMHSVirial

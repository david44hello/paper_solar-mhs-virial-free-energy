-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs
public import SolarMHSVirial.Main.CavityField
public import SolarMHSVirial.Proofs.Harmonic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

public section

/-!
# Theorem 1: photospheric data do not bound the free energy from above
-/

namespace SolarMHSVirial

open Matrix Real MeasureTheory Set Filter Topology

variable {g : ℝ → ℝ} {B₁ : Vec3 → Vec3} {p₁ ρ₁ : Vec3 → ℝ} {B₀ : (Fin 2 → ℝ) → Vec3} {R pamb : ℝ} {c : Vec3}

namespace Cavity

open PotentialField

/-! ### The translated ball and the translated cavity -/

/-- The ball around `c` lies at heights of at least `c 2 - R`. -/
lemma height_of_ball {r : Vec3} (hr : eucl (r - c) ≤ R) : c 2 - R ≤ r 2 := by
  have h := (abs_le.mp ((coordBound (r - c) 2).trans hr)).1
  simp only [Pi.sub_apply] at h
  linarith

lemma mem_corona_of_ball (hc : R < c 2) {r : Vec3} (hr : eucl (r - c) ≤ R) : r ∈ corona :=
  (sub_pos.mpr hc).trans_le (height_of_ball hr)

lemma outside_of_low {r : Vec3} (hr : r 2 ≤ c 2 - R) : R ≤ eucl (r - c) := by
  have h := (neg_le_abs _).trans (coordBound (r - c) 2)
  simp only [Pi.sub_apply] at h
  linarith

lemma outside_of_not_mem (hc : R < c 2) {r : Vec3} (hr : r ∉ corona) : R ≤ eucl (r - c) :=
  outside_of_low ((not_lt.mp hr).trans (sub_pos.mpr hc).le)

/-- At every point one of the two fields is zero. -/
lemma zero_or_zero (hR : 0 < R) (hB : ∀ r, eucl (r - c) < R → B₁ r = 0) (c₀ : ℝ) (r : Vec3) :
    B₁ r = 0 ∨ cavityField c₀ R (r - c) = 0 := by
  rcases lt_or_ge (eucl (r - c)) R with h | h
  · exact Or.inl (hB r h)
  · exact Or.inr (cavityField_outside c₀ hR h)

lemma maxwellStress_add {a b : Vec3} (h : a = 0 ∨ b = 0) : maxwellStress (a + b) = maxwellStress a + maxwellStress b := by
  rcases h with h | h <;> simp [h, CavityField.maxwellStress_zero]

lemma dot_add {a b : Vec3} (h : a = 0 ∨ b = 0) : (a + b) ⬝ᵥ (a + b) = a ⬝ᵥ a + b ⬝ᵥ b := by
  rcases h with h | h <;> simp [h]

lemma frob_add (M N : Mat3) (S : Fin 3 → Fin 3 → ℝ) : frob (M + N) S = frob M S + frob N S := by
  simp only [frob, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma pd_shift (φ : Vec3 → Vec3) (y : Vec3) (i j : Fin 3) : pd (fun y => φ (y + c)) y i j = pd φ (y + c) i j := by
  unfold pd
  rw [fderiv_comp_add_right]

/-- The cavity around `c` is in balance in the corona. -/
lemma shifted_balance (c₀ : ℝ) (hR : 0 < R) (hc : R < c 2) {φ : Vec3 → Vec3} (hφ : ContDiff ℝ 1 φ) :
    ∫ r in corona, frob (maxwellStress (cavityField c₀ R (r - c)) - cavityPressure c₀ R (r - c) • (1 : Mat3))
      (fun i j => pd φ r i j) = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [← integral_add_right_eq_self _ c]
    simp only [add_sub_cancel_right]
    have h := cavity_balance c₀ hR (fun y => φ (y + c)) (hφ.comp (contDiff_id.add contDiff_const))
    simpa only [pd_shift] using h
  · intro r hr
    have h := outside_of_not_mem hc hr
    simp [cavityField_outside c₀ hR h, cavityPressure_outside c₀ h, CavityField.maxwellStress_zero, frob]

lemma shifted_divFree (c₀ : ℝ) (hR : 0 < R) (hc : R < c 2) {φ : Vec3 → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∫ r in corona, ∑ j, cavityField c₀ R (r - c) j * fderiv ℝ φ r (Pi.single j 1) = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [← integral_add_right_eq_self _ c]
    simp only [add_sub_cancel_right]
    have h := cavity_divFree c₀ hR (fun y => φ (y + c)) univ isOpen_univ (subset_univ _)
      (hφ.comp (contDiff_id.add contDiff_const)).contDiffOn
    simpa only [fderiv_comp_add_right] using h
  · intro r hr
    simp [cavityField_outside c₀ hR (outside_of_not_mem hc hr)]

lemma shifted_continuous (c₀ : ℝ) (hR : 0 < R) (c : Vec3) : Continuous fun r => cavityField c₀ R (r - c) :=
  (cavityField_continuous c₀ hR).comp (continuous_id.sub continuous_const)

lemma shifted_pressure_continuous (c₀ : ℝ) (hR : 0 < R) (c : Vec3) : Continuous fun r => cavityPressure c₀ R (r - c) :=
  (cavityPressure_contDiff c₀ hR).continuous.comp (continuous_id.sub continuous_const)

/-! ### Integrability against test functions -/

lemma corona_measurable : MeasurableSet corona := measurableSet_lt measurable_const (measurable_pi_apply 2)

lemma test_integrable {f g : Vec3 → ℝ} {K : Set Vec3} (hf : ContinuousOn f corona) (hg : Continuous g) (hK : IsCompact K)
    (hs : K ⊆ corona) (h0 : ∀ r, r ∉ K → g r = 0) : IntegrableOn (fun r => f r * g r) corona := by
  have h1 : IntegrableOn (fun r => f r * g r) K := ((hf.mono hs).mul hg.continuousOn).integrableOn_compact hK
  refine ((integrableOn_iff_integrable_of_support_subset fun r hr => ?_).mp h1).integrableOn
  by_contra h
  exact hr (by simp [h0 r h])

lemma pd_continuous {φ : Vec3 → Vec3} (hφ : ContDiff ℝ 1 φ) (i j : Fin 3) : Continuous fun r => pd φ r i j :=
  (continuous_apply i).comp ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)

lemma pd_zero {φ : Vec3 → Vec3} {r : Vec3} (hr : r ∉ tsupport φ) (i j : Fin 3) : pd φ r i j = 0 := by
  simp [pd, fderiv_of_notMem_tsupport ℝ hr]

lemma frob_integrable {N : Vec3 → Mat3} (hN : ∀ i j, ContinuousOn (fun r => N r i j) corona) {φ : Vec3 → Vec3}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ corona) :
    IntegrableOn (fun r => frob (N r) (fun i j => pd φ r i j)) corona :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    test_integrable (hN i j) (pd_continuous hφ i j) hc hs fun _ hr => pd_zero hr i j

lemma stress_continuousOn {B : Vec3 → Vec3} {S : Set Vec3} (hB : ContinuousOn B S) (i j : Fin 3) :
    ContinuousOn (fun r => maxwellStress (B r) i j) S := by
  have hk : ∀ k, ContinuousOn (fun r => B r k) S := continuousOn_pi.mp hB
  simp only [maxwellStress_apply, Fin.sum_univ_three]
  fun_prop

lemma total_continuousOn {B : Vec3 → Vec3} {p : Vec3 → ℝ} {S : Set Vec3} (hB : ContinuousOn B S) (hp : ContinuousOn p S)
    (i j : Fin 3) : ContinuousOn (fun r => (maxwellStress (B r) - p r • (1 : Mat3)) i j) S := by
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact (stress_continuousOn hB i j).sub (hp.mul continuousOn_const)

/-! ### The equilibrium with the cavity -/

lemma trace_add (c₀ : ℝ) (hR : 0 < R) (hc : R < c 2) {S : Set (Fin 2 → ℝ)} (h : HasTrace S B₁ B₀) :
    HasTrace S (fun r => B₁ r + cavityField c₀ R (r - c)) B₀ := by
  refine ⟨h.1, h.2.congr' ?_⟩
  have hz : ∀ᶠ z in toPhotosphere, z < c 2 - R :=
    ((eventually_lt_nhds (sub_pos.mpr hc)).filter_mono nhdsWithin_le_nhds).filter_mono inf_le_left
  filter_upwards [hz] with z hz
  refine lintegral_congr fun s => ?_
  have h1 : cavityField c₀ R (lift s z - c) = 0 := cavityField_outside c₀ hR (outside_of_low (by simpa [lift] using hz.le))
  simp only [h1, add_zero]

lemma add_mhs (h : IsCoronalEquilibrium g B₁ p₁ ρ₁ B₀) (hR : 0 < R) (hc : R < c 2)
    (hB : ∀ r, eucl (r - c) < R → B₁ r = 0) (c₀ : ℝ) :
    IsMHS corona g (fun r => B₁ r + cavityField c₀ R (r - c)) (fun r => p₁ r + cavityPressure c₀ R (r - c)) ρ₁ := by
  have hBc := (shifted_continuous c₀ hR c).continuousOn (s := corona)
  have hpc := (shifted_pressure_continuous c₀ hR c).continuousOn (s := corona)
  have hB₂ := h.field_continuous.add hBc
  have hp₂ := h.pressure_continuous.add hpc
  refine ⟨hB₂.aestronglyMeasurable corona_measurable, fun φ hφ hcφ hs => ?_, ⟨fun i j => ?_, ?_, h.mhs.balanced.weight,
    fun φ hφ hcφ hs => ?_⟩⟩
  · have hI : ∀ B : Vec3 → Vec3, ContinuousOn B corona →
        IntegrableOn (fun r => ∑ j, B r j * fderiv ℝ φ r (Pi.single j 1)) corona := fun B hB =>
      integrable_finsetSum _ fun j _ => test_integrable (continuousOn_pi.mp hB j)
        ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const) hcφ hs
        fun r hr => by simp [fderiv_of_notMem_tsupport ℝ hr]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [integral_add (hI _ h.field_continuous) (hI _ hBc), h.mhs.divFree φ hφ hcφ hs, shifted_divFree c₀ hR hc hφ, add_zero]
  · exact (stress_continuousOn hB₂ i j).locallyIntegrableOn corona_measurable
  · exact hp₂.locallyIntegrableOn corona_measurable
  · have hN : ∀ r, maxwellStress (B₁ r + cavityField c₀ R (r - c)) - (p₁ r + cavityPressure c₀ R (r - c)) • (1 : Mat3) =
        (maxwellStress (B₁ r) - p₁ r • (1 : Mat3)) +
          (maxwellStress (cavityField c₀ R (r - c)) - cavityPressure c₀ R (r - c) • (1 : Mat3)) := by
      intro r
      rw [maxwellStress_add (zero_or_zero hR hB c₀ r), add_smul]
      abel
    simp only [hN, frob_add]
    rw [integral_add (frob_integrable (total_continuousOn h.field_continuous h.pressure_continuous) hφ hcφ hs)
      (frob_integrable (total_continuousOn hBc hpc) hφ hcφ hs), shifted_balance c₀ hR hc hφ, add_zero]
    exact h.mhs.balanced.balance φ hφ hcφ hs

lemma shifted_sq_integrable (c₀ : ℝ) (hR : 0 < R) (c : Vec3) :
    Integrable fun r => cavityField c₀ R (r - c) ⬝ᵥ cavityField c₀ R (r - c) :=
  (cavityField_sq_integrable c₀ hR).comp_sub_right c

lemma add_equilibrium (h : IsCoronalEquilibrium g B₁ p₁ ρ₁ B₀) (hR : 0 < R) (hc : R < c 2)
    (hB : ∀ r, eucl (r - c) < R → B₁ r = 0) (hp : ∀ r, eucl (r - c) < R → pamb ≤ p₁ r) {c₀ : ℝ}
    (hamb : ∀ y, -cavityPressure c₀ R y < pamb) :
    IsCoronalEquilibrium g (fun r => B₁ r + cavityField c₀ R (r - c)) (fun r => p₁ r + cavityPressure c₀ R (r - c)) ρ₁
      B₀ where
  mhs := add_mhs h hR hc hB c₀
  finite_energy := by
    simp only [dot_add (zero_or_zero hR hB c₀ _)]
    exact h.finite_energy.add (shifted_sq_integrable c₀ hR c).integrableOn
  field_continuous := h.field_continuous.add (shifted_continuous c₀ hR c).continuousOn
  pressure_continuous := h.pressure_continuous.add (shifted_pressure_continuous c₀ hR c).continuousOn
  pressure_pos := by
    intro r hr
    rcases lt_or_ge (eucl (r - c)) R with h1 | h1
    · linarith [hp r h1, hamb (r - c)]
    · simpa [cavityPressure_outside c₀ h1] using h.pressure_pos r hr
  trace := fun S hS => trace_add c₀ hR hc (h.trace S hS)

/-! ### The potential field and the cavity are orthogonal -/

/-- The kernel `v/|v|³` is the gradient of `-1/|v|`. -/
lemma inv_eucl_hasFDerivAt {v : Vec3} (hv : 0 < eucl v) :
    HasFDerivAt (fun x : Vec3 => -(eucl x)⁻¹) ((eucl v ^ 3)⁻¹ • projection v) v := by
  have hs : HasFDerivAt (fun x : Vec3 => x ⬝ᵥ x) ((2 : ℝ) • projection v) v := by
    let L := fun i => (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)
    have h (i : Fin 3) : HasFDerivAt (fun x : Vec3 => x i * x i) (v i • L i + v i • L i) v :=
      (L i).hasFDerivAt.mul (L i).hasFDerivAt
    simpa only [dotProduct, projection, L, two_smul, Finset.sum_add_distrib] using
      HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)
  have hpos : 0 < v ⬝ᵥ v := by rw [← sqEucl]; positivity
  refine ((hasDerivAt_inv hv.ne').comp_hasFDerivAt v (hs.sqrt hpos.ne')).neg.congr_fderiv ?_
  ext u
  simp only [_root_.neg_apply, _root_.smul_apply, smul_eq_mul]
  unfold eucl at *
  field_simp

lemma kernel_orthogonal (c₀ : ℝ) (hR : 0 < R) (hc : R < c 2) (s : Plane) :
    ∫ r, kernel (r - photo s) ⬝ᵥ cavityField c₀ R (r - c) = 0 := by
  rw [← integral_add_right_eq_self _ c]
  have hU : IsOpen {y : Vec3 | 0 < y 2 + c 2} := isOpen_lt continuous_const ((continuous_apply 2).add continuous_const)
  have hpos : ∀ y : Vec3, 0 < y 2 + c 2 → 0 < eucl (y + (c - photo s)) := by
    intro y hy
    have h := zBound (y + c) s
    rw [add_sub_assoc] at h
    exact lt_of_lt_of_le hy h
  have hball : {y | eucl y ≤ R} ⊆ {y : Vec3 | 0 < y 2 + c 2} := by
    intro y hy
    have h := mem_corona_of_ball (r := y + c) hc (by simpa using hy)
    exact h
  have h := cavity_divFree c₀ hR (fun y => -(eucl (y + (c - photo s)))⁻¹) _ hU hball (by
    intro y hy
    have h1 : ContDiffAt ℝ 1 (fun y : Vec3 => (y + (c - photo s)) ⬝ᵥ (y + (c - photo s))) y :=
      ((CavityField.dot_self_contDiff.of_le (by simp)).comp (contDiff_id.add contDiff_const)).contDiffAt
    have h2 : 0 < (y + (c - photo s)) ⬝ᵥ (y + (c - photo s)) := by
      rw [← sqEucl]
      exact pow_pos (hpos y hy) 2
    exact ((h1.sqrt h2.ne').inv (hpos y hy).ne').neg.contDiffWithinAt)
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [add_sub_cancel_right, add_sub_assoc]
  rcases le_or_gt (eucl y) R with hy | hy
  · have h1 := (inv_eucl_hasFDerivAt (hpos y (hball hy))).comp y ((hasFDerivAt_id y).add_const (c - photo s))
    have h2 : fderiv ℝ (fun y => -(eucl (y + (c - photo s)))⁻¹) y =
        (eucl (y + (c - photo s)) ^ 3)⁻¹ • projection (y + (c - photo s)) := by
      have h3 := h1.fderiv
      simp only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] at h3
      exact h3
    simp only [h2, _root_.smul_apply, projection_apply, dotProduct_single, mul_one, smul_eq_mul]
    simp only [dotProduct, kernel, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · simp [cavityField_outside c₀ hR hy.le]

/-- On the ball around `c` the kernel decays like `1/(1 + |s|²)`. -/
lemma weight_le (hc : R < c 2) :
    ∃ C, 0 ≤ C ∧ ∀ r, eucl (r - c) ≤ R → ∀ s : Plane, 1 + s ⬝ᵥ s ≤ C * eucl (r - photo s) ^ 2 := by
  have hd : 0 < c 2 - R := sub_pos.mpr hc
  set A : ℝ := 1 + 8 * R ^ 2 + 4 * c 0 ^ 2 + 4 * c 1 ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨2 + A / (c 2 - R) ^ 2, by positivity, fun r hr s => ?_⟩
  have h0 := sq_le_sq' (abs_le.mp ((coordBound (r - c) 0).trans hr)).1 (abs_le.mp ((coordBound (r - c) 0).trans hr)).2
  have h1 := sq_le_sq' (abs_le.mp ((coordBound (r - c) 1).trans hr)).1 (abs_le.mp ((coordBound (r - c) 1).trans hr)).2
  have h2 : A ≤ A / (c 2 - R) ^ 2 * r 2 ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le (height_of_ball hr) 2) hA0
  have h3 : 0 ≤ A / (c 2 - R) ^ 2 := by positivity
  have h4 : eucl (r - photo s) ^ 2 = (r 0 - s 0) ^ 2 + (r 1 - s 1) ^ 2 + r 2 ^ 2 := by
    rw [sqEucl]
    simp [dotProduct, Fin.sum_univ_three, photo, sq]
  simp only [Pi.sub_apply] at h0 h1
  rw [h4]
  simp only [dotProduct, Fin.sum_univ_two]
  have h5 := mul_nonneg h3 (sq_nonneg (r 0 - s 0))
  have h6 := mul_nonneg h3 (sq_nonneg (r 1 - s 1))
  nlinarith [sq_nonneg (2 * r 0 - s 0), sq_nonneg (2 * r 1 - s 1), sq_nonneg (r 0 - 2 * c 0), sq_nonneg (r 1 - 2 * c 1),
    sq_nonneg (r 2)]

lemma kernel_weight {C : ℝ} {r : Vec3} {s : Plane} (hr : 0 < r 2) (hC : 1 + s ⬝ᵥ s ≤ C * eucl (r - photo s) ^ 2) :
    ‖kernel (r - photo s)‖ ≤ C / (1 + s ⬝ᵥ s) := by
  have h1 : 0 < eucl (r - photo s) := hr.trans_le (zBound r s)
  have h2 : 0 ≤ s ⬝ᵥ s := Finset.sum_nonneg fun i _ => mul_self_nonneg (s i)
  refine (kernelBound h1).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact hC

lemma flux_measurable (hf : Integrable fun s : Plane => B₀ s 2 / (1 + s ⬝ᵥ s)) :
    AEStronglyMeasurable (fun s => B₀ s 2) volume := by
  have hw : Continuous fun s : Plane => 1 + s ⬝ᵥ s := continuous_const.add (continuous_id.dotProduct continuous_id)
  refine (hf.aestronglyMeasurable.mul hw.aestronglyMeasurable).congr (Eventually.of_forall fun s => ?_)
  have h2 : 0 ≤ s ⬝ᵥ s := Finset.sum_nonneg fun i _ => mul_self_nonneg (s i)
  exact div_mul_cancel₀ _ (by positivity)

/-- The integrand of the cross term. -/
noncomputable def cross (B₀ : (Fin 2 → ℝ) → Vec3) (c₀ R : ℝ) (c r : Vec3) (s : Plane) : ℝ :=
  B₀ s 2 * (kernel (r - photo s) ⬝ᵥ cavityField c₀ R (r - c))

lemma kernel_measurable : Measurable kernel := ((euclContinuous.pow 3).measurable.inv).smul measurable_id

lemma cross_integrable (hf : Integrable fun s : Plane => B₀ s 2 / (1 + s ⬝ᵥ s)) (c₀ : ℝ) (hR : 0 < R) (hc : R < c 2) :
    Integrable (Function.uncurry (cross B₀ c₀ R c)) (volume.prod volume) := by
  obtain ⟨C, hC0, hC⟩ := weight_le (R := R) hc
  have ha : Integrable fun r => 3 * C * eucl (cavityField c₀ R (r - c)) := by
    have h1 : Integrable fun y => eucl (cavityField c₀ R y) :=
      (euclContinuous.comp (cavityField_continuous c₀ hR)).integrable_of_hasCompactSupport
        (CavityField.compactSupport_of_outside (R := R) fun y hy => by simp [cavityField_outside c₀ hR hy, eucl])
    exact (h1.comp_sub_right c).const_mul _
  refine (ha.mul_prod hf.abs).mono' ?_ (Eventually.of_forall ?_)
  · have h1 : Measurable fun z : Vec3 × Plane => kernel (z.1 - photo z.2) :=
      kernel_measurable.comp (measurable_fst.sub (photoContinuous.measurable.comp measurable_snd))
    have h2 : Measurable fun z : Vec3 × Plane => cavityField c₀ R (z.1 - c) :=
      (shifted_continuous c₀ hR c).measurable.comp measurable_fst
    have h3 : Measurable fun z : Vec3 × Plane => kernel (z.1 - photo z.2) ⬝ᵥ cavityField c₀ R (z.1 - c) :=
      Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp h1).mul ((measurable_pi_apply i).comp h2)
    exact (flux_measurable hf).comp_snd.mul h3.aestronglyMeasurable
  · rintro ⟨r, s⟩
    simp only [Function.uncurry, cross, norm_mul, Real.norm_eq_abs]
    rcases le_or_gt (eucl (r - c)) R with hr | hr
    · have h1 := dotBound (cavityField c₀ R (r - c)) (kernel (r - photo s))
      rw [dotProduct_comm] at h1
      have h2 := kernel_weight (mem_corona_of_ball hc hr) (hC r hr s)
      have h3 : 0 ≤ s ⬝ᵥ s := Finset.sum_nonneg fun i _ => mul_self_nonneg (s i)
      have h4 : 0 ≤ eucl (cavityField c₀ R (r - c)) := Real.sqrt_nonneg _
      calc |B₀ s 2| * |kernel (r - photo s) ⬝ᵥ cavityField c₀ R (r - c)|
          ≤ |B₀ s 2| * (3 * eucl (cavityField c₀ R (r - c)) * (C / (1 + s ⬝ᵥ s))) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (abs_nonneg _)
        _ = 3 * C * eucl (cavityField c₀ R (r - c)) * |B₀ s 2 / (1 + s ⬝ᵥ s)| := by
            rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 1 + s ⬝ᵥ s)]
            ring
    · simp [cavityField_outside c₀ hR hr.le, eucl]

/-- `2π B_pot · δB` is the integral of the cross term over the photosphere. -/
lemma cross_integral (hf : Integrable fun s : Plane => B₀ s 2 / (1 + s ⬝ᵥ s)) (c₀ : ℝ) (hR : 0 < R) (hc : R < c 2) (r : Vec3) :
    potField B₀ r ⬝ᵥ cavityField c₀ R (r - c) = 1 / (2 * π) * ∫ s, cross B₀ c₀ R c r s := by
  rcases le_or_gt (eucl (r - c)) R with hr | hr
  · obtain ⟨C, hC0, hC⟩ := weight_le (R := R) hc
    have hr2 : 0 < r 2 := mem_corona_of_ball hc hr
    have hI : Integrable fun s => B₀ s 2 • kernel (r - photo s) := by
      refine (hf.abs.mul_const C).mono' ((flux_measurable hf).smul (kernelContinuous hr2).aestronglyMeasurable)
        (Eventually.of_forall fun s => ?_)
      have h3 : 0 ≤ s ⬝ᵥ s := Finset.sum_nonneg fun i _ => mul_self_nonneg (s i)
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ 1 + s ⬝ᵥ s), div_mul_eq_mul_div,
        mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (kernel_weight hr2 (hC r hr s)) (abs_nonneg _)
    have h1 := (projection (cavityField c₀ R (r - c))).integral_comp_comm hI
    simp only [projection_apply, dotProduct_smul, smul_eq_mul] at h1
    rw [potField, potential_eq, Measure.restrict_univ, smul_dotProduct, dotProduct_comm, ← h1, smul_eq_mul]
    simp only [cross, dotProduct_comm]
  · simp [cross, cavityField_outside c₀ hR hr.le]

lemma potField_cross (hf : Integrable fun s : Plane => B₀ s 2 / (1 + s ⬝ᵥ s)) (c₀ : ℝ) (hR : 0 < R) (hc : R < c 2) :
    Integrable (fun r => potField B₀ r ⬝ᵥ cavityField c₀ R (r - c)) ∧
      ∫ r in corona, potField B₀ r ⬝ᵥ cavityField c₀ R (r - c) = 0 := by
  have hI := cross_integrable hf c₀ hR hc
  refine ⟨?_, ?_⟩
  · simp only [cross_integral hf c₀ hR hc]
    exact hI.integral_prod_left.const_mul _
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => by
      simp [cavityField_outside c₀ hR (outside_of_not_mem hc hr)]]
    simp only [cross_integral hf c₀ hR hc]
    rw [integral_const_mul, integral_integral_swap hI]
    simp only [cross, integral_const_mul, kernel_orthogonal c₀ hR hc, mul_zero, integral_zero]

/-! ### The free energy -/

lemma sq_expand (hR : 0 < R) (hB : ∀ r, eucl (r - c) < R → B₁ r = 0) (c₀ : ℝ) (r : Vec3) :
    (B₁ r + cavityField c₀ R (r - c) - potField B₀ r) ⬝ᵥ (B₁ r + cavityField c₀ R (r - c) - potField B₀ r) =
      (B₁ r - potField B₀ r) ⬝ᵥ (B₁ r - potField B₀ r) + cavityField c₀ R (r - c) ⬝ᵥ cavityField c₀ R (r - c) +
        -2 * (potField B₀ r ⬝ᵥ cavityField c₀ R (r - c)) := by
  rcases zero_or_zero hR hB c₀ r with h | h
  · simp only [h, zero_add, sub_dotProduct, dotProduct_sub, zero_dotProduct, dotProduct_zero,
      dotProduct_comm (cavityField c₀ R (r - c)) (potField B₀ r)]
    ring
  · simp [h]

lemma add_freeEnergy (hE : HasFreeEnergy B₁ B₀) (hR : 0 < R) (hc : R < c 2) (hB : ∀ r, eucl (r - c) < R → B₁ r = 0)
    (c₀ : ℝ) :
    HasFreeEnergy (fun r => B₁ r + cavityField c₀ R (r - c)) B₀ ∧
      freeEnergy (fun r => B₁ r + cavityField c₀ R (r - c)) B₀ = freeEnergy B₁ B₀ + energy volume (cavityField c₀ R) := by
  obtain ⟨h1, h2⟩ := potField_cross hE.flux c₀ hR hc
  have h3 := (shifted_sq_integrable c₀ hR c).integrableOn (s := corona)
  have h4 : ∫ r in corona, cavityField c₀ R (r - c) ⬝ᵥ cavityField c₀ R (r - c) =
      ∫ y, cavityField c₀ R y ⬝ᵥ cavityField c₀ R y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => by
      simp [cavityField_outside c₀ hR (outside_of_not_mem hc hr)]]
    exact integral_sub_right_eq_self (fun y => cavityField c₀ R y ⬝ᵥ cavityField c₀ R y) c
  have h5 : IntegrableOn (fun r => (B₁ r - potField B₀ r) ⬝ᵥ (B₁ r - potField B₀ r) +
      cavityField c₀ R (r - c) ⬝ᵥ cavityField c₀ R (r - c)) corona := hE.finite.add h3
  have h6 := (h1.integrableOn (s := corona)).const_mul (-2)
  have h7 : AEStronglyMeasurable (fun r => cavityField c₀ R (r - c)) (volume.restrict corona) :=
    ((cavityField_lipschitz c₀ hR).choose_spec.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  refine ⟨⟨hE.measurable.add h7, hE.flux, ?_⟩, ?_⟩
  · simp only [sq_expand hR hB]
    exact h5.add h6
  · simp only [freeEnergy, energy, sq_expand hR hB]
    rw [integral_add h5 h6, integral_add hE.finite h3, integral_const_mul, h2, h4]
    ring

/-! ### The bound by the ambient pressure -/

lemma ball_volume (hR : 0 < R) : volume.real {y : Vec3 | eucl y < R} = 4 / 3 * π * R ^ 3 := by
  have he : {y : Vec3 | eucl y < R} = WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R := by
    ext y
    simp [eucl_eq_norm]
  rw [Measure.real, he, (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet,
    EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
    ENNReal.toReal_ofReal (by positivity)]
  ring

lemma ball_isOpen (R : ℝ) : IsOpen {y : Vec3 | eucl y < R} := isOpen_lt euclContinuous continuous_const

lemma ball_finite (R : ℝ) : volume {y : Vec3 | eucl y < R} ≠ ⊤ :=
  (measure_mono_top (fun _ (hy : eucl _ < R) => hy.le)).mt (CavityField.ball_isCompact R).measure_ne_top

lemma energy_le (hR : 0 < R) {c₀ : ℝ} (hamb : ∀ y, -cavityPressure c₀ R y < pamb) :
    energy volume (cavityField c₀ R) ≤ 4 * π * pamb * R ^ 3 := by
  have h1 : ∫ y, -cavityPressure c₀ R y ≤ ∫ y, {y : Vec3 | eucl y < R}.indicator (fun _ => pamb) y := by
    refine integral_mono (cavityPressure_integrable c₀ hR).neg
      ((integrable_indicator_iff (ball_isOpen R).measurableSet).mpr (integrableOn_const (ball_finite R))) fun y => ?_
    by_cases hy : eucl y < R
    · simpa [indicator, hy] using (hamb y).le
    · simp [indicator, hy, cavityPressure_outside c₀ (not_lt.mp hy)]
  rw [integral_indicator (ball_isOpen R).measurableSet, setIntegral_const, ball_volume hR, integral_neg, smul_eq_mul] at h1
  rw [cavity_virial c₀ hR]
  linarith

lemma energy_pos (hR : 0 < R) {c₀ : ℝ} (hc₀ : c₀ ≠ 0) : 0 < energy volume (cavityField c₀ R) := by
  obtain ⟨κ, hκ, h⟩ := cavity_energy
  rw [h c₀ R hR]
  positivity

/-! ### A uniform pressure may be added -/

/-- The integral of the divergence of a test function is zero. -/
lemma integral_pd {φ : Vec3 → Vec3} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ corona) (i : Fin 3) :
    IntegrableOn (fun r => pd φ r i i) corona ∧ ∫ r in corona, pd φ r i i = 0 := by
  have hz : ∀ r, r ∉ tsupport φ → pd φ r i i = 0 := fun r hr => pd_zero hr i i
  have hI : Integrable fun r => pd φ r i i :=
    (pd_continuous hφ i i).integrable_of_hasCompactSupport (HasCompactSupport.intro hc hz)
  refine ⟨hI.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => hz r fun h => hr (hs h)]
  have hφi : ContDiff ℝ 1 fun y => φ y i := contDiff_pi.mp hφ i
  have hpd : ∀ r, pd φ r i i = 1 * fderiv ℝ (fun y => φ y i) r (Pi.single i 1) := by
    intro r
    rw [(hasFDerivAt_pi'.mp (hφ.differentiable one_ne_zero r).hasFDerivAt i).fderiv, one_mul]
    rfl
  have hφI : Integrable fun y => φ y i := hφi.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro hc fun r hr => by simp [image_eq_zero_of_notMem_tsupport hr])
  simp only [hpd] at hI ⊢
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := fun _ => (1 : ℝ)) (by simp) hI (by simpa using hφI)
    (fun _ _ => differentiableAt_const _) (fun x _ => hφi.differentiable one_ne_zero x)]
  simp

lemma add_pressure (h : IsCoronalEquilibrium g B₁ p₁ ρ₁ B₀) {q : ℝ} (hq : 0 ≤ q) :
    IsCoronalEquilibrium g B₁ (fun r => p₁ r + q) ρ₁ B₀ where
  mhs := by
    refine ⟨h.mhs.measurable, h.mhs.divFree, h.mhs.balanced.stress,
      (h.pressure_continuous.add continuousOn_const).locallyIntegrableOn corona_measurable, h.mhs.balanced.weight,
      fun φ hφ hcφ hs => ?_⟩
    have h1 : ∀ r, frob (maxwellStress (B₁ r) - (p₁ r + q) • (1 : Mat3)) (fun i j => pd φ r i j) =
        frob (maxwellStress (B₁ r) - p₁ r • (1 : Mat3)) (fun i j => pd φ r i j) + -q * ∑ i, pd φ r i i := by
      intro r
      simp [frob, Matrix.one_apply, Fin.sum_univ_three]
      ring
    have h2 := integrable_finsetSum Finset.univ fun i _ => (integral_pd hφ hcφ hs i).1
    simp only [h1]
    rw [integral_add (frob_integrable (total_continuousOn h.field_continuous h.pressure_continuous) hφ hcφ hs)
      (h2.const_mul _), integral_const_mul, integral_finsetSum _ fun i _ => (integral_pd hφ hcφ hs i).1,
      Finset.sum_eq_zero fun i _ => (integral_pd hφ hcφ hs i).2, mul_zero, add_zero]
    exact h.mhs.balanced.balance φ hφ hcφ hs
  finite_energy := h.finite_energy
  field_continuous := h.field_continuous
  pressure_continuous := h.pressure_continuous.add continuousOn_const
  pressure_pos := fun r hr => add_pos_of_pos_of_nonneg (h.pressure_pos r hr) hq
  trace := h.trace

end Cavity

/-- **Theorem 1.** Let `(B₁, p₁, ρ₁)` be an equilibrium in the half-space with continuous field and pressure, positive pressure, finite energy, finite free
energy and the photospheric values `B₀`, whose field vanishes and whose pressure is at least `p_amb` in the ball of radius `R` around `c`, strictly above the photosphere. For
every `c₀ ≠ 0` with `-δp < p_amb`, the field `B₂ = B₁ + δB` with the pressure `p₂ = p₁ + δp` and the same density is an
equilibrium of the same kind with the same photospheric values `B₀`. The added field is Lipschitz continuous and vanishes outside the
ball, so there is no current sheet on the sphere. The free energy grows by the energy of the cavity, `E_cav = -3 ∫ δp ≤ 4π p_amb R³`. -/
theorem cavity_equilibrium (h : IsCoronalEquilibrium g B₁ p₁ ρ₁ B₀) (hE : HasFreeEnergy B₁ B₀) (hR : 0 < R)
    (hc : R < c 2) (hB : ∀ r, eucl (r - c) < R → B₁ r = 0) (hp : ∀ r, eucl (r - c) < R → pamb ≤ p₁ r) {c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    (hamb : ∀ y, -cavityPressure c₀ R y < pamb) :
    IsCoronalEquilibrium g (fun r => B₁ r + cavityField c₀ R (r - c)) (fun r => p₁ r + cavityPressure c₀ R (r - c)) ρ₁
        B₀ ∧
      HasFreeEnergy (fun r => B₁ r + cavityField c₀ R (r - c)) B₀ ∧
      (∃ K, LipschitzWith K (cavityField c₀ R)) ∧
      (∀ y, R ≤ eucl y → cavityField c₀ R y = 0 ∧ cavityPressure c₀ R y = 0) ∧
      freeEnergy (fun r => B₁ r + cavityField c₀ R (r - c)) B₀ = freeEnergy B₁ B₀ + energy volume (cavityField c₀ R) ∧
      0 < energy volume (cavityField c₀ R) ∧
      energy volume (cavityField c₀ R) = -3 * ∫ y, cavityPressure c₀ R y ∧
      energy volume (cavityField c₀ R) ≤ 4 * π * pamb * R ^ 3 := by
  obtain ⟨h1, h2⟩ := Cavity.add_freeEnergy hE hR hc hB c₀
  exact ⟨Cavity.add_equilibrium h hR hc hB hp hamb, h1, cavityField_lipschitz c₀ hR,
    fun y hy => ⟨cavityField_outside c₀ hR hy, cavityPressure_outside c₀ hy⟩, h2, Cavity.energy_pos hR hc₀,
    cavity_virial c₀ hR, Cavity.energy_le hR hamb⟩

/-- **Theorem 1**, the dependence on the amplitude and the radius: `E_cav = κ c₀² R⁷` with a positive number `κ`. -/
theorem cavityEnergy_scaling :
    ∃ κ > 0, ∀ c₀ R : ℝ, 0 < R → energy volume (cavityField c₀ R) = κ * c₀ ^ 2 * R ^ 7 := by
  exact cavity_energy

/-- **Theorem 1**, no upper bound: start from an equilibrium in the half-space with continuous field and pressure, positive
pressure, finite energy and finite free energy, whose field vanishes in a
ball strictly above the photosphere. If a uniform pressure may be added, there are equilibria with the same photospheric values
`B₀` and with free energy above any given number `M`. They differ from the first equilibrium only in the ball, apart from the
uniform pressure. -/
theorem freeEnergy_unbounded (h : IsCoronalEquilibrium g B₁ p₁ ρ₁ B₀) (hE : HasFreeEnergy B₁ B₀) (hR : 0 < R) (hc : R < c 2)
    (hB : ∀ r, eucl (r - c) < R → B₁ r = 0) (M : ℝ) :
    ∃ (B₂ : Vec3 → Vec3) (p₂ : Vec3 → ℝ), IsCoronalEquilibrium g B₂ p₂ ρ₁ B₀ ∧ HasFreeEnergy B₂ B₀ ∧
      (∃ q ≥ 0, ∀ r, R ≤ eucl (r - c) → B₂ r = B₁ r ∧ p₂ r = p₁ r + q) ∧ M < freeEnergy B₂ B₀ := by
  obtain ⟨κ, hκ, hen⟩ := cavity_energy
  have hk : 0 < κ * R ^ 7 := by positivity
  set c₀ : ℝ := 1 + |M - freeEnergy B₁ B₀| / (κ * R ^ 7) with hc₀
  have h1 : 1 ≤ c₀ := by
    rw [hc₀]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨C, hC⟩ := (CavityField.compactSupport_of_outside (R := R) fun _ hy =>
    cavityPressure_outside c₀ hy).exists_bound_of_continuous (cavityPressure_contDiff c₀ hR).continuous
  have hq : 0 ≤ |C| + 1 := by positivity
  have hamb : ∀ y, -cavityPressure c₀ R y < |C| + 1 := by
    intro y
    have h2 := (neg_le_abs _).trans (hC y)
    linarith [le_abs_self C]
  obtain ⟨h2, h3, -, h4, h5, -⟩ := cavity_equilibrium (pamb := |C| + 1) (Cavity.add_pressure h hq) hE hR hc hB
    (fun r hr => le_add_of_nonneg_left (h.pressure_pos r (Cavity.mem_corona_of_ball hc hr.le)).le) (by linarith) hamb
  refine ⟨_, _, h2, h3, ⟨|C| + 1, hq, fun r hr => ?_⟩, ?_⟩
  · simp [(h4 _ hr).1, (h4 _ hr).2]
  · rw [h5, hen c₀ R hR]
    have h6 : κ * R ^ 7 * c₀ = κ * R ^ 7 + |M - freeEnergy B₁ B₀| := by
      rw [hc₀]
      field_simp
    have h7 : κ * R ^ 7 * c₀ ≤ κ * c₀ ^ 2 * R ^ 7 := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hk.le (by linarith : 0 ≤ c₀))]
    linarith [le_abs_self (M - freeEnergy B₁ B₀)]

end SolarMHSVirial

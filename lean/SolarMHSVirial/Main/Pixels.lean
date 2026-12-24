-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs
public import SolarMHSVirial.Proofs.Kernels
public import SolarMHSVirial.Proofs.Jump
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section

/-!
# Lemma 0 (3): rectangular pixels

In the coordinates `u = x - x'`, `v = y - y'` the potential field above a pixel is an iterated integral over a rectangle, and the
closed forms of the kernels apply. The limits at the photosphere follow from the closed forms, and for the slope term from
dominated convergence with the integrable bound `u²/(u² + v²)^{3/2}`.
-/

namespace SolarMHSVirial

open Matrix Real MeasureTheory Set Filter Topology

namespace Pixels

/-! ### Integrals over a pixel -/

/-- The map `s ↦ (x - s₀, y - s₁)` preserves the area. -/
theorem shift_preserving (x y : ℝ) :
    MeasurePreserving (fun s : Fin 2 → ℝ => ((x - s 0, y - s 1) : ℝ × ℝ)) volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (Measure.measurePreserving_sub_left volume (![x, y] : Fin 2 → ℝ))

theorem shift_embedding (x y : ℝ) :
    MeasurableEmbedding (fun s : Fin 2 → ℝ => ((x - s 0, y - s 1) : ℝ × ℝ)) :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding.comp
    (measurableEmbedding_subLeft (![x, y] : Fin 2 → ℝ))

theorem shift_preimage (xj yk Δx Δy x y : ℝ) :
    (fun s : Fin 2 → ℝ => ((x - s 0, y - s 1) : ℝ × ℝ)) ⁻¹'
      (Icc (x - xj - Δx / 2) (x - xj + Δx / 2) ×ˢ Icc (y - yk - Δy / 2) (y - yk + Δy / 2)) = pixel xj yk Δx Δy := by
  ext s
  simp only [pixel, mem_preimage, mem_prod, mem_Icc, Pi.le_def, Fin.forall_fin_two, cons_val_zero, cons_val_one]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The integral over a pixel in the coordinates `u = x - s₀`, `v = y - s₁`. -/
theorem pixel_integral (F : ℝ → ℝ → ℝ) (xj yk Δx Δy x y : ℝ) :
    ∫ s in pixel xj yk Δx Δy, F (x - s 0) (y - s 1) =
      ∫ p in Icc (x - xj - Δx / 2) (x - xj + Δx / 2) ×ˢ Icc (y - yk - Δy / 2) (y - yk + Δy / 2), F p.1 p.2 := by
  rw [← shift_preimage xj yk Δx Δy x y]
  exact (shift_preserving x y).setIntegral_preimage_emb (shift_embedding x y) (fun p => F p.1 p.2) _

/-- A continuous function on a rectangle: the double integral as an iterated integral. -/
theorem rect_integral {F : ℝ → ℝ → ℝ} (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2) {u₁ u₂ v₁ v₂ : ℝ} (hu : u₁ ≤ u₂)
    (hv : v₁ ≤ v₂) :
    ∫ p in Icc u₁ u₂ ×ˢ Icc v₁ v₂, F p.1 p.2 = ∫ v in v₁..v₂, ∫ u in u₁..u₂, F u v := by
  have hi : IntegrableOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc u₁ u₂ ×ˢ Icc v₁ v₂) (volume.prod volume) :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [IntegrableOn, ← Measure.prod_restrict] at hi
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi, intervalIntegral.integral_of_le hv,
    ← integral_Icc_eq_integral_Ioc]
  simp only [intervalIntegral.integral_of_le hu, ← integral_Icc_eq_integral_Ioc]

/-! ### The components of the potential field above a pixel -/

theorem eucl_cube (u v : ℝ) {z : ℝ} (hz : 0 < z) : eucl ![u, v, z] ^ 3 = (u ^ 2 + v ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) := by
  have hS : 0 < u ^ 2 + v ^ 2 + z ^ 2 := by positivity
  have he : eucl ![u, v, z] = √(u ^ 2 + v ^ 2 + z ^ 2) := by
    unfold eucl
    congr 1
    simp [dotProduct, Fin.sum_univ_three]
    ring
  rw [he, kern_rpow_three_halves hS, pow_succ, Real.sq_sqrt hS.le]

theorem sub_photo (x y z : ℝ) (s : Fin 2 → ℝ) : (![x, y, z] : Vec3) - photo s = ![x - s 0, y - s 1, z] := by
  ext i
  fin_cases i <;> simp [photo]

/-- The components of the potential field as integrals over the patch. -/
theorem component {U : Set (Fin 2 → ℝ)} {f : (Fin 2 → ℝ) → ℝ} (hf : IntegrableOn f U) (x y : ℝ) {z : ℝ} (hz : 0 < z)
    (i : Fin 3) :
    potFieldOn U f ![x, y, z] i = 1 / (2 * π) *
      ∫ s in U, f s * ((![x - s 0, y - s 1, z] : Vec3) i / ((x - s 0) ^ 2 + (y - s 1) ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)) := by
  have hr : 0 < (![x, y, z] : Vec3) 2 := by simpa using hz
  let L : Vec3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hi := L.integral_comp_comm (PotentialField.kernelIntegrable hf hr)
  rw [PotentialField.potential_eq]
  change (1 / (2 * π)) * L (∫ s in U, f s • PotentialField.kernel (![x, y, z] - photo s)) = _
  rw [← hi]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  change f s * ((eucl (![x, y, z] - photo s) ^ 3)⁻¹ * (![x, y, z] - photo s) i) = _
  rw [sub_photo, eucl_cube _ _ hz]
  exact congrArg (f s * ·) (div_eq_inv_mul _ _).symm

theorem kernel_continuous {z : ℝ} (hz : 0 < z) (i : Fin 3) :
    Continuous fun p : ℝ × ℝ => (![p.1, p.2, z] : Vec3) i / (p.1 ^ 2 + p.2 ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) := by
  have hn : Continuous fun p : ℝ × ℝ => (![p.1, p.2, z] : Vec3) i := by
    fin_cases i <;> simp <;> fun_prop
  refine hn.div ((Real.continuous_rpow_const (by norm_num)).comp (by fun_prop)) fun p => ?_
  exact (Real.rpow_pos_of_pos (by positivity) _).ne'

theorem pixel_isCompact (xj yk Δx Δy : ℝ) : IsCompact (pixel xj yk Δx Δy) := isCompact_Icc

/-- The components of the potential field above a pixel for vertical data that are continuous in `(u, v)`. -/
theorem pixel_component {g : ℝ → ℝ → ℝ} (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2) {Δx Δy : ℝ} (hx : 0 < Δx)
    (hy : 0 < Δy) (xj yk x y : ℝ) {z : ℝ} (hz : 0 < z) (i : Fin 3) :
    potFieldOn (pixel xj yk Δx Δy) (fun s => g (x - s 0) (y - s 1)) ![x, y, z] i = 1 / (2 * π) *
      ∫ v in (y - yk - Δy / 2)..(y - yk + Δy / 2), ∫ u in (x - xj - Δx / 2)..(x - xj + Δx / 2),
        g u v * ((![u, v, z] : Vec3) i / (u ^ 2 + v ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)) := by
  have hc : Continuous fun s : Fin 2 → ℝ => g (x - s 0) (y - s 1) :=
    hg.comp (f := fun s : Fin 2 → ℝ => ((x - s 0, y - s 1) : ℝ × ℝ)) (by fun_prop)
  rw [component (hc.continuousOn.integrableOn_compact (pixel_isCompact xj yk Δx Δy)) x y hz i,
    pixel_integral (fun u v => g u v * ((![u, v, z] : Vec3) i / (u ^ 2 + v ^ 2 + z ^ 2) ^ (3 / 2 : ℝ))),
    rect_integral (F := fun u v => g u v * ((![u, v, z] : Vec3) i / (u ^ 2 + v ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)))
      (hg.mul (kernel_continuous hz i)) (by linarith) (by linarith)]

/-! ### Limits of the corner functions -/

theorem corner_pos_neg {a b : ℝ} (ha : 0 < a) (hb : b < 0) :
    Tendsto (fun z => gzCorner a b z) (𝓝[>] 0) (𝓝 (-(π / 2))) := by
  have h := (kern_gzCorner_tendsto a (-b) ha (neg_pos.2 hb)).neg
  simpa only [kern_gzCorner_neg_right, neg_neg] using h

theorem corner_neg_pos {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    Tendsto (fun z => gzCorner a b z) (𝓝[>] 0) (𝓝 (-(π / 2))) := by
  have h := (kern_gzCorner_tendsto (-a) b (neg_pos.2 ha) hb).neg
  simpa only [kern_gzCorner_neg_left, neg_neg] using h

theorem corner_neg_neg {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    Tendsto (fun z => gzCorner a b z) (𝓝[>] 0) (𝓝 (π / 2)) := by
  have h := kern_gzCorner_tendsto (-a) (-b) (neg_pos.2 ha) (neg_pos.2 hb)
  simpa only [kern_gzCorner_neg_left, kern_gzCorner_neg_right, neg_neg] using h

/-- The corner function tends to `(π/2) sgn(a) sgn(b)`. -/
theorem corner_tendsto (a b : ℝ) :
    Tendsto (fun z => gzCorner a b z) (𝓝[>] 0) (𝓝 (π / 2 * (SignType.sign a * SignType.sign b))) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · simpa [sign_neg ha, sign_neg hb] using corner_neg_neg ha hb
    · simp [gzCorner]
    · simpa [sign_neg ha, sign_pos hb] using corner_neg_pos ha hb
  · simp [gzCorner]
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · simpa [sign_pos ha, sign_neg hb] using corner_pos_neg ha hb
    · simp [gzCorner]
    · simpa [sign_pos ha, sign_pos hb] using kern_gzCorner_tendsto a b ha hb

/-- The limit of `G_z` at the photosphere: `(1/4) (sgn u₂ - sgn u₁) (sgn v₂ - sgn v₁)`. -/
theorem Gz_tendsto (u₁ u₂ v₁ v₂ : ℝ) :
    Tendsto (Gz u₁ u₂ v₁ v₂) (𝓝[>] 0)
      (𝓝 (((SignType.sign u₂ : ℝ) - SignType.sign u₁) * ((SignType.sign v₂ : ℝ) - SignType.sign v₁) / 4)) := by
  have h := (((corner_tendsto u₂ v₂).sub (corner_tendsto u₁ v₂)).sub
    ((corner_tendsto u₂ v₁).sub (corner_tendsto u₁ v₁))).const_mul (1 / (2 * π))
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hval : ((SignType.sign u₂ : ℝ) - SignType.sign u₁) * ((SignType.sign v₂ : ℝ) - SignType.sign v₁) / 4 =
      1 / (2 * π) * (π / 2 * (SignType.sign u₂ * SignType.sign v₂) - π / 2 * (SignType.sign u₁ * SignType.sign v₂) -
        (π / 2 * (SignType.sign u₂ * SignType.sign v₁) - π / 2 * (SignType.sign u₁ * SignType.sign v₁))) := by
    field_simp
    ring
  rw [hval]
  exact h

theorem arsinh_quot_tendsto (v : ℝ) {u : ℝ} (hu : u ≠ 0) :
    Tendsto (fun z => arsinh (v / √(u ^ 2 + z ^ 2))) (𝓝[>] 0) (𝓝 (arsinh (v / √(u ^ 2 + 0 ^ 2)))) := by
  have hs : ContinuousAt (fun z : ℝ => √(u ^ 2 + z ^ 2)) 0 := by fun_prop
  have hne : √(u ^ 2 + (0 : ℝ) ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h : ContinuousAt (fun z : ℝ => arsinh (v / √(u ^ 2 + z ^ 2))) 0 :=
    Real.continuous_arsinh.continuousAt.comp (continuousAt_const.div hs hne)
  exact h.tendsto.mono_left nhdsWithin_le_nhds

theorem Gx_tendsto {u₁ u₂ : ℝ} (h₁ : u₁ ≠ 0) (h₂ : u₂ ≠ 0) (v₁ v₂ : ℝ) :
    Tendsto (Gx u₁ u₂ v₁ v₂) (𝓝[>] 0) (𝓝 (Gx u₁ u₂ v₁ v₂ 0)) :=
  (((arsinh_quot_tendsto v₂ h₁).sub (arsinh_quot_tendsto v₂ h₂)).sub
    ((arsinh_quot_tendsto v₁ h₁).sub (arsinh_quot_tendsto v₁ h₂))).const_mul (1 / (2 * π))

theorem Gy_tendsto (u₁ u₂ : ℝ) {v₁ v₂ : ℝ} (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0) :
    Tendsto (Gy u₁ u₂ v₁ v₂) (𝓝[>] 0) (𝓝 (Gy u₁ u₂ v₁ v₂ 0)) :=
  (((arsinh_quot_tendsto u₂ h₁).sub (arsinh_quot_tendsto u₂ h₂)).sub
    ((arsinh_quot_tendsto u₁ h₁).sub (arsinh_quot_tendsto u₁ h₂))).const_mul (1 / (2 * π))

/-- The half-integer multiples `m Δ ± Δ/2` of a side: both are negative for `m < 0`, both are positive for `m > 0`. -/
theorem half_integer {Δ : ℝ} (hΔ : 0 < Δ) (m : ℤ) :
    m * Δ - Δ / 2 ≠ 0 ∧ m * Δ + Δ / 2 ≠ 0 ∧
      ((SignType.sign (m * Δ + Δ / 2) : ℝ) - SignType.sign (m * Δ - Δ / 2)) = if m = 0 then 2 else 0 := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have h : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
    have h1 : m * Δ - Δ / 2 < 0 := by nlinarith
    have h2 : m * Δ + Δ / 2 < 0 := by nlinarith
    exact ⟨h1.ne, h2.ne, by simp [sign_neg h1, sign_neg h2, hm.ne]⟩
  · have h1 : ((0 : ℤ) : ℝ) * Δ - Δ / 2 < 0 := by simp; linarith
    have h2 : 0 < ((0 : ℤ) : ℝ) * Δ + Δ / 2 := by simp; linarith
    refine ⟨h1.ne, h2.ne', ?_⟩
    rw [sign_neg h1, sign_pos h2]
    norm_num
  · have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : 0 < m * Δ - Δ / 2 := by nlinarith
    have h2 : 0 < m * Δ + Δ / 2 := by nlinarith
    exact ⟨h1.ne', h2.ne', by simp [sign_pos h1, sign_pos h2, hm.ne']⟩

/-! ### The slope term -/

/-- The integral of a kernel that is odd in `u` over a symmetric interval. -/
theorem odd_inner (a v : ℝ) {z : ℝ} (hz : 0 < z) : ∫ u in (-a)..a, u / (u ^ 2 + v ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) = 0 := by
  rw [kern_Gx_inner _ _ _ _ hz, neg_sq, sub_self]

/-- The integral of `u²/(u² + v² + z²)^{3/2}` over the pixel tends to its value at `z = 0`. -/
theorem slope_tendsto {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun z : ℝ => ∫ q in Icc (-a) a ×ˢ Icc (-b) b, q.1 ^ 2 / (q.1 ^ 2 + q.2 ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)) (𝓝[>] 0)
      (𝓝 (4 * b * arsinh (a / b))) := by
  rw [← kern_slope_integral a b ha hb]
  have hint := kern_slope_integrableOn a b hb
  rw [← Measure.volume_eq_prod] at hint
  refine tendsto_integral_filter_of_dominated_convergence
    (fun q : ℝ × ℝ => q.1 ^ 2 / (q.1 ^ 2 + q.2 ^ 2) ^ (3 / 2 : ℝ)) ?_ ?_ hint ?_
  · refine Eventually.of_forall fun z => Measurable.aestronglyMeasurable ?_
    fun_prop
  · refine Eventually.of_forall fun z => Eventually.of_forall fun q => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases h0 : q.1 ^ 2 = 0
    · simp [h0]
    · have h1 : 0 < q.1 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
      have h2 : 0 < q.1 ^ 2 + q.2 ^ 2 := by positivity
      exact div_le_div_of_nonneg_left h1.le (Real.rpow_pos_of_pos h2 _)
        (Real.rpow_le_rpow h2.le (le_add_of_nonneg_right (sq_nonneg z)) (by norm_num))
  · refine Eventually.of_forall fun q => ?_
    by_cases h0 : q.1 ^ 2 = 0
    · simp [h0]
    · have h1 : 0 < q.1 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
      have h2 : 0 < q.1 ^ 2 + q.2 ^ 2 := by positivity
      have hc : Continuous fun z : ℝ => (q.1 ^ 2 + q.2 ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) :=
        (Real.continuous_rpow_const (by norm_num)).comp (by fun_prop)
      have h := (hc.tendsto' 0 ((q.1 ^ 2 + q.2 ^ 2) ^ (3 / 2 : ℝ)) (by simp)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      exact tendsto_const_nhds.div h (Real.rpow_pos_of_pos h2 _).ne'

/-- The same limit with the two sides of the pixel interchanged. -/
theorem slope_tendsto_swap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun z : ℝ => ∫ q in Icc (-a) a ×ˢ Icc (-b) b, q.2 ^ 2 / (q.1 ^ 2 + q.2 ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)) (𝓝[>] 0)
      (𝓝 (4 * a * arsinh (b / a))) := by
  refine (slope_tendsto hb ha).congr fun z => ?_
  rw [Measure.volume_eq_prod, ← setIntegral_prod_swap]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [add_comm (q.2 ^ 2)]

/-- Linear vertical data and one component of the kernel: the integral over the pixel splits into three moments. -/
theorem linear_split {z : ℝ} (hz : 0 < z) (A B β a c : ℝ) (i : Fin 3) :
    ∫ p in Icc (-A) A ×ˢ Icc (-B) B, (β - a * p.1 - c * p.2) *
        ((![p.1, p.2, z] : Vec3) i / (p.1 ^ 2 + p.2 ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)) =
      β * (∫ p in Icc (-A) A ×ˢ Icc (-B) B, (![p.1, p.2, z] : Vec3) i / (p.1 ^ 2 + p.2 ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)) -
      a * (∫ p in Icc (-A) A ×ˢ Icc (-B) B, p.1 * ((![p.1, p.2, z] : Vec3) i / (p.1 ^ 2 + p.2 ^ 2 + z ^ 2) ^ (3 / 2 : ℝ))) -
      c * (∫ p in Icc (-A) A ×ˢ Icc (-B) B, p.2 * ((![p.1, p.2, z] : Vec3) i / (p.1 ^ 2 + p.2 ^ 2 + z ^ 2) ^ (3 / 2 : ℝ))) := by
  have hk := kernel_continuous hz i
  have hint : ∀ {F : ℝ × ℝ → ℝ}, Continuous F → IntegrableOn F (Icc (-A) A ×ˢ Icc (-B) B) := fun hF =>
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_sub, ← integral_sub]
  · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    ring
  · exact hint ((continuous_const.mul hk).sub (continuous_const.mul (continuous_fst.mul hk)))
  · exact hint (continuous_const.mul (continuous_snd.mul hk))
  · exact hint (continuous_const.mul hk)
  · exact hint (continuous_const.mul (continuous_fst.mul hk))

/-- The moments that vanish by symmetry. -/
theorem moment_u {z : ℝ} (hz : 0 < z) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∫ p in Icc (-A) A ×ˢ Icc (-B) B, p.1 / (p.1 ^ 2 + p.2 ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) = 0 := by
  rw [rect_integral (F := fun u v => u / (u ^ 2 + v ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)) (kernel_continuous hz 0) (by linarith)
    (by linarith)]
  simp only [odd_inner _ _ hz, intervalIntegral.integral_zero]

theorem moment_uv {z : ℝ} (hz : 0 < z) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∫ p in Icc (-A) A ×ˢ Icc (-B) B, p.2 * (p.1 / (p.1 ^ 2 + p.2 ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)) = 0 := by
  rw [rect_integral (F := fun u v => v * (u / (u ^ 2 + v ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)))
    (continuous_snd.mul (kernel_continuous hz 0)) (by linarith) (by linarith)]
  simp only [intervalIntegral.integral_const_mul, odd_inner _ _ hz, mul_zero, intervalIntegral.integral_zero]

theorem moment_v {z : ℝ} (hz : 0 < z) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∫ p in Icc (-A) A ×ˢ Icc (-B) B, p.2 / (p.1 ^ 2 + p.2 ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) = 0 := by
  rw [← moment_u hz hB hA, Measure.volume_eq_prod, ← setIntegral_prod_swap]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [add_comm (q.2 ^ 2)]

/-- The potential field over the centre of a pixel with linear vertical data, as an integral over the rectangle. -/
theorem centre_component {Δx Δy : ℝ} (xj yk β a c : ℝ) {z : ℝ} (hz : 0 < z) (i : Fin 3) :
    potFieldOn (pixel xj yk Δx Δy) (fun s => β + a * (s 0 - xj) + c * (s 1 - yk)) ![xj, yk, z] i = 1 / (2 * π) *
      ∫ p in Icc (-(Δx / 2)) (Δx / 2) ×ˢ Icc (-(Δy / 2)) (Δy / 2), (β - a * p.1 - c * p.2) *
        ((![p.1, p.2, z] : Vec3) i / (p.1 ^ 2 + p.2 ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)) := by
  have hc : Continuous fun s : Fin 2 → ℝ => β + a * (s 0 - xj) + c * (s 1 - yk) := by fun_prop
  have h := pixel_integral (fun u v => (β - a * u - c * v) *
    ((![u, v, z] : Vec3) i / (u ^ 2 + v ^ 2 + z ^ 2) ^ (3 / 2 : ℝ))) xj yk Δx Δy xj yk
  simp only [sub_self, zero_sub, zero_add] at h
  rw [component (hc.continuousOn.integrableOn_compact (pixel_isCompact xj yk Δx Δy)) xj yk hz i, ← h]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only
  congr 1
  ring

end Pixels

/-- **Lemma 0 (3)**, equation (5): the potential field above a pixel with the constant vertical field `β`. -/
theorem pixel_field {Δx Δy : ℝ} (hx : 0 < Δx) (hy : 0 < Δy) (xj yk β : ℝ) (x y : ℝ) {z : ℝ} (hz : 0 < z) :
    potFieldOn (pixel xj yk Δx Δy) (fun _ => β) ![x, y, z] =
      β • ![Gx (x - xj - Δx / 2) (x - xj + Δx / 2) (y - yk - Δy / 2) (y - yk + Δy / 2) z,
        Gy (x - xj - Δx / 2) (x - xj + Δx / 2) (y - yk - Δy / 2) (y - yk + Δy / 2) z,
        Gz (x - xj - Δx / 2) (x - xj + Δx / 2) (y - yk - Δy / 2) (y - yk + Δy / 2) z] := by
  have h := Pixels.pixel_component (g := fun _ _ => β) continuous_const hx hy xj yk x y hz
  rw [← lem0_3_Gx_proof _ _ _ _ _ hz, ← lem0_3_Gy_proof _ _ _ _ _ hz, ← lem0_3_Gz_proof _ _ _ _ _ hz]
  ext i
  rw [h i]
  simp only [intervalIntegral.integral_const_mul]
  fin_cases i <;> simp <;> ring

/-- **Lemma 0 (3)**, the limits `z → 0⁺` at the centres of the pixels, `m` columns and `n` rows away: `G_x` and `G_y` tend to their
finite values at `z = 0`, which are zero on the pixel itself, and `G_z` tends to `1` on the pixel itself and to `0` elsewhere. -/
theorem pixel_limits {Δx Δy : ℝ} (hx : 0 < Δx) (hy : 0 < Δy) (m n : ℤ) :
    let u₁ := m * Δx - Δx / 2; let u₂ := m * Δx + Δx / 2; let v₁ := n * Δy - Δy / 2; let v₂ := n * Δy + Δy / 2
    Tendsto (Gx u₁ u₂ v₁ v₂) (𝓝[>] 0) (𝓝 (Gx u₁ u₂ v₁ v₂ 0)) ∧ Tendsto (Gy u₁ u₂ v₁ v₂) (𝓝[>] 0) (𝓝 (Gy u₁ u₂ v₁ v₂ 0)) ∧
      (m = 0 → Gx u₁ u₂ v₁ v₂ 0 = 0) ∧ (n = 0 → Gy u₁ u₂ v₁ v₂ 0 = 0) ∧
      Tendsto (Gz u₁ u₂ v₁ v₂) (𝓝[>] 0) (𝓝 (if m = 0 ∧ n = 0 then 1 else 0)) := by
  intro u₁ u₂ v₁ v₂
  obtain ⟨hu₁, hu₂, hu⟩ := Pixels.half_integer hx m
  obtain ⟨hv₁, hv₂, hv⟩ := Pixels.half_integer hy n
  refine ⟨Pixels.Gx_tendsto hu₁ hu₂ v₁ v₂, Pixels.Gy_tendsto u₁ u₂ hv₁ hv₂, ?_, ?_, ?_⟩
  · intro hm
    have h : u₁ = -u₂ := by simp only [u₁, u₂, hm]; push_cast; ring
    rw [h]
    simp only [Gx, neg_sq, sub_self, mul_zero]
  · intro hn
    have h : v₁ = -v₂ := by simp only [v₁, v₂, hn]; push_cast; ring
    rw [h]
    simp only [Gy, neg_sq, sub_self, mul_zero]
  · have h := Pixels.Gz_tendsto u₁ u₂ v₁ v₂
    rw [show ((SignType.sign u₂ : ℝ) - SignType.sign u₁) = if m = 0 then 2 else 0 from hu,
      show ((SignType.sign v₂ : ℝ) - SignType.sign v₁) = if n = 0 then 2 else 0 from hv] at h
    convert h using 2
    by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn]
    norm_num

/-- Two neighbouring pixels along `x`. -/
theorem Pixels.jump_x {Δx Δy : ℝ} (hx : 0 < Δx) (hy : 0 < Δy) (xj yk β₁ β₂ : ℝ) {y : ℝ} (h : |y - yk| < Δy / 2) :
    Tendsto (fun z => potFieldOn (pixel xj yk Δx Δy) (fun _ => β₁) ![xj + Δx / 2, y, z] 2 +
        potFieldOn (pixel (xj + Δx) yk Δx Δy) (fun _ => β₂) ![xj + Δx / 2, y, z] 2) (𝓝[>] 0) (𝓝 ((β₁ + β₂) / 2)) := by
  obtain ⟨hl, hr⟩ := abs_lt.1 h
  have hv₁ : y - yk - Δy / 2 < 0 := by linarith
  have hv₂ : 0 < y - yk + Δy / 2 := by linarith
  have h₁ := (Pixels.Gz_tendsto 0 Δx (y - yk - Δy / 2) (y - yk + Δy / 2)).const_mul β₁
  have h₂ := (Pixels.Gz_tendsto (-Δx) 0 (y - yk - Δy / 2) (y - yk + Δy / 2)).const_mul β₂
  have hsum := h₁.add h₂
  rw [sign_neg hv₁, sign_pos hv₂, sign_pos hx, sign_neg (neg_neg_of_pos hx), sign_zero] at hsum
  have hval : β₁ * ((((1 : SignType) : ℝ) - ((0 : SignType) : ℝ)) * (((1 : SignType) : ℝ) - ((-1 : SignType) : ℝ)) / 4) +
      β₂ * ((((0 : SignType) : ℝ) - ((-1 : SignType) : ℝ)) * (((1 : SignType) : ℝ) - ((-1 : SignType) : ℝ)) / 4) =
      (β₁ + β₂) / 2 := by
    simp
    ring
  rw [hval] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [pixel_field hx hy xj yk β₁ _ _ hz, pixel_field hx hy (xj + Δx) yk β₂ _ _ hz]
  simp only [Pi.smul_apply, smul_eq_mul, cons_val]
  rw [show xj + Δx / 2 - xj - Δx / 2 = 0 by ring, show xj + Δx / 2 - xj + Δx / 2 = Δx by ring,
    show xj + Δx / 2 - (xj + Δx) - Δx / 2 = -Δx by ring, show xj + Δx / 2 - (xj + Δx) + Δx / 2 = 0 by ring]

/-- Two neighbouring pixels along `y`. -/
theorem Pixels.jump_y {Δx Δy : ℝ} (hx : 0 < Δx) (hy : 0 < Δy) (xj yk β₁ β₂ : ℝ) {x : ℝ} (h : |x - xj| < Δx / 2) :
    Tendsto (fun z => potFieldOn (pixel xj yk Δx Δy) (fun _ => β₁) ![x, yk + Δy / 2, z] 2 +
        potFieldOn (pixel xj (yk + Δy) Δx Δy) (fun _ => β₂) ![x, yk + Δy / 2, z] 2) (𝓝[>] 0) (𝓝 ((β₁ + β₂) / 2)) := by
  obtain ⟨hl, hr⟩ := abs_lt.1 h
  have hv₁ : x - xj - Δx / 2 < 0 := by linarith
  have hv₂ : 0 < x - xj + Δx / 2 := by linarith
  have h₁ := (Pixels.Gz_tendsto (x - xj - Δx / 2) (x - xj + Δx / 2) 0 Δy).const_mul β₁
  have h₂ := (Pixels.Gz_tendsto (x - xj - Δx / 2) (x - xj + Δx / 2) (-Δy) 0).const_mul β₂
  have hsum := h₁.add h₂
  rw [sign_neg hv₁, sign_pos hv₂, sign_pos hy, sign_neg (neg_neg_of_pos hy), sign_zero] at hsum
  have hval : β₁ * ((((1 : SignType) : ℝ) - ((-1 : SignType) : ℝ)) * (((1 : SignType) : ℝ) - ((0 : SignType) : ℝ)) / 4) +
      β₂ * ((((1 : SignType) : ℝ) - ((-1 : SignType) : ℝ)) * (((0 : SignType) : ℝ) - ((-1 : SignType) : ℝ)) / 4) =
      (β₁ + β₂) / 2 := by
    simp
    ring
  rw [hval] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [pixel_field hx hy xj yk β₁ _ _ hz, pixel_field hx hy xj (yk + Δy) β₂ _ _ hz]
  simp only [Pi.smul_apply, smul_eq_mul, cons_val]
  rw [show yk + Δy / 2 - yk - Δy / 2 = 0 by ring, show yk + Δy / 2 - yk + Δy / 2 = Δy by ring,
    show yk + Δy / 2 - (yk + Δy) - Δy / 2 = -Δy by ring, show yk + Δy / 2 - (yk + Δy) + Δy / 2 = 0 by ring]

/-- **Lemma 0 (1)**, pixel data: at an inner point of the common side of two neighbouring pixels with the values `β₁`, `β₂`, along `x`
or along `y`, the vertical component of their potential field tends to the average of the values. -/
theorem pixel_jump {Δx Δy : ℝ} (hx : 0 < Δx) (hy : 0 < Δy) (xj yk β₁ β₂ : ℝ) :
    (∀ y, |y - yk| < Δy / 2 →
      Tendsto (fun z => potFieldOn (pixel xj yk Δx Δy) (fun _ => β₁) ![xj + Δx / 2, y, z] 2 +
        potFieldOn (pixel (xj + Δx) yk Δx Δy) (fun _ => β₂) ![xj + Δx / 2, y, z] 2) (𝓝[>] 0) (𝓝 ((β₁ + β₂) / 2))) ∧
    ∀ x, |x - xj| < Δx / 2 →
      Tendsto (fun z => potFieldOn (pixel xj yk Δx Δy) (fun _ => β₁) ![x, yk + Δy / 2, z] 2 +
        potFieldOn (pixel xj (yk + Δy) Δx Δy) (fun _ => β₂) ![x, yk + Δy / 2, z] 2) (𝓝[>] 0) (𝓝 ((β₁ + β₂) / 2)) := by
  exact ⟨fun _ h => Pixels.jump_x hx hy xj yk β₁ β₂ h, fun _ h => Pixels.jump_y hx hy xj yk β₁ β₂ h⟩

/-- **Lemma 0 (3)**, the slope term: for the linear vertical field `β + a (x' - x_j) + c (y' - y_k)` on the pixel, the potential
field over the centre tends to `(-(Δy/π) arsinh(Δx/Δy) a, -(Δx/π) arsinh(Δy/Δx) c, β)`. -/
theorem pixel_slope {Δx Δy : ℝ} (hx : 0 < Δx) (hy : 0 < Δy) (xj yk β a c : ℝ) :
    Tendsto (fun z => potFieldOn (pixel xj yk Δx Δy) (fun s => β + a * (s 0 - xj) + c * (s 1 - yk)) ![xj, yk, z]) (𝓝[>] 0)
      (𝓝 ![-(Δy / π) * arsinh (Δx / Δy) * a, -(Δx / π) * arsinh (Δy / Δx) * c, β]) := by
  have hx2 : 0 < Δx / 2 := half_pos hx
  have hy2 : 0 < Δy / 2 := half_pos hy
  have hπ : π ≠ 0 := Real.pi_ne_zero
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · have h := (Pixels.slope_tendsto hx2 hy2).const_mul (-(a / (2 * π)))
    have hval : -(a / (2 * π)) * (4 * (Δy / 2) * arsinh (Δx / 2 / (Δy / 2))) = -(Δy / π) * arsinh (Δx / Δy) * a := by
      rw [show Δx / 2 / (Δy / 2) = Δx / Δy by field_simp]
      field_simp
      ring
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : 0 < z := hz
    have hs := Pixels.linear_split hz' (Δx / 2) (Δy / 2) β a c 0
    have hc := Pixels.centre_component (Δx := Δx) (Δy := Δy) xj yk β a c hz' 0
    simp only [cons_val_zero] at hs
    rw [Pixels.moment_u hz' hx2 hy2, Pixels.moment_uv hz' hx2 hy2] at hs
    refine Eq.trans ?_ hc.symm
    simp only [cons_val_zero]
    rw [hs]
    have he : ∀ p : ℝ × ℝ, p.1 * (p.1 / (p.1 ^ 2 + p.2 ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)) =
        p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) := fun p => by ring
    simp only [he]
    ring
  · have h := (Pixels.slope_tendsto_swap hx2 hy2).const_mul (-(c / (2 * π)))
    have hval : -(c / (2 * π)) * (4 * (Δx / 2) * arsinh (Δy / 2 / (Δx / 2))) = -(Δx / π) * arsinh (Δy / Δx) * c := by
      rw [show Δy / 2 / (Δx / 2) = Δy / Δx by field_simp]
      field_simp
      ring
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : 0 < z := hz
    have hs := Pixels.linear_split hz' (Δx / 2) (Δy / 2) β a c 1
    have hc := Pixels.centre_component (Δx := Δx) (Δy := Δy) xj yk β a c hz' 1
    simp only [cons_val_one, cons_val_zero] at hs
    have he1 : ∀ p : ℝ × ℝ, p.1 * (p.2 / (p.1 ^ 2 + p.2 ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)) =
        p.2 * (p.1 / (p.1 ^ 2 + p.2 ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)) := fun p => by ring
    simp only [he1] at hs
    rw [Pixels.moment_v hz' hx2 hy2, Pixels.moment_uv hz' hx2 hy2] at hs
    refine Eq.trans ?_ hc.symm
    simp only [cons_val_one, cons_val_zero]
    rw [hs]
    have he : ∀ p : ℝ × ℝ, p.2 * (p.2 / (p.1 ^ 2 + p.2 ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)) =
        p.2 ^ 2 / (p.1 ^ 2 + p.2 ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) := fun p => by ring
    simp only [he]
    ring
  · have hcont : Continuous fun s : Fin 2 → ℝ => β + a * (s 0 - xj) + c * (s 1 - yk) := by fun_prop
    have hint : (![xj, yk] : Fin 2 → ℝ) ∈ interior (pixel xj yk Δx Δy) := by
      refine mem_interior_iff_mem_nhds.2 (mem_of_superset (set_pi_mem_nhds (s := fun i : Fin 2 =>
        Ioo ((![xj - Δx / 2, yk - Δy / 2] : Fin 2 → ℝ) i) ((![xj + Δx / 2, yk + Δy / 2] : Fin 2 → ℝ) i)) finite_univ
        fun i _ => ?_) ?_)
      · refine Ioo_mem_nhds ?_ ?_ <;> fin_cases i <;> simp <;> linarith
      · intro s hs
        exact ⟨fun i => (hs i (mem_univ i)).1.le, fun i => (hs i (mem_univ i)).2.le⟩
    have h := lem0_1_jump_proof (pixel xj yk Δx Δy) measurableSet_Icc
      (fun s => β + a * (s 0 - xj) + c * (s 1 - yk))
      (hcont.continuousOn.integrableOn_compact (Pixels.pixel_isCompact xj yk Δx Δy)) ![xj, yk] hint hcont.continuousAt
    have he : ∀ z : ℝ, photo ![xj, yk] + z • zhat = ![xj, yk, z] := fun z => by
      ext i
      fin_cases i <;> simp [photo, zhat]
    simp only [he] at h
    simpa using h

end SolarMHSVirial

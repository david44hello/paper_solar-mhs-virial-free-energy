-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Main.Hierarchy
public import SolarMHSVirial.Proofs.ShearLayer
import SolarMHSVirial.Proofs.Lemma0Sec2
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public section

/-!
# Corollary 3A: slack as a gas pressure, with and without pinned boundary stress
-/

namespace SolarMHSVirial

open Matrix Real MeasureTheory Set Filter Topology

namespace Pinning

/-! ## The slack within the noise -/

/-- `|e|² ≤ tr Σ (e · Σ⁻¹ e)` for a positive definite matrix `Σ`. -/
theorem dot_le_trace_mul {A : Mat3} (h : A.PosDef) (e : Vec3) : e ⬝ᵥ e ≤ A.trace * (e ⬝ᵥ (A⁻¹ *ᵥ e)) := by
  set x := A⁻¹ *ᵥ e with hx
  have he : A *ᵥ x = e := by
    rw [hx, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp h.isUnit), one_mulVec]
  have hsym : A.IsSymm := isHermitian_iff_isSymm.mp h.isHermitian
  have hq (v : Vec3) : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by simpa using h.posSemidef.dotProduct_mulVec_nonneg v
  have hi (i : Fin 3) : e i * e i ≤ A i i * (e ⬝ᵥ x) := by
    have hd : 0 < A i i := h.diag_pos
    have h1 := hq (A i i • x - e i • Pi.single i 1)
    have h2 : A *ᵥ (A i i • x - e i • Pi.single i 1) = A i i • e - e i • A.col i := by
      rw [mulVec_sub, mulVec_smul, mulVec_smul, he, mulVec_single_one]
    have h3 : x ⬝ᵥ A.col i = e i := by
      rw [← he, mulVec, dotProduct_comm]
      congr 1
      funext j
      exact hsym.apply i j
    have h4 : (Pi.single i 1 : Vec3) ⬝ᵥ A.col i = A i i := by rw [single_one_dotProduct]; rfl
    rw [h2, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul, h3, h4, single_one_dotProduct,
      dotProduct_comm x e] at h1
    simp only [smul_eq_mul] at h1
    have h5 : 0 ≤ A i i * (A i i * (e ⬝ᵥ x) - e i * e i) := by linarith
    linarith [nonneg_of_mul_nonneg_right h5 hd]
  calc
    e ⬝ᵥ e = ∑ i, e i * e i := rfl
    _ ≤ ∑ i, A i i * (e ⬝ᵥ x) := Finset.sum_le_sum fun i _ => hi i
    _ = _ := by rw [← Finset.sum_mul]; rfl

/-- The pairs `(b, q)` with a positive semidefinite slack `q - b bᵀ` and a second moment around `b₀` of at most `K` form a convex
set. -/
theorem convex_moments (b₀ : Vec3) (K : ℝ) :
    Convex ℝ {y : Vec3 × Mat3 | (y.2 - vecMulVec y.1 y.1).PosSemidef ∧ y.2.trace - 2 * (b₀ ⬝ᵥ y.1) + b₀ ⬝ᵥ b₀ ≤ K} := by
  rintro ⟨b₁, q₁⟩ ⟨h₁, k₁⟩ ⟨b₂, q₂⟩ ⟨h₂, k₂⟩ α β hα hβ hab
  refine ⟨?_, ?_⟩
  · have h₁' : (momentMatrix q₁ b₁).PosSemidef := (Shear.shorIff _ _).mpr h₁
    have h₂' : (momentMatrix q₂ b₂).PosSemidef := (Shear.shorIff _ _).mpr h₂
    refine (Shear.shorIff _ _).mp ?_
    change (momentMatrix (α • q₁ + β • q₂) (α • b₁ + β • b₂)).PosSemidef
    rw [Hierarchy.momentMatrix_combo _ _ _ _ hab]
    exact (h₁'.smul hα).add (h₂'.smul hβ)
  · change (α • q₁ + β • q₂).trace - 2 * (b₀ ⬝ᵥ (α • b₁ + β • b₂)) + b₀ ⬝ᵥ b₀ ≤ K
    simp only at k₁ k₂
    rw [Matrix.trace_add, trace_smul, trace_smul, dotProduct_add, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]
    calc
      _ = α * (q₁.trace - 2 * (b₀ ⬝ᵥ b₁) + b₀ ⬝ᵥ b₀) + β * (q₂.trace - 2 * (b₀ ⬝ᵥ b₂) + b₀ ⬝ᵥ b₀) := by
        linear_combination (-(b₀ ⬝ᵥ b₀)) * hab
      _ ≤ α * K + β * K := by gcongr
      _ = K := by rw [← add_mul, hab, one_mul]

theorem generators_subset {A : Mat3} (h : A.PosDef) {b₀ : Vec3} {τ : ℝ} :
    {x : Vec3 × Mat3 | ∃ b' : Vec3, (b' - b₀) ⬝ᵥ (A⁻¹ *ᵥ (b' - b₀)) ≤ τ ^ 2 ∧ x = (b', vecMulVec b' b')} ⊆
      {y : Vec3 × Mat3 | (y.2 - vecMulVec y.1 y.1).PosSemidef ∧
        y.2.trace - 2 * (b₀ ⬝ᵥ y.1) + b₀ ⬝ᵥ b₀ ≤ τ ^ 2 * A.trace} := by
  rintro _ ⟨b', hb, rfl⟩
  refine ⟨?_, ?_⟩
  · simp only [sub_self]
    exact PosSemidef.zero
  · have h1 := dot_le_trace_mul h (b' - b₀)
    have h2 := mul_le_mul_of_nonneg_left hb h.posSemidef.trace_nonneg
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm b' b₀] at h1 h2 ⊢
    rw [trace_vecMulVec]
    linarith

/-! ## Weak equations for a layer that does not depend on `y` -/

/-- The derivative of a function with compact support has the integral zero. -/
theorem integral_fderiv_zero {G : Vec3 → ℝ} (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G) (v : Vec3) :
    Integrable (fun r => fderiv ℝ G r v) ∧ ∫ r, fderiv ℝ G r v = 0 := by
  have hcont : Continuous fun r => fderiv ℝ G r v := (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi : Integrable fun r => fderiv ℝ G r v :=
    hcont.integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v)
  refine ⟨hi, ?_⟩
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := fun _ : Vec3 => (1 : ℝ)) (g := G)
    (v := v) (by simp) (by simpa using hi) (by simpa using hG.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun _ _ => (hG.differentiable one_ne_zero).differentiableAt)
  simpa using h

/-- A continuous factor that does not depend on `y` drops out of the integral of a `y`-derivative. -/
theorem integral_layer {m φ : Vec3 → ℝ} (hm : Continuous m) (hy : ∀ (r : Vec3) (t : ℝ), m (r + t • Pi.single 1 1) = m r)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Integrable (fun r => m r * fderiv ℝ φ r (Pi.single 1 1)) ∧ ∫ r, m r * fderiv ℝ φ r (Pi.single 1 1) = 0 := by
  have hcont : Continuous fun r => fderiv ℝ φ r (Pi.single 1 1) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi : Integrable fun r => m r * fderiv ℝ φ r (Pi.single 1 1) :=
    (hm.mul hcont).integrable_of_hasCompactSupport ((hc.fderiv_apply (𝕜 := ℝ) (Pi.single 1 1)).mul_left)
  refine ⟨hi, ?_⟩
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume) (f := m) (f' := fun _ => 0)
    (g := φ) (g' := fun r => fderiv ℝ φ r (Pi.single 1 1)) (v := Pi.single 1 1) (B := ContinuousLinearMap.mul ℝ ℝ)
    (by simp) hi ((hm.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun r _ => by
      unfold HasLineDerivAt
      simp only [hy]
      exact hasDerivAt_const _ _)
    (fun r _ => ((hφ.differentiable one_ne_zero).differentiableAt.hasFDerivAt).hasLineDerivAt _)
  simpa using h

/-- The product with a test function is a function on the whole space. -/
theorem contDiff_mul_test {Ω : Set Vec3} (hΩ : IsOpen Ω) {m φ : Vec3 → ℝ} (hm : ContDiffOn ℝ 1 m Ω) (hφ : ContDiff ℝ 1 φ)
    (hs : tsupport φ ⊆ Ω) : ContDiff ℝ 1 fun r => m r * φ r := by
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases hr : r ∈ tsupport φ
  · exact (hm.contDiffAt (hΩ.mem_nhds (hs hr))).mul hφ.contDiffAt
  · have h0 : (fun r => m r * φ r) =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hr] with x hx
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-- A continuously differentiable field without divergence satisfies the weak equation. -/
theorem integral_divFree {Ω : Set Vec3} (hΩ : IsOpen Ω) {F : Vec3 → Vec3} (hF : ∀ j, ContDiffOn ℝ 1 (fun r => F r j) Ω)
    (h0 : ∀ r ∈ Ω, ∑ j, fderiv ℝ (fun x => F x j) r (Pi.single j 1) = 0) {φ : Vec3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    IntegrableOn (fun r => ∑ j, F r j * fderiv ℝ φ r (Pi.single j 1)) Ω ∧
      ∫ r in Ω, ∑ j, F r j * fderiv ℝ φ r (Pi.single j 1) = 0 := by
  have hG (j : Fin 3) := integral_fderiv_zero (contDiff_mul_test hΩ (hF j) hφ hs) (hc.mul_left (f := fun r => F r j))
    (Pi.single j 1)
  have hsum : Integrable fun r => ∑ j, fderiv ℝ (fun x => F x j * φ x) r (Pi.single j 1) :=
    integrable_finsetSum _ fun j _ => (hG j).1
  have heq : ∀ r ∈ Ω, ∑ j, F r j * fderiv ℝ φ r (Pi.single j 1) =
      ∑ j, fderiv ℝ (fun x => F x j * φ x) r (Pi.single j 1) := by
    intro r hr
    have hd (j : Fin 3) : fderiv ℝ (fun x => F x j * φ x) r (Pi.single j 1) =
        F r j * fderiv ℝ φ r (Pi.single j 1) + φ r * fderiv ℝ (fun x => F x j) r (Pi.single j 1) := by
      rw [fderiv_fun_mul (((hF j).contDiffAt (hΩ.mem_nhds hr)).differentiableAt one_ne_zero)
        (hφ.differentiable one_ne_zero).differentiableAt]
      rfl
    rw [Finset.sum_congr rfl fun j _ => hd j, Finset.sum_add_distrib, ← Finset.mul_sum, h0 r hr, mul_zero, add_zero]
  refine ⟨hsum.integrableOn.congr_fun (fun r hr => (heq r hr).symm) hΩ.measurableSet, ?_⟩
  rw [setIntegral_congr_fun hΩ.measurableSet heq, setIntegral_eq_integral_of_forall_compl_eq_zero,
    integral_finsetSum _ fun j _ => (hG j).1]
  · exact Finset.sum_eq_zero fun j _ => (hG j).2
  · intro r hr
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 : (fun x => F x j * φ x) =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds fun h => hr (hs h)] with x hx
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    rw [h1.fderiv_eq]
    simp

theorem setIntegral_layer {Ω : Set Vec3} {m φ : Vec3 → ℝ} (hm : Continuous m)
    (hy : ∀ (r : Vec3) (t : ℝ), m (r + t • Pi.single 1 1) = m r) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) :
    IntegrableOn (fun r => m r * fderiv ℝ φ r (Pi.single 1 1)) Ω ∧
      ∫ r in Ω, m r * fderiv ℝ φ r (Pi.single 1 1) = 0 := by
  obtain ⟨h1, h2⟩ := integral_layer hm hy hφ hc
  refine ⟨h1.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, h2]
  intro r hr
  rw [fderiv_of_notMem_tsupport ℝ fun h => hr (hs h)]
  simp

/-- A field without divergence, with an additional component along `y` that does not depend on `y`. -/
theorem weakDivFree_layer {Ω : Set Vec3} (hΩ : IsOpen Ω) {F : Vec3 → Vec3} (hF : ∀ j, ContDiffOn ℝ 1 (fun r => F r j) Ω)
    (h0 : ∀ r ∈ Ω, ∑ j, fderiv ℝ (fun x => F x j) r (Pi.single j 1) = 0) {m : Vec3 → ℝ} (hm : Continuous m)
    (hy : ∀ (r : Vec3) (t : ℝ), m (r + t • Pi.single 1 1) = m r) :
    WeakDivFree Ω fun r => F r + m r • Pi.single 1 1 := by
  intro φ hφ hc hs
  obtain ⟨h1, h2⟩ := integral_divFree hΩ hF h0 hφ hc hs
  obtain ⟨h3, h4⟩ := setIntegral_layer hm hy hφ hc hs
  calc
    _ = ∫ r in Ω, (∑ j, F r j * fderiv ℝ φ r (Pi.single j 1) + m r * fderiv ℝ φ r (Pi.single 1 1)) := by
      congr 1
      funext r
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      congr 1
      simp [Fin.sum_univ_three]
    _ = 0 := by rw [integral_add h1 h3, h2, h4, add_zero]

/-- A stress without divergence, with an additional entry `yy` that does not depend on `y`. -/
theorem weakDiv_layer {Ω : Set Vec3} (hΩ : IsOpen Ω) {N : Vec3 → Mat3} (hN : ∀ i j, ContDiffOn ℝ 1 (fun r => N r i j) Ω)
    (h0 : ∀ r ∈ Ω, divMat N r = 0) {m : Vec3 → ℝ} (hm : Continuous m)
    (hy : ∀ (r : Vec3) (t : ℝ), m (r + t • Pi.single 1 1) = m r) :
    WeakDiv Ω (fun r => N r + m r • Matrix.single 1 1 1) 0 := by
  intro φ hφ hc hs
  have hi (i : Fin 3) : ContDiff ℝ 1 fun r => φ r i := contDiff_pi.mp hφ i
  have hci (i : Fin 3) : HasCompactSupport fun r => φ r i := hc.comp_left (g := fun v : Vec3 => v i) rfl
  have hsi (i : Fin 3) : tsupport (fun r => φ r i) ⊆ Ω :=
    (tsupport_comp_subset (g := fun v : Vec3 => v i) rfl φ).trans hs
  have hpd (r : Vec3) (i j : Fin 3) : pd φ r i j = fderiv ℝ (fun x => φ x i) r (Pi.single j 1) := by
    rw [(hasFDerivAt_pi'.mp (hφ.differentiable one_ne_zero r).hasFDerivAt i).fderiv]
    rfl
  have h1 (i : Fin 3) := integral_divFree hΩ (F := fun r => N r i) (hN i) (fun r hr => congrFun (h0 r hr) i) (hi i) (hci i)
    (hsi i)
  obtain ⟨h3, h4⟩ := setIntegral_layer hm hy (hi 1) (hci 1) (hsi 1)
  have h5 : IntegrableOn (fun r => ∑ i, ∑ j, N r i j * fderiv ℝ (fun x => φ x i) r (Pi.single j 1)) Ω :=
    integrable_finsetSum _ fun i _ => (h1 i).1
  have h6 : ∫ r in Ω, ∑ i, ∑ j, N r i j * fderiv ℝ (fun x => φ x i) r (Pi.single j 1) = 0 := by
    rw [integral_finsetSum _ fun i _ => (h1 i).1]
    exact Finset.sum_eq_zero fun i _ => (h1 i).2
  calc
    _ = ∫ r in Ω, (∑ i, ∑ j, N r i j * fderiv ℝ (fun x => φ x i) r (Pi.single j 1) +
        m r * fderiv ℝ (fun x => φ x 1) r (Pi.single 1 1)) := by
      congr 1
      funext r
      simp only [frob, hpd, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      congr 1
      simp [Fin.sum_univ_three, Matrix.single_apply]
    _ = 0 := by rw [integral_add h5 h3, h6, h4, add_zero]
    _ = _ := by simp

/-! ## Boundary values of continuous fields -/

theorem continuous_lift : Continuous fun q : (Fin 2 → ℝ) × ℝ => lift q.1 q.2 := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [lift] <;> fun_prop

theorem tendsto_slice {S : Set (Fin 2 → ℝ)} (hS : IsCompact S) {G : (Fin 2 → ℝ) × ℝ → ℝ}
    (hG : ContinuousOn G (S ×ˢ Ici 0)) (h0 : ∀ s ∈ S, G (s, 0) = 0) :
    Tendsto (fun z => ∫⁻ s in S, ENNReal.ofReal (G (s, z))) toPhotosphere (𝓝 0) := by
  have hK : IsCompact (S ×ˢ Icc (0 : ℝ) 1) := hS.prod isCompact_Icc
  have hu := hK.uniformContinuousOn_of_continuous (hG.mono (prod_mono_right Icc_subset_Ici_self))
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨d, hd, hdε⟩ := ENNReal.exists_nnreal_pos_mul_lt (hS.measure_lt_top (μ := volume)).ne hε.ne'
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp hu d (NNReal.coe_pos.mpr hd)
  have hz : ∀ᶠ z in toPhotosphere, z ∈ Ioo 0 (min δ 1) :=
    Eventually.filter_mono inf_le_left (Ioo_mem_nhdsGT (lt_min hδ one_pos))
  filter_upwards [hz] with z hz
  have hz1 := hz.2.trans_le (min_le_left _ _)
  have hz2 := hz.2.trans_le (min_le_right _ _)
  calc
    _ ≤ ∫⁻ _ in S, (d : ENNReal) := by
      refine setLIntegral_mono' hS.measurableSet fun s hs => ?_
      have h1 := h (s, z) ⟨hs, hz.1.le, hz2.le⟩ (s, 0) ⟨hs, le_rfl, zero_le_one⟩ (by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hz.1]
        exact max_lt hδ hz1)
      rw [h0 s hs, Real.dist_eq, sub_zero] at h1
      exact ENNReal.ofReal_le_of_le_toReal ((le_abs_self _).trans h1.le)
    _ = d * volume S := by rw [setLIntegral_const]
    _ ≤ ε := hdε.le

theorem continuous_eucl : Continuous eucl := by
  unfold eucl
  exact Real.continuous_sqrt.comp (continuous_id.dotProduct continuous_id)

theorem continuousOn_lift {E : Type*} [TopologicalSpace E] {F : Vec3 → E} (hF : ContinuousOn F {r | 0 ≤ r 2})
    (S : Set (Fin 2 → ℝ)) : ContinuousOn (fun q : (Fin 2 → ℝ) × ℝ => F (lift q.1 q.2)) (S ×ˢ Ici 0) :=
  hF.comp continuous_lift.continuousOn fun _ hq => hq.2

theorem continuousOn_photo {E : Type*} [TopologicalSpace E] {F : Vec3 → E} (hF : ContinuousOn F {r | 0 ≤ r 2})
    (S : Set (Fin 2 → ℝ)) : ContinuousOn (fun s => F (photo s)) S :=
  hF.comp Hierarchy.continuous_photo.continuousOn fun _ _ => le_refl (0 : ℝ)

/-- A field that is continuous up to the photosphere attains its boundary values on compact sets. -/
theorem hasTrace_of_continuousOn {S : Set (Fin 2 → ℝ)} (hS : IsCompact S) {F : Vec3 → Vec3}
    (hF : ContinuousOn F {r | 0 ≤ r 2}) : HasTrace S F fun s => F (photo s) := by
  refine ⟨(continuousOn_photo hF S).aestronglyMeasurable hS.measurableSet,
    tendsto_slice hS (G := fun q => eucl (F (lift q.1 q.2) - F (photo q.1)) ^ 2) ?_ fun s _ => ?_⟩
  · refine (continuous_eucl.comp_continuousOn ((continuousOn_lift hF S).sub ?_)).pow 2
    exact (continuousOn_photo hF S).comp continuousOn_fst fun q hq => hq.1
  · change eucl (F (photo s) - F (photo s)) ^ 2 = 0
    simp [eucl]

theorem hasStressTrace_of_continuousOn {S : Set (Fin 2 → ℝ)} (hS : IsCompact S) {Q : Vec3 → Mat3}
    (hQ : ∀ i j, ContinuousOn (fun r => Q r i j) {r | 0 ≤ r 2}) : HasStressTrace S Q fun s => Q (photo s) := by
  refine fun i j => ⟨(continuousOn_photo (hQ i j) S).aestronglyMeasurable hS.measurableSet,
    tendsto_slice hS (G := fun q => |Q (lift q.1 q.2) i j - Q (photo q.1) i j|) ?_ fun s _ => ?_⟩
  · refine ((continuousOn_lift (hQ i j) S).sub ?_).abs
    exact (continuousOn_photo (hQ i j) S).comp continuousOn_fst fun q hq => hq.1
  · change |Q (photo s) i j - Q (photo s) i j| = 0
    simp

/-! ## The volume of a layer -/

/-- A function of size `M` in the layer `z < ε` of a box, and zero above, has an integral of order `ε`. -/
theorem layer_integral_le {x₀ x₁ y₀ y₁ H ε M : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (hε : 0 < ε) (hM : 0 ≤ M) {F : Vec3 → ℝ}
    (hF : IntegrableOn F (openBox ![x₀, y₀, 0] ![x₁, y₁, H])) (h1 : ∀ r ∈ openBox ![x₀, y₀, 0] ![x₁, y₁, H], F r ≤ M)
    (h2 : ∀ r ∈ openBox ![x₀, y₀, 0] ![x₁, y₁, H], ε ≤ r 2 → F r = 0) :
    ∫ r in openBox ![x₀, y₀, 0] ![x₁, y₁, H], F r ≤ (x₁ - x₀) * (y₁ - y₀) * ε * M := by
  have hm (a b : Vec3) : MeasurableSet (openBox a b) := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hle : (![x₀, y₀, 0] : Vec3) ≤ ![x₁, y₁, ε] := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hε.le
  have hv : volume.real (openBox ![x₀, y₀, 0] ![x₁, y₁, ε]) = (x₁ - x₀) * (y₁ - y₀) * ε := by
    rw [Measure.real, openBox, Real.volume_pi_Ioo_toReal hle, Fin.prod_univ_three]
    simp
  have hfin : volume (openBox ![x₀, y₀, 0] ![x₁, y₁, ε]) ≠ ⊤ := by
    rw [openBox, Real.volume_pi_Ioo]
    exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have hi : Integrable ((openBox ![x₀, y₀, 0] ![x₁, y₁, ε]).indicator fun _ : Vec3 => M) :=
    (integrable_indicator_iff (hm _ _)).mpr (integrableOn_const hfin)
  calc
    _ ≤ ∫ r in openBox ![x₀, y₀, 0] ![x₁, y₁, H], (openBox ![x₀, y₀, 0] ![x₁, y₁, ε]).indicator (fun _ => M) r := by
      refine setIntegral_mono_on hF hi.integrableOn (hm _ _) fun r hr => ?_
      by_cases hz : r 2 < ε
      · have hr' : r ∈ openBox ![x₀, y₀, 0] ![x₁, y₁, ε] := by
          intro i _
          fin_cases i
          · exact hr 0 (mem_univ _)
          · exact hr 1 (mem_univ _)
          · exact ⟨(hr 2 (mem_univ _)).1, hz⟩
        rw [indicator_of_mem hr']
        exact h1 r hr
      · rw [h2 r hr (not_lt.mp hz)]
        exact indicator_nonneg (fun _ _ => hM) _
    _ ≤ ∫ r, (openBox ![x₀, y₀, 0] ![x₁, y₁, ε]).indicator (fun _ => M) r :=
      setIntegral_le_integral hi (Eventually.of_forall fun r => indicator_nonneg (fun _ _ => hM) r)
    _ = _ := by rw [integral_indicator_const _ (hm _ _), hv, smul_eq_mul]

/-! ## The boundary values of the pressure -/

/-- The boundary values of a positive pressure are nonnegative. -/
theorem limit_nonneg {C : Cutout} {p : Vec3 → ℝ} (hp : ∀ r ∈ C.box, 0 < p r) {p₀ : (Fin 2 → ℝ) → ℝ}
    (hm : AEStronglyMeasurable p₀ (volume.restrict C.base))
    (ht : Tendsto (fun z => ∫⁻ s in C.base, ENNReal.ofReal |p (lift s z) - p₀ s|) toPhotosphere (𝓝 0)) :
    ∀ᵐ s ∂volume.restrict C.base, 0 ≤ p₀ s := by
  have hle : ∀ᶠ z in toPhotosphere, ∫⁻ s in C.base, ENNReal.ofReal (-p₀ s) ≤
      ∫⁻ s in C.base, ENNReal.ofReal |p (lift s z) - p₀ s| := by
    filter_upwards [Hierarchy.base_below_box C] with z hz
    refine lintegral_mono_ae ?_
    filter_upwards [hz] with s hs
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [hp _ hs, le_abs_self (p (lift s z) - p₀ s)]
  have h0 := le_antisymm (ge_of_tendsto ht hle) zero_le
  have h1 := (lintegral_eq_zero_iff' hm.aemeasurable.neg.ennreal_ofReal).mp h0
  filter_upwards [h1] with s hs
  have h2 : -p₀ s ≤ 0 := ENNReal.ofReal_eq_zero.mp hs
  linarith

theorem hasStressTrace_pressure {S : Set (Fin 2 → ℝ)} {Q : Vec3 → Mat3} {Q₀ : (Fin 2 → ℝ) → Mat3}
    (hQ : HasStressTrace S Q Q₀) {p : Vec3 → ℝ} {p₀ : (Fin 2 → ℝ) → ℝ} (hm : AEStronglyMeasurable p₀ (volume.restrict S))
    (ht : Tendsto (fun z => ∫⁻ s in S, ENNReal.ofReal |p (lift s z) - p₀ s|) toPhotosphere (𝓝 0))
    (hs : ∀ᶠ z in toPhotosphere, AEStronglyMeasurable (fun s => p (lift s z)) (volume.restrict S)) :
    HasStressTrace S (fun r => Q r + (8 * π * p r) • (1 : Mat3)) fun s => Q₀ s + (8 * π * p₀ s) • (1 : Mat3) := by
  intro i j
  have hπ := Real.pi_pos
  refine ⟨(hQ i j).1.add ((hm.const_mul (8 * π)).mul_const ((1 : Mat3) i j)), ?_⟩
  have h1 := (hQ i j).2.add (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (8 * π)) ht (Or.inr ENNReal.ofReal_ne_top))
  rw [mul_zero, add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hs] with z hz
  have hmeas : AEMeasurable (fun s => ENNReal.ofReal |p (lift s z) - p₀ s|) (volume.restrict S) :=
    (continuous_abs.comp_aestronglyMeasurable (hz.sub hm)).aemeasurable.ennreal_ofReal
  rw [← lintegral_const_mul'' _ hmeas, ← lintegral_add_right' _ (hmeas.const_mul _)]
  refine lintegral_mono fun s => ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : (Q (lift s z) + (8 * π * p (lift s z)) • (1 : Mat3)) i j - (Q₀ s + (8 * π * p₀ s) • (1 : Mat3)) i j =
      (Q (lift s z) i j - Q₀ s i j) + 8 * π * (p (lift s z) - p₀ s) * (1 : Mat3) i j := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h3 : |(1 : Mat3) i j| ≤ 1 := by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  rw [h2]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 8 * π)]
  exact mul_le_of_le_one_right (by positivity) h3

/-! ## The layer above an arcade -/

theorem isOpen_slab (H : ℝ) : IsOpen (slab H) :=
  (isOpen_lt continuous_const (continuous_apply 2)).inter (isOpen_lt (continuous_apply 2) continuous_const)

theorem slab_subset (H : ℝ) : slab H ⊆ {r | 0 ≤ r 2} := fun _ hr => hr.1.le

theorem slab_subset_corona (H : ℝ) : slab H ⊆ corona := fun _ hr => hr.1

theorem arcadeCell_subset_slab (L H : ℝ) : arcadeCell L H ⊆ slab H := fun _ hr => hr 2 (mem_univ _)

theorem arcadeCell_subset_Icc (L H : ℝ) : arcadeCell L H ⊆ Icc ![0, 0, 0] ![L, 1, H] :=
  fun _ hr => ⟨fun i => (hr i (mem_univ i)).1.le, fun i => (hr i (mem_univ i)).2.le⟩

theorem Icc_subset_upper (L H : ℝ) : Icc ![0, 0, 0] ![L, 1, H] ⊆ {r : Vec3 | 0 ≤ r 2} := fun _ hr => hr.1 2

theorem arcadeFun_shift {α : Type*} {L : ℝ} {m : Vec3 → α} (h : IsArcadeFun L m) (r : Vec3) (t : ℝ) :
    m (r + t • Pi.single 1 1) = m r := by
  rw [← (h r).2 (r 1 + t)]
  congr 1
  funext i
  fin_cases i <;> simp

/-- The point of the relaxation with the shear `y`, the potential field `P` and the slack of Corollary 3A. -/
noncomputable def layerPoint (P : Vec3 → Vec3) (y : Vec3 → ℝ) (p₀ : ℝ) : ShorPoint :=
  ⟨fun r => ![P r 0, y r, P r 2],
    fun r => vecMulVec ![P r 0, y r, P r 2] ![P r 0, y r, P r 2] +
      !![eucl (P r) * |y r|, -(P r 0 * y r), 0; -(P r 0 * y r), eucl (P r) * |y r|, -(P r 2 * y r);
        0, -(P r 2 * y r), eucl (P r) * |y r|],
    fun r => p₀ - (y r ^ 2 + eucl (P r) * |y r|) / (8 * π), 0⟩

/-- The stress of the layer is the stress of the potential field, a constant pressure, and an entry `yy`. -/
theorem layer_stress (v : Vec3) (hv : v 1 = 0) (y c p₀ : ℝ) :
    liftedStress (vecMulVec ![v 0, y, v 2] ![v 0, y, v 2] +
        !![c, -(v 0 * y), 0; -(v 0 * y), c, -(v 2 * y); 0, -(v 2 * y), c]) - (p₀ - (y ^ 2 + c) / (8 * π)) • (1 : Mat3) =
      (maxwellStress v - p₀ • (1 : Mat3)) + (y ^ 2 / (4 * π)) • Matrix.single 1 1 1 := by
  have hπ := Real.pi_pos
  ext i j
  simp only [liftedStress, maxwellStress, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    vecMulVec_apply, trace_add, trace_vecMulVec]
  fin_cases i <;> fin_cases j <;>
    simp [trace, diag, dotProduct, Fin.sum_univ_three, hv] <;> field_simp <;> ring

theorem layer_slack (v : Vec3) (hv : v 1 = 0) (y : ℝ) :
    (!![eucl v * |y|, -(v 0 * y), 0; -(v 0 * y), eucl v * |y|, -(v 2 * y); 0, -(v 2 * y), eucl v * |y|] :
      Mat3).PosSemidef := by
  have h : eucl v = √(v 0 ^ 2 + v 2 ^ 2) := by
    rw [eucl, dotProduct, Fin.sum_univ_three, hv]
    congr 1
    ring
  rw [h]
  exact (cor3A_1ii_slack_proof (v 0) (v 2) y).1

theorem layer_objective (v : Vec3) (hv : v 1 = 0) (y c : ℝ) :
    (vecMulVec ![v 0, y, v 2] ![v 0, y, v 2] +
        !![c, -(v 0 * y), 0; -(v 0 * y), c, -(v 2 * y); 0, -(v 2 * y), c] : Mat3).trace -
      2 * (v ⬝ᵥ ![v 0, y, v 2]) + v ⬝ᵥ v = y ^ 2 + 3 * c := by
  rw [trace_add, trace_vecMulVec]
  simp [trace, diag, dotProduct, Fin.sum_univ_three, hv]
  ring

section Layer

variable {L H : ℝ} {P : Vec3 → Vec3} (hP : IsPotentialArcade L P) {y : Vec3 → ℝ} (hy : Continuous y)

include hP

theorem apply_continuousOn (i : Fin 3) : ContinuousOn (fun r => P r i) {r | 0 ≤ r 2} :=
  (continuous_apply i).comp_continuousOn hP.continuousOn

include hy

theorem layer_field_continuousOn (p₀ : ℝ) : ContinuousOn (layerPoint P y p₀).B {r | 0 ≤ r 2} := by
  refine continuousOn_pi.mpr fun i => ?_
  fin_cases i
  · exact apply_continuousOn hP 0
  · exact hy.continuousOn
  · exact apply_continuousOn hP 2

theorem layer_moment_continuousOn (p₀ : ℝ) (i j : Fin 3) :
    ContinuousOn (fun r => (layerPoint P y p₀).Q r i j) {r | 0 ≤ r 2} := by
  have hB := layer_field_continuousOn hP hy p₀
  have hc : ContinuousOn (fun r => eucl (P r) * |y r|) {r | 0 ≤ r 2} :=
    (continuous_eucl.comp_continuousOn hP.continuousOn).mul hy.abs.continuousOn
  have h0 := ((apply_continuousOn hP 0).mul hy.continuousOn).neg
  have h2 := ((apply_continuousOn hP 2).mul hy.continuousOn).neg
  refine ContinuousOn.add (((continuous_apply i).comp_continuousOn hB).mul ((continuous_apply j).comp_continuousOn hB)) ?_
  fin_cases i <;> fin_cases j <;> first | exact hc | exact h0 | exact h2 | exact continuousOn_const

theorem layer_pressure_continuousOn (p₀ : ℝ) : ContinuousOn (layerPoint P y p₀).p {r | 0 ≤ r 2} :=
  continuousOn_const.sub (((hy.pow 2).continuousOn.add
    ((continuous_eucl.comp_continuousOn hP.continuousOn).mul hy.abs.continuousOn)).div_const _)

/-- The layer satisfies all constraints of the relaxation with the unpinned boundary condition. -/
theorem layer_feasible (hs : IsArcadeFun L y) (p₀ : ℝ) (g : ℝ → ℝ) :
    (layerPoint P y p₀).IsFeasible (slab H) (arcadeCell L H) (arcadeBase L) g
      (unpinnedBoundary fun s => ![P (photo s) 0, y (photo s), P (photo s) 2]) := by
  have hBc := layer_field_continuousOn hP hy p₀
  have hQc := layer_moment_continuousOn hP hy p₀
  have hpc := layer_pressure_continuousOn hP hy p₀
  have hm := (isOpen_slab H).measurableSet
  have hcell {F : Vec3 → ℝ} (hF : ContinuousOn F {r | 0 ≤ r 2}) : IntegrableOn F (arcadeCell L H) :=
    ((hF.mono (Icc_subset_upper L H)).integrableOn_compact isCompact_Icc).mono_set (arcadeCell_subset_Icc L H)
  have hpsd (r : Vec3) : ((layerPoint P y p₀).Q r - vecMulVec ((layerPoint P y p₀).B r) ((layerPoint P y p₀).B r)).PosSemidef := by
    simp only [layerPoint, add_sub_cancel_left]
    exact layer_slack (P r) (hP.poloidal r) (y r)
  have hd (r : Vec3) (hr : r ∈ slab H) : DifferentiableAt ℝ P r :=
    (hP.contDiffOn.contDiffAt ((isOpen_lt continuous_const (continuous_apply 2)).mem_nhds hr.1)).differentiableAt one_ne_zero
  have hPi (i : Fin 3) : ContDiffOn ℝ 1 (fun r => P r i) (slab H) :=
    contDiffOn_pi.mp (hP.contDiffOn.mono (slab_subset_corona H)) i
  refine ⟨(hBc.mono (slab_subset H)).aestronglyMeasurable hm, fun i j => hcell (hQc i j), hcell hpc,
    Eventually.of_forall fun r => (Shear.shorIff _ _).mpr (hpsd r), ?_, ⟨fun i j => ?_, ?_, ?_, ?_⟩,
    fun s => (layerPoint P y p₀).B (photo s), fun s => (layerPoint P y p₀).Q (photo s),
    hasTrace_of_continuousOn isCompact_Icc hBc, hasStressTrace_of_continuousOn isCompact_Icc hQc,
    Eventually.of_forall fun s => ⟨rfl, hpsd (photo s)⟩⟩
  · have h1 : (layerPoint P y p₀).B = fun r => P r + y r • Pi.single 1 1 := by
      funext r i
      fin_cases i <;> simp [layerPoint, hP.poloidal]
    rw [h1]
    refine weakDivFree_layer (isOpen_slab H) hPi (fun r hr => ?_) hy (arcadeFun_shift hs)
    rw [← hP.divFree r hr.1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hasFDerivAt_pi'.mp (hd r hr).hasFDerivAt j).fderiv]
    rfl
  · refine ContinuousOn.locallyIntegrableOn (ContinuousOn.mono ?_ (slab_subset H)) hm
    simp only [liftedStress, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, trace, diag]
    exact continuousOn_const.mul ((hQc i j).sub ((continuousOn_const.mul
      (continuousOn_finsetSum _ fun k _ => hQc k k)).mul continuousOn_const))
  · exact (hpc.mono (slab_subset H)).locallyIntegrableOn hm
  · have h1 : IntegrableOn (fun _ : Vec3 => (0 : ℝ)) (slab H) := integrableOn_zero
    simpa [layerPoint] using h1.locallyIntegrableOn
  · have h1 : (fun r => liftedStress ((layerPoint P y p₀).Q r) - (layerPoint P y p₀).p r • (1 : Mat3)) =
        fun r => (maxwellStress (P r) - p₀ • (1 : Mat3)) + (y r ^ 2 / (4 * π)) • Matrix.single 1 1 1 :=
      funext fun r => layer_stress (P r) (hP.poloidal r) (y r) _ p₀
    have h2 : (fun r => ((layerPoint P y p₀).ρ r * g (r 2)) • zhat) = 0 := by
      funext r
      simp [layerPoint]
    rw [h1, h2]
    refine weakDiv_layer (isOpen_slab H) (fun i j => ?_) (fun r hr => ?_) ((hy.pow 2).div_const _)
      fun r t => by rw [arcadeFun_shift hs]
    · simp only [maxwellStress_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact (contDiffOn_const.mul (((hPi i).mul (hPi j)).sub ((contDiffOn_const.mul
        (ContDiffOn.sum fun k _ => (hPi k).mul (hPi k))).mul contDiffOn_const))).sub contDiffOn_const
    · rw [← (sec2_divStress_proof P r (hd r hr) (hP.divFree r hr.1)).2 (hP.curlFree r hr.1)]
      funext i
      simp only [divMat, Matrix.sub_apply, fderiv_sub_const]

omit hy in
theorem layer_class (hs : IsArcadeFun L y) (p₀ : ℝ) : layerPoint P y p₀ ∈ arcadeClass L := by
  have h1 (r : Vec3) := hP.symm r
  have h2 (r : Vec3) := hs r
  refine ⟨fun r => ⟨?_, fun t => ?_⟩, fun r => ⟨?_, fun t => ?_⟩, fun r => ⟨?_, fun t => ?_⟩, fun r => ⟨rfl, fun t => rfl⟩⟩ <;>
    simp only [layerPoint, (h1 r).1, (h2 r).1, (h1 r).2, (h2 r).2]

omit hy in
theorem layer_value (p₀ : ℝ) : (layerPoint P y p₀).objective (arcadeCell L H) P =
    1 / (8 * π) * ∫ r in arcadeCell L H, (y r ^ 2 + 3 * (eucl (P r) * |y r|)) := by
  unfold ShorPoint.objective
  congr 2
  funext r
  exact layer_objective (P r) (hP.poloidal r) (y r) _

end Layer

/-- A continuous function that is zero on `[1, ∞)` is bounded on `[0, ∞)`. -/
theorem exists_profile_bound {f : ℝ → ℝ} (hf : Continuous f) (h1 : ∀ s, 1 ≤ s → f s = 0) :
    ∃ K, 0 ≤ K ∧ ∀ s, 0 ≤ s → |f s| ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hf.continuousOn
  refine ⟨K, (norm_nonneg _).trans (hK 0 ⟨le_rfl, zero_le_one⟩), fun s hs => ?_⟩
  by_cases h : s ≤ 1
  · exact hK s ⟨hs, h⟩
  · rw [h1 s (not_le.mp h).le, abs_zero]
    exact (norm_nonneg _).trans (hK 0 ⟨le_rfl, zero_le_one⟩)

/-! ## The value of the relaxation -/

theorem le_zero_of_order {a : EReal} {K η : ℝ} (hη : 0 < η)
    (h : ∀ ε, 0 < ε → ε < η → a ≤ ((K * ε : ℝ) : EReal)) : a ≤ 0 := by
  have h1 : Tendsto (fun ε : ℝ => ((K * ε : ℝ) : EReal)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Continuous fun ε : ℝ => ((K * ε : ℝ) : EReal) := continuous_coe_real_ereal.comp (by fun_prop)
    have h3 := h2.tendsto 0
    rw [mul_zero, EReal.coe_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT hη] with ε hε using h ε hε.1 hε.2

/-- If feasible points of the class have objectives of order `ε`, then the value of the relaxation is zero. -/
theorem shorValue_eq_zero {Ω D : Set Vec3} (hD : D ⊆ Ω) {S : Set (Fin 2 → ℝ)} {g : ℝ → ℝ}
    {U : (Fin 2 → ℝ) → Vec3 → Mat3 → Prop} {Kc : Set ShorPoint} {P : Vec3 → Vec3} {K η : ℝ} (hη : 0 < η)
    (h : ∀ ε, 0 < ε → ε < η → ∃ x : ShorPoint, x.IsFeasible Ω D S g U ∧ x ∈ Kc ∧ x.objective D P ≤ K * ε) :
    shorValue Ω D S g U Kc P = 0 := by
  refine le_antisymm (le_zero_of_order (K := K) hη fun ε h1 h2 => ?_) (le_sInf ?_)
  · obtain ⟨x, hx, hc, hv⟩ := h ε h1 h2
    exact le_trans (b := ((x.objective D P : ℝ) : EReal)) (sInf_le ⟨x, hx, hc, rfl⟩) (EReal.coe_le_coe_iff.mpr hv)
  · rintro e ⟨x, hx, -, rfl⟩
    refine EReal.coe_nonneg.mpr (mul_nonneg (by positivity) (integral_nonneg_of_ae ?_))
    filter_upwards [ae_mono (Measure.restrict_mono hD le_rfl) hx.moment] with r hr
    exact (thm3_objective_nonneg_proof _ _ (P r) hr).2

/-- The shear `f(z/ε) b(x)` of a layer is continuous and at most of the size of the boundary value. -/
theorem shear_continuous {f b : ℝ → ℝ} (hf : Continuous f) (hb : Continuous b) (ε : ℝ) :
    Continuous fun r : Vec3 => f (r 2 / ε) * b (r 0) := by fun_prop

theorem shear_eq_zero {f b : ℝ → ℝ} (h1 : ∀ s, 1 ≤ s → f s = 0) {ε : ℝ} (hε : 0 < ε) {r : Vec3} (hr : ε ≤ r 2) :
    f (r 2 / ε) * b (r 0) = 0 := by rw [h1 _ ((one_le_div hε).mpr hr), zero_mul]

theorem abs_shear_le {f b : ℝ → ℝ} {F β : ℝ} (hF0 : 0 ≤ F) (hF : ∀ s, 0 ≤ s → |f s| ≤ F) {ε : ℝ} (hε : 0 < ε) {r : Vec3}
    (hr : 0 ≤ r 2) (hβ : |b (r 0)| ≤ β) : |f (r 2 / ε) * b (r 0)| ≤ F * β := by
  rw [abs_mul]
  exact mul_le_mul (hF _ (div_nonneg hr hε.le)) hβ (abs_nonneg _) hF0

end Pinning

/-- **Corollary 3A**, equation (15): a slack `R` acts as the pressure tensor `P_eff(R)`, an isotropic slack `8π p_eff I₃` as a gas
pressure, at the cost `3 p_eff`. `P_eff(R)` is positive semidefinite if and only if the largest eigenvalue of `R` is at most
half the trace. For a slack of rank `1` it is not. -/
theorem slack_as_pressure (B : Vec3) (R : Mat3) (hR : R.PosSemidef) (peff : ℝ) :
    liftedStress (vecMulVec B B + R) = maxwellStress B - effPressure R ∧
      ((effPressure R).PosSemidef ↔ ∀ v, v ⬝ᵥ (R *ᵥ v) ≤ 1 / 2 * R.trace * (v ⬝ᵥ v)) ∧
      (∀ e : Vec3, e ≠ 0 → ¬(effPressure (vecMulVec e e)).PosSemidef) ∧
      liftedStress (vecMulVec B B + (8 * π * peff) • (1 : Mat3)) = maxwellStress B - peff • (1 : Mat3) ∧
      1 / (8 * π) * (vecMulVec B B + (8 * π * peff) • (1 : Mat3)).trace = (B ⬝ᵥ B) / (8 * π) + 3 * peff := by
  refine ⟨cor3A_split_proof B R, cor3A_peff_psd_proof R hR.isHermitian.isSymm, fun e he h => ?_,
    (cor3A_isotropic_proof B peff).1, (cor3A_isotropic_proof B peff).2⟩
  have hs : (vecMulVec e e).IsSymm := transpose_vecMulVec e e
  have h1 := (cor3A_peff_psd_proof _ hs).mp h e
  have hpos : 0 < e ⬝ᵥ e := by simpa using dotProduct_star_self_pos_iff.mpr he
  rw [trace_vecMulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul] at h1
  nlinarith [mul_pos hpos hpos]

/-- **Corollary 3A (1) (i).** Without pinned boundary stress, every equilibrium without gravity whose pressure `p > 0` has boundary
values `p₀` is feasible for the class `𝒦_FF`, with the slack `8π p I₃`, and the objective is `Ẽ_free(Ω_B) + 3 ∫ p`. -/
theorem pressure_as_slack {C : Cutout} {B : Vec3 → Vec3} {p : Vec3 → ℝ} {Bobs : (Fin 2 → ℝ) → Vec3}
    (h : C.IsEquilibrium 0 B p 0 Bobs) (hp : ∀ r ∈ C.box, 0 < p r) {p₀ : (Fin 2 → ℝ) → ℝ}
    (hm : AEStronglyMeasurable p₀ (volume.restrict C.base))
    (ht : Tendsto (fun z => ∫⁻ s in C.base, ENNReal.ofReal |p (lift s z) - p₀ s|) toPhotosphere (𝓝 0)) :
    let x : ShorPoint := ⟨B, fun r => vecMulVec (B r) (B r) + (8 * π * p r) • (1 : Mat3), 0, 0⟩
    x.IsFeasible C.box C.box C.base 0 (unpinnedBoundary Bobs) ∧ x ∈ forceFreeClass C.box ∧
      x.objective C.box (C.pot Bobs) = C.freeEnergy B Bobs + 3 * ∫ r in C.box, p r := by
  intro x
  have hπ := Real.pi_pos
  have hbase := Hierarchy.measurableSet_base C
  have hbal := h.mhs.balanced
  have hstress (r : Vec3) : liftedStress (x.Q r) = maxwellStress (B r) - p r • (1 : Mat3) :=
    (cor3A_isotropic_proof (B r) (p r)).1
  have hp₀ := Pinning.limit_nonneg hp hm ht
  refine ⟨⟨h.mhs.measurable, fun i j => ?_, integrableOn_zero, ?_, h.mhs.divFree, ⟨fun i j => ?_, ?_, ?_, ?_⟩,
    Bobs, fun s => vecMulVec (Bobs s) (Bobs s) + (8 * π * p₀ s) • (1 : Mat3), h.trace, ?_, ?_⟩, fun r _ => ⟨rfl, rfl⟩, ?_⟩
  · exact (Hierarchy.integrable_mul_apply h.mhs.measurable h.finite_energy i j).add
      ((h.pressure.const_mul (8 * π)).mul_const ((1 : Mat3) i j))
  · refine ae_restrict_of_forall_mem (Hierarchy.measurableSet_box C) fun r hr => (Shear.shorIff _ _).mpr ?_
    rw [add_sub_cancel_left]
    exact PosSemidef.one.smul (by have := hp r hr; positivity)
  · simp only [hstress]
    have h1 : IntegrableOn (fun r => p r * (1 : Mat3) i j) C.box := h.pressure.mul_const _
    exact (hbal.stress i j).sub h1.locallyIntegrableOn
  · exact integrableOn_zero.locallyIntegrableOn
  · have h1 : IntegrableOn (fun _ : Vec3 => (0 : ℝ)) C.box := integrableOn_zero
    simpa using h1.locallyIntegrableOn
  · have h1 : (fun r => liftedStress (x.Q r) - x.p r • (1 : Mat3)) =
        fun r => maxwellStress (B r) - p r • (1 : Mat3) := by
      funext r
      change liftedStress (x.Q r) - (0 : ℝ) • (1 : Mat3) = _
      rw [hstress, zero_smul, sub_zero]
    rw [h1]
    exact hbal.balance
  · exact Pinning.hasStressTrace_pressure (h.trace.vecMulVec hbase h.memLp_obs) hm ht
      (Hierarchy.aesm_slice (Hierarchy.base_below_box C) h.pressure.1)
  · filter_upwards [hp₀] with s hs
    refine ⟨rfl, ?_⟩
    rw [add_sub_cancel_left]
    exact PosSemidef.one.smul (by positivity)
  · have hd : MemLp (fun r => B r - C.pot Bobs r) 2 (volume.restrict C.box) :=
      (Hierarchy.memLp_of_dot h.mhs.measurable h.finite_energy).sub
        (Hierarchy.memLp_pot (Hierarchy.memLp_apply h.memLp_obs 2))
    have hi := integrable_dot_self hd
    calc
      x.objective C.box (C.pot Bobs) = 1 / (8 * π) * ∫ r in C.box,
          ((B r - C.pot Bobs r) ⬝ᵥ (B r - C.pot Bobs r) + 24 * π * p r) := by
        unfold ShorPoint.objective
        congr 2
        funext r
        change (vecMulVec (B r) (B r) + (8 * π * p r) • (1 : Mat3)).trace - 2 * (C.pot Bobs r ⬝ᵥ B r) +
          C.pot Bobs r ⬝ᵥ C.pot Bobs r = _
        rw [trace_add, trace_vecMulVec, trace_smul, trace_one, Fintype.card_fin, sub_dotProduct, dotProduct_sub,
          dotProduct_sub, dotProduct_comm (B r) (C.pot Bobs r), smul_eq_mul]
        push_cast
        ring
      _ = _ := by
        rw [integral_add hi (h.pressure.const_mul _), integral_const_mul, Cutout.freeEnergy, energy]
        field_simp
        ring

/-! ## A layer with a smooth pressure -/

namespace Pinning

/-- The point of the relaxation with the shear `y`, the potential field `P`, the matrix `P Pᵀ + 8π q I₃` and the pressure
`p₀ - q`. -/
noncomputable def smoothPoint (P : Vec3 → Vec3) (y q : Vec3 → ℝ) (p₀ : ℝ) : ShorPoint :=
  ⟨fun r => ![P r 0, y r, P r 2], fun r => vecMulVec (P r) (P r) + (8 * π * q r) • (1 : Mat3), fun r => p₀ - q r, 0⟩

/-- The stress of this point is the stress of the potential field and a constant pressure. -/
theorem smooth_stress (v : Vec3) (q p₀ : ℝ) :
    liftedStress (vecMulVec v v + (8 * π * q) • (1 : Mat3)) - (p₀ - q) • (1 : Mat3) =
      maxwellStress v - p₀ • (1 : Mat3) := by
  rw [(slack_as_pressure v 0 PosSemidef.zero q).2.2.2.1, sub_sub, ← add_smul, add_sub_cancel]

/-- The slack is positive semidefinite if `8π q` is at least `y² + |P| |y|`. -/
theorem smooth_slack (v : Vec3) (hv : v 1 = 0) (y q : ℝ) (h : (y ^ 2 + eucl v * |y|) / (8 * π) ≤ q) :
    (vecMulVec v v + (8 * π * q) • (1 : Mat3) - vecMulVec ![v 0, y, v 2] ![v 0, y, v 2]).PosSemidef := by
  have hπ := Real.pi_pos
  rw [div_le_iff₀ (by positivity)] at h
  have h0 : 0 ≤ eucl v * |y| := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have hd : ∀ i : Fin 3, 0 ≤ (![8 * π * q - eucl v * |y|, 8 * π * q - y ^ 2 - eucl v * |y|,
      8 * π * q - eucl v * |y|] : Vec3) i := by
    intro i
    fin_cases i
    · change 0 ≤ 8 * π * q - eucl v * |y|
      nlinarith [sq_nonneg y]
    · change 0 ≤ 8 * π * q - y ^ 2 - eucl v * |y|
      linarith
    · change 0 ≤ 8 * π * q - eucl v * |y|
      nlinarith [sq_nonneg y]
  have h1 := (layer_slack v hv y).add (PosSemidef.diagonal hd)
  convert h1 using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply, hv] <;> ring

theorem smooth_objective (v : Vec3) (hv : v 1 = 0) (y q : ℝ) :
    (vecMulVec v v + (8 * π * q) • (1 : Mat3)).trace - 2 * (v ⬝ᵥ ![v 0, y, v 2]) + v ⬝ᵥ v = 24 * π * q := by
  rw [trace_add, trace_vecMulVec, trace_smul, trace_one]
  simp [dotProduct, Fin.sum_univ_three, hv]
  ring

/-- A shear `F β` with `0 ≤ F ≤ 1` needs at most the pressure `p₀ F` if `β` needs at most `p₀`. -/
theorem smooth_bound {F β e p₀ : ℝ} (hF : 0 ≤ F) (hF1 : F ≤ 1) (h : (β ^ 2 + e * |β|) / (8 * π) ≤ p₀) :
    ((F * β) ^ 2 + e * |F * β|) / (8 * π) ≤ p₀ * F := by
  have hπ := Real.pi_pos
  rw [div_le_iff₀ (by positivity)] at h ⊢
  rw [abs_mul, abs_of_nonneg hF]
  have h1 : 0 ≤ F * (1 - F) * β ^ 2 := mul_nonneg (mul_nonneg hF (sub_nonneg.mpr hF1)) (sq_nonneg β)
  have h2 : F * (β ^ 2 + e * |β|) ≤ F * (p₀ * (8 * π)) := mul_le_mul_of_nonneg_left h hF
  nlinarith

section Smooth

variable {L H : ℝ} {P : Vec3 → Vec3} (hP : IsPotentialArcade L P) {y q : Vec3 → ℝ}

include hP

theorem smooth_moment_continuousOn (hq : Continuous q) (p₀ : ℝ) (i j : Fin 3) :
    ContinuousOn (fun r => (smoothPoint P y q p₀).Q r i j) {r | 0 ≤ r 2} :=
  ((apply_continuousOn hP i).mul (apply_continuousOn hP j)).add
    ((continuous_const.mul hq).mul continuous_const).continuousOn

/-- The point satisfies all constraints of the relaxation with the unpinned boundary condition. -/
theorem smooth_feasible (hy : Continuous y) (hq : Continuous q) (hs : IsArcadeFun L y) (p₀ : ℝ) (g : ℝ → ℝ)
    (hle : ∀ r ∈ slab H, (y r ^ 2 + eucl (P r) * |y r|) / (8 * π) ≤ q r)
    (hle0 : ∀ s, (y (photo s) ^ 2 + eucl (P (photo s)) * |y (photo s)|) / (8 * π) ≤ q (photo s)) :
    (smoothPoint P y q p₀).IsFeasible (slab H) (arcadeCell L H) (arcadeBase L) g
      (unpinnedBoundary fun s => ![P (photo s) 0, y (photo s), P (photo s) 2]) := by
  have hBc : ContinuousOn (smoothPoint P y q p₀).B {r | 0 ≤ r 2} := layer_field_continuousOn hP hy p₀
  have hQc := smooth_moment_continuousOn hP (y := y) hq p₀
  have hpc : Continuous (smoothPoint P y q p₀).p := continuous_const.sub hq
  have hm := (isOpen_slab H).measurableSet
  have hcell {F : Vec3 → ℝ} (hF : ContinuousOn F {r | 0 ≤ r 2}) : IntegrableOn F (arcadeCell L H) :=
    ((hF.mono (Icc_subset_upper L H)).integrableOn_compact isCompact_Icc).mono_set (arcadeCell_subset_Icc L H)
  have hd (r : Vec3) (hr : r ∈ slab H) : DifferentiableAt ℝ P r :=
    (hP.contDiffOn.contDiffAt ((isOpen_lt continuous_const (continuous_apply 2)).mem_nhds hr.1)).differentiableAt one_ne_zero
  have hPi (i : Fin 3) : ContDiffOn ℝ 1 (fun r => P r i) (slab H) :=
    contDiffOn_pi.mp (hP.contDiffOn.mono (slab_subset_corona H)) i
  refine ⟨(hBc.mono (slab_subset H)).aestronglyMeasurable hm, fun i j => hcell (hQc i j), hcell hpc.continuousOn,
    ae_restrict_of_forall_mem hm fun r hr =>
      (Shear.shorIff _ _).mpr (smooth_slack (P r) (hP.poloidal r) (y r) (q r) (hle r hr)),
    (layer_feasible (H := H) hP hy hs p₀ g).divFree, ⟨fun i j => ?_, hpc.continuousOn.locallyIntegrableOn hm, ?_, ?_⟩,
    fun s => (smoothPoint P y q p₀).B (photo s), fun s => (smoothPoint P y q p₀).Q (photo s),
    hasTrace_of_continuousOn isCompact_Icc hBc, hasStressTrace_of_continuousOn isCompact_Icc hQc,
    Eventually.of_forall fun s => ⟨rfl, smooth_slack (P (photo s)) (hP.poloidal _) (y (photo s)) (q (photo s)) (hle0 s)⟩⟩
  · refine ContinuousOn.locallyIntegrableOn (ContinuousOn.mono ?_ (slab_subset H)) hm
    simp only [liftedStress, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, trace, diag]
    exact continuousOn_const.mul ((hQc i j).sub ((continuousOn_const.mul
      (continuousOn_finsetSum _ fun k _ => hQc k k)).mul continuousOn_const))
  · have h1 : IntegrableOn (fun _ : Vec3 => (0 : ℝ)) (slab H) := integrableOn_zero
    simpa [smoothPoint] using h1.locallyIntegrableOn
  · have h1 : (fun r => liftedStress ((smoothPoint P y q p₀).Q r) - (smoothPoint P y q p₀).p r • (1 : Mat3)) =
        fun r => (maxwellStress (P r) - p₀ • (1 : Mat3)) + (0 : ℝ) • Matrix.single 1 1 1 := by
      funext r
      rw [zero_smul, add_zero]
      exact smooth_stress (P r) (q r) p₀
    have h2 : (fun r => ((smoothPoint P y q p₀).ρ r * g (r 2)) • zhat) = 0 := by
      funext r
      simp [smoothPoint]
    rw [h1, h2]
    refine weakDiv_layer (m := fun _ => 0) (isOpen_slab H) (fun i j => ?_) (fun r hr => ?_) continuous_const fun _ _ => rfl
    · simp only [maxwellStress_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact (contDiffOn_const.mul (((hPi i).mul (hPi j)).sub ((contDiffOn_const.mul
        (ContDiffOn.sum fun k _ => (hPi k).mul (hPi k))).mul contDiffOn_const))).sub contDiffOn_const
    · rw [← (sec2_divStress_proof P r (hd r hr) (hP.divFree r hr.1)).2 (hP.curlFree r hr.1)]
      funext i
      simp only [divMat, Matrix.sub_apply, fderiv_sub_const]

theorem smooth_class (hs : IsArcadeFun L y) (hq : IsArcadeFun L q) (p₀ : ℝ) : smoothPoint P y q p₀ ∈ arcadeClass L := by
  have h1 (r : Vec3) := hP.symm r
  have h2 (r : Vec3) := hs r
  have h3 (r : Vec3) := hq r
  refine ⟨fun r => ⟨?_, fun t => ?_⟩, fun r => ⟨?_, fun t => ?_⟩, fun r => ⟨?_, fun t => ?_⟩, fun r => ⟨rfl, fun t => rfl⟩⟩ <;>
    simp only [smoothPoint, (h1 r).1, (h2 r).1, (h3 r).1, (h1 r).2, (h2 r).2, (h3 r).2]

theorem smooth_value (p₀ : ℝ) :
    (smoothPoint P y q p₀).objective (arcadeCell L H) P = 3 * ∫ r in arcadeCell L H, q r := by
  have hπ := Real.pi_pos
  have h : (fun r => ((smoothPoint P y q p₀).Q r).trace - 2 * (P r ⬝ᵥ (smoothPoint P y q p₀).B r) + P r ⬝ᵥ P r) =
      fun r => 24 * π * q r := funext fun r => smooth_objective (P r) (hP.poloidal r) (y r) (q r)
  unfold ShorPoint.objective
  rw [h, integral_const_mul]
  field_simp
  ring

/-- The bound for the pressure near the photosphere holds on the photosphere, too. -/
theorem smooth_bound_photo (hH : 0 < H) {b : ℝ → ℝ} {p₀ η : ℝ} (hη : 0 < η)
    (hp₀ : ∀ r ∈ slab H, r 2 < η → (b (r 0) ^ 2 + eucl (P r) * |b (r 0)|) / (8 * π) ≤ p₀) (s : Fin 2 → ℝ) :
    (b (s 0) ^ 2 + eucl (P (photo s)) * |b (s 0)|) / (8 * π) ≤ p₀ := by
  let γ : ℝ → Vec3 := fun z => ![s 0, s 1, z]
  have hγ : Continuous γ := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact continuous_id
  have h1 : Tendsto (fun z => P (γ z)) (𝓝[>] 0) (𝓝 (P (γ 0))) := by
    refine (hP.continuousOn (γ 0) (le_refl (0 : ℝ))).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · exact (hγ.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using le_of_lt hz
  have h2 : Tendsto (fun z => (b (s 0) ^ 2 + eucl (P (γ z)) * |b (s 0)|) / (8 * π)) (𝓝[>] 0)
      (𝓝 ((b (s 0) ^ 2 + eucl (P (γ 0)) * |b (s 0)|) / (8 * π))) :=
    (((continuous_eucl.tendsto _).comp h1).mul_const _ |>.const_add _).div_const _
  refine le_of_tendsto h2 ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hη hH)] with z hz
  exact hp₀ (γ z) ⟨hz.1, hz.2.trans_le (min_le_right _ _)⟩ (hz.2.trans_le (min_le_left _ _))

/-- On a periodic arcade the pressure that the sheared component needs is bounded. -/
theorem smooth_exists_bound (hL : 0 < L) {b : ℝ → ℝ} (hb : Continuous b) (hper : ∀ x, b (x + L) = b x) :
    ∃ p₀, ∀ r ∈ slab H, (b (r 0) ^ 2 + eucl (P r) * |b (r 0)|) / (8 * π) ≤ p₀ := by
  let G : Vec3 → ℝ := fun r => (b (r 0) ^ 2 + eucl (P r) * |b (r 0)|) / (8 * π)
  have hb0 : Continuous fun r : Vec3 => b (r 0) := hb.comp (continuous_apply 0)
  have hG : ContinuousOn G {r | 0 ≤ r 2} :=
    ((hb0.pow 2).continuousOn.add ((continuous_eucl.comp_continuousOn hP.continuousOn).mul hb0.abs.continuousOn)).div_const _
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (![0, 0, 0] : Vec3)) (b := ![L, 1, H])).exists_bound_of_continuousOn
    (hG.mono (Icc_subset_upper L H))
  refine ⟨K, fun r hr => ?_⟩
  have h1 : G r = G ![r 0, 0, r 2] := by
    change (b (r 0) ^ 2 + eucl (P r) * |b (r 0)|) / (8 * π) =
      (b (r 0) ^ 2 + eucl (P ![r 0, 0, r 2]) * |b (r 0)|) / (8 * π)
    rw [(hP.symm r).2 0]
  have h2 : Function.Periodic (fun x => G ![x, 0, r 2]) L := by
    intro x
    change (b (x + L) ^ 2 + eucl (P ![x + L, 0, r 2]) * |b (x + L)|) / (8 * π) =
      (b x ^ 2 + eucl (P ![x, 0, r 2]) * |b x|) / (8 * π)
    have h3 : P ![x + L, 0, r 2] = P ![x, 0, r 2] := (hP.symm ![x, 0, r 2]).1
    rw [hper, h3]
  obtain ⟨x, hx, h3⟩ := h2.exists_mem_Ico₀ hL (r 0)
  change G r ≤ K
  rw [h1, show G ![r 0, 0, r 2] = G ![x, 0, r 2] from h3]
  refine (le_abs_self _).trans (hK _ ⟨fun i => ?_, fun i => ?_⟩)
  · fin_cases i
    · exact hx.1
    · exact le_rfl
    · exact hr.1.le
  · fin_cases i
    · exact hx.2.le
    · exact zero_le_one
    · exact hr.2.le

end Smooth

end Pinning

/-- **Corollary 3A (1) (ii)**, the explicit boundary layer: a periodic arcade with a periodic potential field `P` that has no
component along the arcade and is continuous up to the photosphere, and with any continuous sheared component `b(x)` with the
same period on the photosphere. Let `p₀ ≥ (b² + |P| |b|)/(8π)` in the part `z < η` of the slab. Let `f` be continuously
differentiable with `0 ≤ f ≤ 1`, `f(0) = 1`, and `f(s) = 0` for `s ≥ 1`. For `0 < ε ≤ η` the field
`B_ε = (P_x, f(z/ε) b(x), P_z)`, the matrix `Q_ε = P Pᵀ + 8π p₀ f(z/ε) I₃` and the pressure `p₀ (1 - f(z/ε))`, without
density, satisfy all constraints with the unpinned boundary condition. The pressure is continuously differentiable and lies
between `0` and `p₀`, and the objective is at most `3 L p₀ ε`. -/
theorem unpinned_layer {L H : ℝ} (hL : 0 < L) (hH : 0 < H) {P : Vec3 → Vec3} (hP : IsPotentialArcade L P) {b : ℝ → ℝ}
    (hb : Continuous b) (hper : ∀ x, b (x + L) = b x) (g : ℝ → ℝ) {p₀ η : ℝ} (hη : 0 < η)
    (hp₀ : ∀ r ∈ slab H, r 2 < η → (b (r 0) ^ 2 + eucl (P r) * |b (r 0)|) / (8 * π) ≤ p₀) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hf1 : ∀ s, 0 ≤ f s ∧ f s ≤ 1) (h0 : f 0 = 1) (h1 : ∀ s, 1 ≤ s → f s = 0) :
    let Bobs := fun s : Fin 2 → ℝ => ![P (photo s) 0, b (s 0), P (photo s) 2]
    let x := fun ε : ℝ =>
      (⟨fun r => ![P r 0, f (r 2 / ε) * b (r 0), P r 2],
        fun r => vecMulVec (P r) (P r) + (8 * π * (p₀ * f (r 2 / ε))) • (1 : Mat3), fun r => p₀ - p₀ * f (r 2 / ε), 0⟩ : ShorPoint)
    ∀ ε > 0, ε ≤ η → (x ε).IsFeasible (slab H) (arcadeCell L H) (arcadeBase L) g (unpinnedBoundary Bobs) ∧
      x ε ∈ arcadeClass L ∧ ContDiff ℝ 1 (x ε).p ∧ (∀ r, 0 ≤ (x ε).p r ∧ (x ε).p r ≤ p₀) ∧
      (x ε).objective (arcadeCell L H) P ≤ 3 * L * p₀ * ε := by
  intro Bobs x ε hε hεη
  have hπ := Real.pi_pos
  have hp : 0 ≤ p₀ := by
    have hm : 0 < min η H := lt_min hη hH
    have h3 := hp₀ ![0, 0, min η H / 2]
      ⟨half_pos hm, (half_lt_self hm).trans_le (min_le_right _ _)⟩ ((half_lt_self hm).trans_le (min_le_left _ _))
    have h4 : 0 ≤ eucl (P ![0, 0, min η H / 2]) := Real.sqrt_nonneg _
    exact le_trans (by positivity) h3
  let y : Vec3 → ℝ := fun r => f (r 2 / ε) * b (r 0)
  let q : Vec3 → ℝ := fun r => p₀ * f (r 2 / ε)
  have hy : Continuous y := Pinning.shear_continuous hf.continuous hb ε
  have hqd : ContDiff ℝ 1 q := contDiff_const.mul (hf.comp (by fun_prop : ContDiff ℝ 1 fun r : Vec3 => r 2 / ε))
  have hs : IsArcadeFun L y := by
    refine fun r => ⟨?_, fun _ => rfl⟩
    change f (r 2 / ε) * b (r 0 + L) = f (r 2 / ε) * b (r 0)
    rw [hper]
  have hq : IsArcadeFun L q := fun r => ⟨rfl, fun _ => rfl⟩
  have hobs : (fun s => ![P (photo s) 0, y (photo s), P (photo s) 2]) = Bobs := by
    funext s
    change ![P (photo s) 0, f (0 / ε) * b (s 0), P (photo s) 2] = ![P (photo s) 0, b (s 0), P (photo s) 2]
    rw [zero_div, h0, one_mul]
  have hq1 (r : Vec3) : 0 ≤ q r ∧ q r ≤ p₀ :=
    ⟨mul_nonneg hp (hf1 _).1, mul_le_of_le_one_right hp (hf1 _).2⟩
  refine ⟨?_, Pinning.smooth_class hP hs hq p₀, contDiff_const.sub hqd, fun r => ⟨sub_nonneg.mpr (hq1 r).2,
    sub_le_self _ (hq1 r).1⟩, ?_⟩
  · rw [← hobs]
    refine Pinning.smooth_feasible hP hy hqd.continuous hs p₀ g (fun r hr => ?_) fun s => ?_
    · by_cases hz : r 2 < η
      · exact Pinning.smooth_bound (hf1 _).1 (hf1 _).2 (hp₀ r hr hz)
      · have h3 : f (r 2 / ε) = 0 := h1 _ ((one_le_div hε).mpr (hεη.trans (not_lt.mp hz)))
        change ((f (r 2 / ε) * b (r 0)) ^ 2 + eucl (P r) * |f (r 2 / ε) * b (r 0)|) / (8 * π) ≤ p₀ * f (r 2 / ε)
        simp [h3]
    · have h3 := Pinning.smooth_bound_photo hP hH hη hp₀ s
      change ((f (0 / ε) * b (s 0)) ^ 2 + eucl (P (photo s)) * |f (0 / ε) * b (s 0)|) / (8 * π) ≤ p₀ * f (0 / ε)
      rw [zero_div, h0, one_mul, mul_one]
      exact h3
  · have hv : (x ε).objective (arcadeCell L H) P = 3 * ∫ r in arcadeCell L H, q r := Pinning.smooth_value (y := y) hP p₀
    have hi : IntegrableOn q (arcadeCell L H) :=
      (hqd.continuous.continuousOn.integrableOn_compact isCompact_Icc).mono_set (Pinning.arcadeCell_subset_Icc L H)
    have hle := Pinning.layer_integral_le (ε := ε) (M := p₀) hL.le zero_le_one hε hp hi
      (fun r _ => (hq1 r).2) fun r _ hz => ?_
    · rw [hv]
      refine (mul_le_mul_of_nonneg_left hle (by norm_num)).trans_eq ?_
      ring
    · change p₀ * f (r 2 / ε) = 0
      rw [h1 _ ((one_le_div hε).mpr hz), mul_zero]

/-- **Corollary 3A (1) (ii).** A periodic arcade with a periodic potential field `P` that has no component along the arcade
and is continuous up to the photosphere, and with any continuous sheared component `b(x)` with the same period on the
photosphere. Without pinned boundary stress the value of the relaxation is zero for every class `K` that contains all points of
arcades with a continuously differentiable pressure and without density. The class `𝒦_MHS^free` of the paper, with the pressure in
`H¹` and the density in `L²`, is such a class. The value is also zero for the part of `K` in the class `𝒦_MHS⁺`, if the bound for
the pressure is at every height at least a constant `p₀` with `p₀ ≥ (b² + |P| |b|)/(8π)` near the photosphere, and the bound for
the density is not negative. -/
theorem unpinned_collapse {L H : ℝ} (hL : 0 < L) (hH : 0 < H) {P : Vec3 → Vec3} (hP : IsPotentialArcade L P) {b : ℝ → ℝ}
    (hb : Continuous b) (hper : ∀ x, b (x + L) = b x) (g : ℝ → ℝ) {K : Set ShorPoint}
    (hK : ∀ x ∈ arcadeClass L, ContDiff ℝ 1 x.p → x.ρ = 0 → x ∈ K) :
    let Bobs := fun s : Fin 2 → ℝ => ![P (photo s) 0, b (s 0), P (photo s) 2]
    shorValue (slab H) (arcadeCell L H) (arcadeBase L) g (unpinnedBoundary Bobs) K P = 0 ∧
      ∀ (pmax ρmax : ℝ → ℝ) (p₀ η : ℝ), 0 < η → (∀ z ∈ Ioo 0 H, p₀ ≤ pmax z ∧ 0 ≤ ρmax z) →
        (∀ r ∈ slab H, r 2 < η → (b (r 0) ^ 2 + eucl (P r) * |b (r 0)|) / (8 * π) ≤ p₀) →
        shorValue (slab H) (arcadeCell L H) (arcadeBase L) g (unpinnedBoundary Bobs)
          (K ∩ boundedClass (slab H) pmax ρmax) P = 0 := by
  intro Bobs
  let f : ℝ → ℝ := fun s => Real.smoothTransition (1 - s)
  have hf : ContDiff ℝ 1 f := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have h0 : f 0 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hf1 (s : ℝ) : 0 ≤ f s ∧ f s ≤ 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h1 (s : ℝ) (hs : 1 ≤ s) : f s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  refine ⟨?_, fun pmax ρmax p₀ η hη hmax hsmall => ?_⟩
  · obtain ⟨p₀, hp₀⟩ := Pinning.smooth_exists_bound (H := H) hP hL hb hper
    refine Pinning.shorValue_eq_zero (K := 3 * L * p₀) (Pinning.arcadeCell_subset_slab L H) one_pos fun ε hε hε1 => ?_
    obtain ⟨hx, hc, hd, -, hv⟩ := unpinned_layer hL hH hP hb hper g one_pos (fun r hr _ => hp₀ r hr) hf hf1 h0 h1 ε hε hε1.le
    exact ⟨_, hx, hK _ hc hd rfl, hv⟩
  · refine Pinning.shorValue_eq_zero (K := 3 * L * p₀) (Pinning.arcadeCell_subset_slab L H) hη fun ε hε hεη => ?_
    obtain ⟨hx, hc, hd, hp, hv⟩ := unpinned_layer hL hH hP hb hper g hη hsmall hf hf1 h0 h1 ε hε hεη.le
    refine ⟨_, hx, ⟨hK _ hc hd rfl, ?_⟩, hv⟩
    exact ae_restrict_of_forall_mem (Pinning.isOpen_slab H).measurableSet fun r hr =>
      ⟨(hp r).1, (hp r).2.trans (hmax (r 2) hr).1, le_rfl, (hmax (r 2) hr).2⟩

/-- **Corollary 3A (2)**, exact pinning (`τ = 0`, with positive definite covariances): the slack vanishes on the photosphere, and
with it an isotropic pressure. For square-integrable observed values a test field from
`𝒞_Schur` with `𝒥(w) > 0` keeps the value of the relaxation positive. -/
theorem pinned_no_collapse {C : Cutout} {g : ℝ → ℝ} {Bobs : (Fin 2 → ℝ) → Vec3} {Cov : (Fin 2 → ℝ) → Mat3}
    (hC : ∀ s ∈ C.base, (Cov s).PosDef) :
    (∀ s ∈ C.base, ∀ b q, noisyBoundary Bobs Cov 0 s b q →
        q - vecMulVec b b = 0 ∧ ∀ peff : ℝ, q - vecMulVec b b = (8 * π * peff) • (1 : Mat3) → peff = 0) ∧
      (MemLp Bobs 2 (volume.restrict C.base) → ∀ ψ, C.IsSchur ψ → 0 < C.schurBound Bobs ψ →
        0 < C.shorBound g Bobs Cov 0 univ) := by
  refine ⟨fun s hs b q hq => ?_, fun h ψ hψ hpos => ?_⟩
  · obtain ⟨rfl, rfl⟩ := (noisyBoundary_zero (hC s hs)).mp hq
    refine ⟨sub_self _, fun peff hp => ?_⟩
    exact (cor3A_2_pinning_proof (Bobs s) 0 peff (add_zero _) ((sub_self _).symm.trans hp)).2
  · exact (EReal.coe_pos.mpr hpos).trans_le (schurBound_le_shorBound h hC hψ)

/-- **Corollary 3A (2)**, pinning alone is not enough: for the boundary values `(0, b(x), 0)` with continuous `b` there are
equilibria without gravity and without slack, `B_ε = (0, f(z/ε) b(x), 0)` with the pressure `p₀ - |B_ε|²/(8π)`, whose energy is at
most a constant times `ε`, for `f` continuously differentiable with `f(0) = 1` and `f(s) = 0` for `s ≥ 1`. So without gravity,
for exact boundary values (`τ = 0`) and for every positive definite covariance the value of the relaxation is `0` over all
points, and if `b` is continuously differentiable, also for every class `𝒦` that contains all points with a continuously
differentiable pressure and without density, as `𝒦_MHS^free` does. -/
theorem pinned_layer (C : Cutout) {b : ℝ → ℝ} (hb : Continuous b) (p₀ : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (h0 : f 0 = 1)
    (h1 : ∀ s, 1 ≤ s → f s = 0) :
    let Bobs := fun s : Fin 2 → ℝ => ![0, b (s 0), 0]
    ∃ K, ∀ ε > 0,
      C.IsEquilibrium 0 (fun r => ![0, f (r 2 / ε) * b (r 0), 0]) (fun r => p₀ - (f (r 2 / ε) * b (r 0)) ^ 2 / (8 * π)) 0
          Bobs ∧
        C.freeEnergy (fun r => ![0, f (r 2 / ε) * b (r 0), 0]) Bobs ≤ K * ε ∧
        ∀ Cov : (Fin 2 → ℝ) → Mat3, (∀ s ∈ C.base, (Cov s).PosDef) → C.shorBound 0 Bobs Cov 0 univ = 0 ∧
          (ContDiff ℝ 1 b → ∀ 𝒦 : Set ShorPoint, (∀ x : ShorPoint, ContDiff ℝ 1 x.p → x.ρ = 0 → x ∈ 𝒦) →
            C.shorBound 0 Bobs Cov 0 𝒦 = 0) := by
  intro Bobs
  have hπ := Real.pi_pos
  have hy (ε : ℝ) : Continuous fun r : Vec3 => f (r 2 / ε) * b (r 0) := Pinning.shear_continuous hf.continuous hb ε
  have hsh (ε : ℝ) (r : Vec3) (t : ℝ) : f ((r + t • Pi.single 1 1 : Vec3) 2 / ε) * b ((r + t • Pi.single 1 1 : Vec3) 0) =
      f (r 2 / ε) * b (r 0) := by simp
  have hBc (ε : ℝ) : Continuous fun r : Vec3 => (![0, f (r 2 / ε) * b (r 0), 0] : Vec3) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact hy ε
    · exact continuous_const
  have hint {F : Vec3 → ℝ} (hF : Continuous F) : IntegrableOn F C.box :=
    (hF.continuousOn.integrableOn_compact (Hierarchy.isCompact_closedBox C)).mono_set (Hierarchy.box_subset C)
  have hpc (ε : ℝ) : Continuous fun r : Vec3 => p₀ - (f (r 2 / ε) * b (r 0)) ^ 2 / (8 * π) :=
    continuous_const.sub (((hy ε).pow 2).div_const _)
  have hopen : IsOpen C.box := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hobs (ε : ℝ) : (fun s => (![0, f (photo s 2 / ε) * b (photo s 0), 0] : Vec3)) = Bobs := by
    funext s
    change (![0, f (0 / ε) * b (s 0), 0] : Vec3) = ![0, b (s 0), 0]
    rw [zero_div, h0, one_mul]
  have hstress (y : ℝ) : maxwellStress ![0, y, 0] - (p₀ - y ^ 2 / (8 * π)) • (1 : Mat3) =
      (-p₀) • (1 : Mat3) + (y ^ 2 / (4 * π)) • Matrix.single 1 1 1 := by
    simp only [maxwellStress]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
    fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_three] <;> field_simp <;> ring
  have heq (ε : ℝ) : C.IsEquilibrium 0 (fun r => ![0, f (r 2 / ε) * b (r 0), 0])
      (fun r => p₀ - (f (r 2 / ε) * b (r 0)) ^ 2 / (8 * π)) 0 Bobs := by
    refine ⟨⟨(hBc ε).aestronglyMeasurable, ?_, ⟨fun i j => ?_, (hint (hpc ε)).locallyIntegrableOn, ?_, ?_⟩⟩,
      hint ((hBc ε).dotProduct (hBc ε)), hint (hpc ε), ?_⟩
    · have h2 : (fun r : Vec3 => (![0, f (r 2 / ε) * b (r 0), 0] : Vec3)) =
          fun r => (0 : Vec3) + (f (r 2 / ε) * b (r 0)) • Pi.single 1 1 := by
        funext r i
        fin_cases i <;> simp
      rw [h2]
      exact Pinning.weakDivFree_layer hopen (F := fun _ => 0) (fun _ => contDiffOn_const) (fun r _ => by simp) (hy ε) (hsh ε)
    · refine (hint ?_).locallyIntegrableOn
      have hc (k : Fin 3) := (continuous_apply k).comp (hBc ε)
      simp only [maxwellStress, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, vecMulVec_apply]
      exact continuous_const.mul (((hc i).mul (hc j)).sub
        ((continuous_const.mul ((hBc ε).dotProduct (hBc ε))).mul continuous_const))
    · have h2 : IntegrableOn (fun _ : Vec3 => (0 : ℝ)) C.box := integrableOn_zero
      simpa using h2.locallyIntegrableOn
    · have h2 : (fun r : Vec3 => ((0 : Vec3 → ℝ) r * (0 : ℝ → ℝ) (r 2)) • zhat) = 0 := by
        funext r
        simp
      rw [h2]
      simp only [hstress]
      refine Pinning.weakDiv_layer hopen (N := fun _ => (-p₀) • (1 : Mat3))
        (m := fun r => (f (r 2 / ε) * b (r 0)) ^ 2 / (4 * π)) (fun _ _ => contDiffOn_const) (fun r _ => ?_)
        (((hy ε).pow 2).div_const _) fun r t => by simp only [hsh]
      funext i
      simp [divMat]
    · rw [← hobs ε]
      exact Pinning.hasTrace_of_continuousOn isCompact_Icc (hBc ε).continuousOn
  have hpot (r : Vec3) : C.pot Bobs r = 0 := by simp [Cutout.pot, potFieldOn, Bobs]
  obtain ⟨F, hF0, hF⟩ := Pinning.exists_profile_bound hf.continuous h1
  obtain ⟨β, hβ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (C.lo 0) (C.hi 0)) hb.continuousOn
  have hen (ε : ℝ) (hε : 0 < ε) : C.freeEnergy (fun r => ![0, f (r 2 / ε) * b (r 0), 0]) Bobs ≤
      1 / (8 * π) * ((C.hi 0 - C.lo 0) * (C.hi 1 - C.lo 1) * (F * β) ^ 2) * ε := by
    have h2 : C.freeEnergy (fun r => ![0, f (r 2 / ε) * b (r 0), 0]) Bobs =
        1 / (8 * π) * ∫ r in C.box, (f (r 2 / ε) * b (r 0)) ^ 2 := by
      unfold Cutout.freeEnergy energy
      congr 2
      funext r
      change (![0, f (r 2 / ε) * b (r 0), 0] - C.pot Bobs r) ⬝ᵥ (![0, f (r 2 / ε) * b (r 0), 0] - C.pot Bobs r) = _
      rw [hpot, sub_zero]
      simp [dotProduct, Fin.sum_univ_three]
      ring
    have hle := Pinning.layer_integral_le (M := (F * β) ^ 2) (F := fun r => (f (r 2 / ε) * b (r 0)) ^ 2) (H := C.H)
      (C.lo_lt_hi 0).le (C.lo_lt_hi 1).le hε (by positivity)
      (hint ((hy ε).pow 2)) (fun r hr => ?_) (fun r hr hz => ?_)
    · rw [h2, mul_assoc]
      refine mul_le_mul_of_nonneg_left (hle.trans_eq ?_) (by positivity)
      ring
    · have hr' := Hierarchy.box_subset C hr
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (Pinning.abs_shear_le hF0 hF hε (hr'.1 2) (hβ _ ⟨hr'.1 0, hr'.2 0⟩)) 2
    · simp only [Pinning.shear_eq_zero h1 hε hz]
      norm_num
  refine ⟨_, fun ε hε => ⟨heq ε, hen ε hε, fun Cov hC => ?_⟩⟩
  have key (K : Set ShorPoint) (hK : ∀ δ : ℝ, physicalPoint (fun r => ![0, f (r 2 / δ) * b (r 0), 0])
      (fun r => p₀ - (f (r 2 / δ) * b (r 0)) ^ 2 / (8 * π)) 0 ∈ K) : C.shorBound 0 Bobs Cov 0 K = 0 := by
    have hb' (δ : ℝ) := shorBound_le (g := 0) (Cov := Cov) (B := fun r => ![0, f (r 2 / δ) * b (r 0), 0])
      (p := fun r => p₀ - (f (r 2 / δ) * b (r 0)) ^ 2 / (8 * π)) (ρ := 0) (heq 1).memLp_obs hC K (le_refl (0 : ℝ))
    refine le_antisymm (Pinning.le_zero_of_order
      (K := 1 / (8 * π) * ((C.hi 0 - C.lo 0) * (C.hi 1 - C.lo 1) * (F * β) ^ 2)) one_pos fun δ hδ _ => ?_) (hb' 1).1
    exact ((hb' δ).2 Bobs (heq δ) (hK δ) (Eventually.of_forall fun s => by simp)).trans
      (EReal.coe_le_coe_iff.mpr (hen δ hδ))
  refine ⟨key univ fun δ => mem_univ _, fun hb1 K hK => key K fun δ => hK _ ?_ rfl⟩
  exact contDiff_const.sub ((((hf.comp (by fun_prop : ContDiff ℝ 1 fun r : Vec3 => r 2 / δ)).mul
    (hb1.comp (by fun_prop : ContDiff ℝ 1 fun r : Vec3 => r 0))).pow 2).div_const _)

set_option linter.unusedVariables false in
/-- **Corollary 3A (2)**, noise with a positive definite covariance `Σ_obs`: every boundary value `b'` within the noise is allowed
with `q = b' b'ᵀ`. If `B_obs + a e` and `B_obs - a e` are within the noise, their average keeps the field `B_obs` and has the
slack `a² e eᵀ`. The slack of every allowed pair is positive semidefinite, and its trace is at most `τ² tr Σ_obs`. -/
theorem noisy_slack {Bobs : (Fin 2 → ℝ) → Vec3} {Cov : (Fin 2 → ℝ) → Mat3} {s : Fin 2 → ℝ} (h : (Cov s).PosDef) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    (∀ b', (b' - Bobs s) ⬝ᵥ ((Cov s)⁻¹ *ᵥ (b' - Bobs s)) ≤ τ ^ 2 → noisyBoundary Bobs Cov τ s b' (vecMulVec b' b')) ∧
      (∀ (e : Vec3) (a : ℝ), (a • e) ⬝ᵥ ((Cov s)⁻¹ *ᵥ (a • e)) ≤ τ ^ 2 →
        noisyBoundary Bobs Cov τ s (Bobs s) (vecMulVec (Bobs s) (Bobs s) + a ^ 2 • vecMulVec e e)) ∧
      ∀ b q, noisyBoundary Bobs Cov τ s b q →
        (q - vecMulVec b b).PosSemidef ∧ (q - vecMulVec b b).trace ≤ τ ^ 2 * (Cov s).trace := by
  refine ⟨fun b' hb => subset_convexHull ℝ _ ⟨b', hb, rfl⟩, fun e a ha => ?_, fun b q hq => ?_⟩
  · have hp : noisyBoundary Bobs Cov τ s (Bobs s + a • e) (vecMulVec (Bobs s + a • e) (Bobs s + a • e)) :=
      subset_convexHull ℝ _ ⟨_, by simpa only [add_sub_cancel_left] using ha, rfl⟩
    have hm : noisyBoundary Bobs Cov τ s (Bobs s - a • e) (vecMulVec (Bobs s - a • e) (Bobs s - a • e)) := by
      refine subset_convexHull ℝ _ ⟨_, ?_, rfl⟩
      rw [sub_sub_cancel_left, mulVec_neg, neg_dotProduct_neg]
      exact ha
    have h2 := convex_convexHull ℝ _ hp hm (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨h3, h4⟩ := cor3A_2_noisy_proof (Bobs s) e a
    rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, ← smul_add, ← smul_add, h3, h4] at h2
    exact h2
  · obtain ⟨h1, h2⟩ := convexHull_min (Pinning.generators_subset h) (Pinning.convex_moments (Bobs s) _) hq
    refine ⟨h1, ?_⟩
    have h3 : 0 ≤ (b - Bobs s) ⬝ᵥ (b - Bobs s) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm b (Bobs s)] at h3
    rw [trace_sub, trace_vecMulVec]
    linarith

end SolarMHSVirial

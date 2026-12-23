-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs
public import SolarMHSVirial.Proofs.Thm4
public import SolarMHSVirial.Proofs.ShearBox

public section

/-!
# Theorem 4 (1): the first-order noise and its covariance
-/

namespace SolarMHSVirial

open Matrix Real MeasureTheory Set Filter Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

namespace NoiseExpansion

/-! ### The linear part -/

omit [DecidableEq ι] [DecidableEq κ] [Fintype κ] in
/-- The horizontal part of the first-order noise as a sum over the pixels. -/
theorem noiseJH_mulVec (dA : ℝ) (w : κ → ι → Fin 2 → ℝ) (Bz : ι → ℝ) (εH : ι → Fin 2 → ℝ) (k : κ) :
    (noiseJH dA w Bz *ᵥ fun a => εH a.1 a.2) k = dA / (4 * π) * ∑ j, ∑ c, (w k j c * Bz j) * εH j c := by
  simp only [mulVec, dotProduct, noiseJH, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => by ring

omit [DecidableEq ι] [DecidableEq κ] [Fintype κ] in
/-- The vertical part of the first-order noise as a sum over the pixels. -/
theorem noiseJz_mulVec (dA : ℝ) (w : κ → ι → Fin 2 → ℝ) (G : Fin 2 → Matrix ι ι ℝ) (BH : ι → Fin 2 → ℝ) (Bz εz : ι → ℝ)
    (k : κ) :
    (noiseJz dA w G BH Bz *ᵥ εz) k =
      dA / (4 * π) * ∑ j, ((∑ c, w k j c * (BH j c - (G c *ᵥ Bz) j)) - ∑ c, ((G c)ᵀ *ᵥ fun i => w k i c * Bz i) j) * εz j := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

/-! ### Matrix algebra -/

/-- The entries of `A M Bᵀ`. -/
theorem triple_apply {α β γ δ : Type*} [Fintype α] [Fintype β] (A : Matrix γ α ℝ) (M : Matrix α β ℝ) (B : Matrix δ β ℝ)
    (k : γ) (l : δ) : (A * M * Bᵀ) k l = (fun a => A k a) ⬝ᵥ (M *ᵥ fun b => B l b) := by
  rw [Matrix.mul_assoc]
  rfl

/-- The quadratic form of `A M Bᵀ`. -/
theorem triple_form {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (A : Matrix γ α ℝ) (M : Matrix α β ℝ)
    (B : Matrix δ β ℝ) (c : γ → ℝ) (d : δ → ℝ) : c ⬝ᵥ ((A * M * Bᵀ) *ᵥ d) = (Aᵀ *ᵥ c) ⬝ᵥ (M *ᵥ (Bᵀ *ᵥ d)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec c A, ← mulVec_transpose]

/-- The quadratic form of a diagonal matrix with squares on the diagonal. -/
theorem diagonal_form {α : Type*} [Fintype α] [DecidableEq α] (σ x : α → ℝ) :
    x ⬝ᵥ (diagonal (fun a => σ a ^ 2) *ᵥ x) = ∑ a, (x a * σ a) ^ 2 := by
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun a _ => by ring

/-! ### Second moments of linear combinations -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α β : Type*} [Fintype α] [Fintype β]

/-- A linear combination of square-integrable functions is square-integrable. -/
theorem memLp_dot {X : α → Ω → ℝ} (hX : ∀ a, MemLp (X a) 2 P) (u : α → ℝ) : MemLp (fun ω => u ⬝ᵥ fun a => X a ω) 2 P :=
  memLp_finsetSum Finset.univ fun a _ => (hX a).const_mul (u a)

/-- The product of two linear combinations of square-integrable functions is integrable. -/
theorem integrable_dot_mul_dot {X : α → Ω → ℝ} {Y : β → Ω → ℝ} (hX : ∀ a, MemLp (X a) 2 P) (hY : ∀ b, MemLp (Y b) 2 P)
    (u : α → ℝ) (v : β → ℝ) : Integrable (fun ω => (u ⬝ᵥ fun a => X a ω) * (v ⬝ᵥ fun b => Y b ω)) P :=
  (memLp_dot hX u).integrable_mul (memLp_dot hY v)

/-- The mixed second moment of two linear combinations is a bilinear form of the coefficients. -/
theorem integral_dot_mul_dot {X : α → Ω → ℝ} {Y : β → Ω → ℝ} (hX : ∀ a, MemLp (X a) 2 P) (hY : ∀ b, MemLp (Y b) 2 P)
    {C : Matrix α β ℝ} (hC : ∀ a b, ∫ ω, X a ω * Y b ω ∂P = C a b) (u : α → ℝ) (v : β → ℝ) :
    ∫ ω, (u ⬝ᵥ fun a => X a ω) * (v ⬝ᵥ fun b => Y b ω) ∂P = u ⬝ᵥ (C *ᵥ v) := by
  have hi : ∀ a b, Integrable (fun ω => (u a * v b) * (X a ω * Y b ω)) P := fun a b =>
    ((hX a).integrable_mul (hY b)).const_mul _
  have he : ∀ ω, (u ⬝ᵥ fun a => X a ω) * (v ⬝ᵥ fun b => Y b ω) = ∑ a, ∑ b, (u a * v b) * (X a ω * Y b ω) := by
    intro ω
    simp only [dotProduct]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp_rw [he]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hi a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, hC]
  ring

/-- The integral of a sum of four integrable functions. -/
theorem integral_add_four {f₁ f₂ f₃ f₄ : Ω → ℝ} (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P)
    (h₄ : Integrable f₄ P) : ∫ ω, ((f₁ ω + f₂ ω) + (f₃ ω + f₄ ω)) ∂P =
      ((∫ ω, f₁ ω ∂P) + ∫ ω, f₂ ω ∂P) + ((∫ ω, f₃ ω ∂P) + ∫ ω, f₄ ω ∂P) := by
  have h₁₂ : Integrable (fun ω => f₁ ω + f₂ ω) P := h₁.add h₂
  have h₃₄ : Integrable (fun ω => f₃ ω + f₄ ω) P := h₃.add h₄
  rw [integral_add h₁₂ h₃₄, integral_add h₁ h₂, integral_add h₃ h₄]

/-- The inequality of Cauchy and Schwarz for second moments. -/
theorem integral_mul_sq_le {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    (∫ ω, U ω * V ω ∂P) ^ 2 ≤ (∫ ω, U ω * U ω ∂P) * ∫ ω, V ω * V ω ∂P := by
  have iUU : Integrable (fun ω => U ω * U ω) P := hU.integrable_mul hU
  have iUV : Integrable (fun ω => U ω * V ω) P := hU.integrable_mul hV
  have iVV : Integrable (fun ω => V ω * V ω) P := hV.integrable_mul hV
  have h : ∀ t : ℝ, 0 ≤ (∫ ω, V ω * V ω ∂P) * (t * t) + (2 * ∫ ω, U ω * V ω ∂P) * t + ∫ ω, U ω * U ω ∂P := by
    intro t
    have h0 : 0 ≤ ∫ ω, ((t * t) * (V ω * V ω) + (2 * t) * (U ω * V ω) + U ω * U ω) ∂P := by
      refine integral_nonneg fun ω => ?_
      have : (t * t) * (V ω * V ω) + (2 * t) * (U ω * V ω) + U ω * U ω = (U ω + t * V ω) ^ 2 := by ring
      simp only [Pi.zero_apply, this]
      positivity
    have i12 : Integrable (fun ω => (t * t) * (V ω * V ω) + (2 * t) * (U ω * V ω)) P := (iVV.const_mul _).add (iUV.const_mul _)
    rw [integral_add i12 iUU, integral_add (iVV.const_mul _) (iUV.const_mul _), integral_const_mul, integral_const_mul] at h0
    linarith
  have hd := discrim_le_zero h
  rw [discrim] at hd
  nlinarith

end Moments

end NoiseExpansion

/-- **Theorem 4 (1)**, equation (16) with its remainder: the error of `ĝ_k` is the linear part `J_H ε_H + J_z ε_z` and a remainder
that is a sum of products `ε_H ε_z` and `ε_z ε_z`. -/
theorem noise_expansion (dA : ℝ) (w : κ → ι → Fin 2 → ℝ) (G : Fin 2 → Matrix ι ι ℝ) (BH εH : ι → Fin 2 → ℝ) (Bz εz : ι → ℝ)
    (k : κ) :
    gHat dA (w k) G (BH + εH) (Bz + εz) - gHat dA (w k) G BH Bz =
      (noiseJH dA w Bz *ᵥ fun a => εH a.1 a.2) k + (noiseJz dA w G BH Bz *ᵥ εz) k +
        dA / (4 * π) * ∑ j, (∑ c, w k j c * (εH j c - (G c *ᵥ εz) j)) * εz j := by
  rw [NoiseExpansion.noiseJH_mulVec, NoiseExpansion.noiseJz_mulVec]
  exact thm4_expansion_proof dA (w k) G BH εH Bz εz

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Theorem 4 (1)**, the covariance. Let the noise have mean zero and be uncorrelated within `ε_H` and within `ε_z`, with the
deviations `σ_H`, `σ_z`, and let `C_Hz` be the covariance of `ε_H` with `ε_z`. Then the linear part has the covariance
`Σ_g + J_H C_Hz J_zᵀ + J_z C_Hzᵀ J_Hᵀ`. For independent noise `C_Hz = 0`, and it is `Σ_g`. -/
theorem noise_covariance (JH : Matrix κ (ι × Fin 2) ℝ) (Jz : Matrix κ ι ℝ) {σH : ι × Fin 2 → ℝ} {σz : ι → ℝ}
    {CHz : Matrix (ι × Fin 2) ι ℝ} {εH : ι × Fin 2 → Ω → ℝ} {εz : ι → Ω → ℝ} (hH : ∀ a, MemLp (εH a) 2 P)
    (hz : ∀ j, MemLp (εz j) 2 P) (mH : ∀ a, ∫ ω, εH a ω ∂P = 0) (mz : ∀ j, ∫ ω, εz j ω ∂P = 0)
    (cH : ∀ a b, ∫ ω, εH a ω * εH b ω ∂P = if a = b then σH a ^ 2 else 0)
    (cz : ∀ i j, ∫ ω, εz i ω * εz j ω ∂P = if i = j then σz i ^ 2 else 0)
    (cc : ∀ a j, ∫ ω, εH a ω * εz j ω ∂P = CHz a j) (k l : κ) :
    ∫ ω, ((JH *ᵥ fun a => εH a ω) k + (Jz *ᵥ fun j => εz j ω) k) *
        ((JH *ᵥ fun a => εH a ω) l + (Jz *ᵥ fun j => εz j ω) l) ∂P =
      (noiseCov JH Jz σH σz + (JH * CHz * Jzᵀ + Jz * CHzᵀ * JHᵀ)) k l := by
  have cH' : ∀ a b, ∫ ω, εH a ω * εH b ω ∂P = diagonal (fun a => σH a ^ 2) a b := fun a b => by
    rw [cH, diagonal_apply]
  have cz' : ∀ i j, ∫ ω, εz i ω * εz j ω ∂P = diagonal (fun j => σz j ^ 2) i j := fun i j => by
    rw [cz, diagonal_apply]
  have cc' : ∀ j a, ∫ ω, εz j ω * εH a ω ∂P = CHzᵀ j a := fun j a => by
    rw [transpose_apply, ← cc]
    exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
  have e : ∀ ω, ((JH *ᵥ fun a => εH a ω) k + (Jz *ᵥ fun j => εz j ω) k) *
        ((JH *ᵥ fun a => εH a ω) l + (Jz *ᵥ fun j => εz j ω) l) =
      (((fun a => JH k a) ⬝ᵥ fun a => εH a ω) * ((fun a => JH l a) ⬝ᵥ fun a => εH a ω) +
          ((fun j => Jz k j) ⬝ᵥ fun j => εz j ω) * ((fun j => Jz l j) ⬝ᵥ fun j => εz j ω)) +
        (((fun a => JH k a) ⬝ᵥ fun a => εH a ω) * ((fun j => Jz l j) ⬝ᵥ fun j => εz j ω) +
          ((fun j => Jz k j) ⬝ᵥ fun j => εz j ω) * ((fun a => JH l a) ⬝ᵥ fun a => εH a ω)) := by
    intro ω
    simp only [mulVec]
    ring
  simp_rw [e]
  rw [NoiseExpansion.integral_add_four (NoiseExpansion.integrable_dot_mul_dot hH hH _ _)
      (NoiseExpansion.integrable_dot_mul_dot hz hz _ _) (NoiseExpansion.integrable_dot_mul_dot hH hz _ _)
      (NoiseExpansion.integrable_dot_mul_dot hz hH _ _),
    NoiseExpansion.integral_dot_mul_dot hH hH cH', NoiseExpansion.integral_dot_mul_dot hz hz cz',
    NoiseExpansion.integral_dot_mul_dot hH hz cc, NoiseExpansion.integral_dot_mul_dot hz hH cc']
  simp only [noiseCov, Matrix.add_apply, NoiseExpansion.triple_apply]

namespace NoiseExpansion

/-! ### The mean of a test field over the base -/

/-- The embedding `(x, y) ↦ (x, y, 0)`. -/
noncomputable def planeIncl : ℝ × ℝ →L[ℝ] Vec3 :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ, 0]

theorem planeIncl_apply (x y : ℝ) : planeIncl (x, y) = ![x, y, 0] := by
  ext i
  fin_cases i <;> simp [planeIncl]

theorem planeIncl_fst : planeIncl (1, 0) = Pi.single 0 1 := by
  rw [planeIncl_apply]
  ext i
  fin_cases i <;> simp

theorem planeIncl_snd : planeIncl (0, 1) = Pi.single 1 1 := by
  rw [planeIncl_apply]
  ext i
  fin_cases i <;> simp

theorem photo_eq (s : Fin 2 → ℝ) : photo s = planeIncl (s 0, s 1) := (planeIncl_apply _ _).symm

theorem continuous_photo : Continuous photo := by
  rw [show photo = fun s => planeIncl (s 0, s 1) from funext photo_eq]
  fun_prop

/-- The derivative of the restriction of `ψ` to the plane `z = 0`. -/
theorem fderiv_plane {ψ : Vec3 → ℝ} (hψ : ContDiff ℝ 1 ψ) (p v : ℝ × ℝ) :
    fderiv ℝ (fun q => ψ (planeIncl q)) p v = fderiv ℝ ψ (planeIncl p) (planeIncl v) := by
  have h : HasFDerivAt (fun q => ψ (planeIncl q)) ((fderiv ℝ ψ (planeIncl p)).comp planeIncl) p :=
    ((hψ.differentiable one_ne_zero) (planeIncl p)).hasFDerivAt.comp p planeIncl.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- A test function vanishes on the edge of the base, as the limit of its values on the side walls. -/
theorem edge_zero {C : Cutout} {ψ : Vec3 → ℝ} (hψ : C.IsTest ψ) {s : Fin 2 → ℝ} (hs : s ∈ C.base)
    (he : ∃ i, s i = C.lo i ∨ s i = C.hi i) : ψ (photo s) = 0 := by
  have hc : Continuous fun z : ℝ => ψ ![s 0, s 1, z] := by
    refine hψ.contDiff.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact continuous_id
  have h1 : Tendsto (fun z : ℝ => ψ ![s 0, s 1, z]) (𝓝[>] 0) (𝓝 (ψ (photo s))) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : (fun z : ℝ => ψ ![s 0, s 1, z]) =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhdsGT C.H_pos] with z hz
    refine (hψ.wall _ ?_ ?_ ?_).1
    · constructor
      · intro i
        fin_cases i
        · exact hs.1 0
        · exact hs.1 1
        · exact hz.1.le
      · intro i
        fin_cases i
        · exact hs.2 0
        · exact hs.2 1
        · exact hz.2.le
    · intro hb
      obtain ⟨i, hi⟩ := he
      fin_cases i
      · have h : s 0 ∈ Ioo (C.lo 0) (C.hi 0) := hb 0 (mem_univ _)
        rcases hi with hi | hi
        · exact h.1.ne' hi
        · exact h.2.ne hi
      · have h : s 1 ∈ Ioo (C.lo 1) (C.hi 1) := hb 1 (mem_univ _)
        rcases hi with hi | hi
        · exact h.1.ne' hi
        · exact h.2.ne hi
    · exact hz.1.ne'
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' h2.symm)

/-- An integral over the base as an iterated integral. -/
theorem integral_base (C : Cutout) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ s in C.base, f (s 0, s 1) = ∫ x in C.lo 0..C.hi 0, ∫ y in C.lo 1..C.hi 1, f (x, y) := by
  have hpre : C.base = MeasurableEquiv.finTwoArrow ⁻¹' (Icc (C.lo 0) (C.hi 0) ×ˢ Icc (C.lo 1) (C.hi 1)) := by
    ext s
    simp only [Cutout.base, mem_Icc, Pi.le_def, Fin.forall_fin_two, mem_preimage, mem_prod, MeasurableEquiv.finTwoArrow_apply]
    tauto
  have h1 : ∫ s in C.base, f (s 0, s 1) = ∫ p in Icc (C.lo 0) (C.hi 0) ×ˢ Icc (C.lo 1) (C.hi 1), f p := by
    rw [hpre]
    exact (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) f _
  have hi : IntegrableOn f (Icc (C.lo 0) (C.hi 0) ×ˢ Icc (C.lo 1) (C.hi 1)) (volume.prod volume) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [h1, Measure.volume_eq_prod, setIntegral_prod f hi, intervalIntegral.integral_of_le (C.lo_lt_hi 0).le,
    integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change ∫ y in Icc (C.lo 1) (C.hi 1), f (x, y) = ∫ y in C.lo 1..C.hi 1, f (x, y)
  rw [intervalIntegral.integral_of_le (C.lo_lt_hi 1).le, integral_Icc_eq_integral_Ioc]

/-- The horizontal derivatives of a test function have the integral zero over the base. -/
theorem integral_gradient_zero {C : Cutout} {ψ : Vec3 → ℝ} (hψ : C.IsTest ψ) :
    (∫ s in C.base, fderiv ℝ ψ (photo s) (Pi.single 1 1)) = 0 ∧ (∫ s in C.base, fderiv ℝ ψ (photo s) (Pi.single 0 1)) = 0 := by
  have h1 : ContDiff ℝ 1 ψ := hψ.contDiff.of_le (by norm_num)
  have hφ : ContDiff ℝ 1 fun q => ψ (planeIncl q) := h1.comp planeIncl.contDiff
  have hb : ∀ x y, x ∈ Icc (C.lo 0) (C.hi 0) → y ∈ Icc (C.lo 1) (C.hi 1) →
      (x = C.lo 0 ∨ x = C.hi 0 ∨ y = C.lo 1 ∨ y = C.hi 1) → ψ (planeIncl (x, y)) = 0 := by
    intro x y hx hy h
    have hs : ![x, y] ∈ C.base := by
      constructor
      · intro i
        fin_cases i
        · exact hx.1
        · exact hy.1
      · intro i
        fin_cases i
        · exact hx.2
        · exact hy.2
    have h0 := edge_zero hψ hs (by
      rcases h with h | h | h | h
      · exact ⟨0, .inl h⟩
      · exact ⟨0, .inr h⟩
      · exact ⟨1, .inl h⟩
      · exact ⟨1, .inr h⟩)
    rwa [photo_eq] at h0
  have l0 := (C.lo_lt_hi 0).le
  have l1 := (C.lo_lt_hi 1).le
  have hz := thm4_zero_mean_proof (C.lo 0) (C.hi 0) (C.lo 1) (C.hi 1) l0 l1 (fun q => ψ (planeIncl q)) hφ
    (fun y hy => ⟨hb _ _ (left_mem_Icc.2 l0) hy (.inl rfl), hb _ _ (right_mem_Icc.2 l0) hy (.inr (.inl rfl))⟩)
    (fun x hx => ⟨hb _ _ hx (left_mem_Icc.2 l1) (.inr (.inr (.inl rfl))), hb _ _ hx (right_mem_Icc.2 l1) (.inr (.inr (.inr rfl)))⟩)
  have hc := thm4_cont_apply _ hφ
  rw [← integral_base C (hc (0, 1)), ← integral_base C (hc (1, 0))] at hz
  simp only [fderiv_plane h1, planeIncl_fst, planeIncl_snd, ← photo_eq] at hz
  exact hz

/-- The mean of a test field over the base is zero. -/
theorem integral_testField_zero {C : Cutout} {ψ : Vec3 → ℝ} (hψ : C.IsTest ψ) (i : Fin 3) :
    ∫ s in C.base, testField ψ (photo s) i = 0 := by
  obtain ⟨h1, h0⟩ := integral_gradient_zero hψ
  fin_cases i
  · change ∫ s in C.base, -(fderiv ℝ ψ (photo s) (Pi.single 1 1)) = 0
    rw [integral_neg, h1, neg_zero]
  · exact h0
  · change ∫ s in C.base, (0 : ℝ) = 0
    exact integral_zero _ _

/-- The components of a test field are continuous on the plane. -/
theorem continuous_testField {ψ : Vec3 → ℝ} (hψ : ContDiff ℝ 1 ψ) (i : Fin 3) :
    Continuous fun s : Fin 2 → ℝ => testField ψ (photo s) i := by
  have h : ∀ v : Vec3, Continuous fun s : Fin 2 → ℝ => fderiv ℝ ψ (photo s) v := fun v =>
    (hψ.continuous_fderiv_apply one_ne_zero).comp (continuous_photo.prodMk continuous_const)
  fin_cases i
  · exact (h _).neg
  · exact h _
  · exact continuous_const

end NoiseExpansion

/-- **Theorem 4 (1) (i).** The integral of a horizontal test field over `Σ₀` is zero. So if the products of `ε_H` with `ε_z` are
integrable and their mean values `c₀`, which are covariances for errors with mean zero, are the same at almost all points of `Σ₀`,
the term `∫ (w · ε_H) ε_z` has the mean zero. -/
theorem uniform_covariance_cancels (C : Cutout) {ψ : Vec3 → ℝ} (hψ : C.IsTest ψ) :
    (∀ i, ∫ s in C.base, testField ψ (photo s) i = 0) ∧
      ∀ (εH : Ω → (Fin 2 → ℝ) → Vec3) (εz : Ω → (Fin 2 → ℝ) → ℝ) (c₀ : Vec3),
        (∀ i, Integrable (fun x : Ω × (Fin 2 → ℝ) => εH x.1 x.2 i * εz x.1 x.2) (P.prod (volume.restrict C.base))) →
        (∀ᵐ s ∂volume.restrict C.base, ∀ i, ∫ ω, εH ω s i * εz ω s ∂P = c₀ i) →
        ∫ ω, (∫ s in C.base, (testField ψ (photo s) ⬝ᵥ εH ω s) * εz ω s) ∂P = 0 := by
  refine ⟨NoiseExpansion.integral_testField_zero hψ, fun εH εz c₀ hi hc => ?_⟩
  have hw := NoiseExpansion.continuous_testField (hψ.contDiff.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  have hK : IsCompact C.base := isCompact_Icc
  have hwi : ∀ i, Integrable (fun s => testField ψ (photo s) i) (volume.restrict C.base) := fun i =>
    (hw i).continuousOn.integrableOn_compact hK
  have hterm : ∀ i, Integrable (fun x : Ω × (Fin 2 → ℝ) => testField ψ (photo x.2) i * (εH x.1 x.2 i * εz x.1 x.2))
      (P.prod (volume.restrict C.base)) := by
    intro i
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hw i).continuousOn
    have hae : ∀ᵐ s ∂volume.restrict C.base, ‖testField ψ (photo s) i‖ ≤ M :=
      (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hM)
    exact (hi i).bdd_mul ((hw i).measurable.comp measurable_snd).aestronglyMeasurable (Measure.quasiMeasurePreserving_snd.ae hae)
  have he : ∀ ω s, (testField ψ (photo s) ⬝ᵥ εH ω s) * εz ω s = ∑ i, testField ψ (photo s) i * (εH ω s i * εz ω s) := by
    intro ω s
    rw [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  simp_rw [he]
  have hsum : Integrable (Function.uncurry fun ω s => ∑ i, testField ψ (photo s) i * (εH ω s i * εz ω s))
      (P.prod (volume.restrict C.base)) := integrable_finsetSum Finset.univ fun i _ => hterm i
  rw [integral_integral_swap hsum]
  have hslice : ∀ᵐ s ∂volume.restrict C.base, ∀ i, Integrable (fun ω => testField ψ (photo s) i * (εH ω s i * εz ω s)) P :=
    ae_all_iff.2 fun i => (hterm i).prod_left_ae
  have hin : (fun s => ∫ ω, ∑ i, testField ψ (photo s) i * (εH ω s i * εz ω s) ∂P) =ᵐ[volume.restrict C.base]
      fun s => ∑ i, testField ψ (photo s) i * c₀ i := by
    filter_upwards [hslice, hc] with s hs hcs
    rw [integral_finsetSum _ fun i _ => hs i]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, hcs i]
  rw [integral_congr_ae hin, integral_finsetSum _ fun i _ => (hwi i).mul_const _]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_mul_const, NoiseExpansion.integral_testField_zero hψ i, zero_mul]

namespace NoiseExpansion

/-! ### Scalar form of the bound for the cross term -/

/-- With `A² ≤ V_H V_z` the cross term `2 A` vanishes if one variance is zero, and its size relative to `V_H + V_z` is
`2 |ρ| √q/(1 + q) ≤ |ρ| ≤ 1`. -/
theorem scalar_bound {VH Vz A : ℝ} (hA : A ^ 2 ≤ VH * Vz) :
    (VH = 0 ∨ Vz = 0 → 2 * A = 0) ∧
      (0 < VH → 0 < Vz → |2 * A| / (VH + Vz) = 2 * |A / √(VH * Vz)| * √(Vz / VH) / (1 + Vz / VH) ∧
        2 * |A / √(VH * Vz)| * √(Vz / VH) / (1 + Vz / VH) ≤ |A / √(VH * Vz)| ∧ |A / √(VH * Vz)| ≤ 1) := by
  constructor
  · intro h
    have h0 : VH * Vz = 0 := mul_eq_zero.2 h
    have : A = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (h0 ▸ hA) (sq_nonneg A))
    rw [this, mul_zero]
  · intro pH pz
    have hq : 0 < Vz / VH := div_pos pz pH
    have hs : 0 < √(VH * Vz) := Real.sqrt_pos.2 (mul_pos pH pz)
    have hr : √(VH * Vz) = √(Vz / VH) * VH := by
      rw [show VH * Vz = (Vz / VH) * VH ^ 2 by field_simp, Real.sqrt_mul hq.le, Real.sqrt_sq pH.le]
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hs, abs_mul, abs_two, hr]
      have : 0 < √(Vz / VH) := Real.sqrt_pos.2 hq
      field_simp
    · rw [div_le_iff₀ (by linarith)]
      have h1 := Real.sq_sqrt hq.le
      have h2 : 2 * √(Vz / VH) ≤ 1 + Vz / VH := by nlinarith [sq_nonneg (√(Vz / VH) - 1)]
      calc 2 * |A / √(VH * Vz)| * √(Vz / VH) = |A / √(VH * Vz)| * (2 * √(Vz / VH)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    · rw [abs_div, abs_of_pos hs, div_le_one hs]
      exact Real.abs_le_sqrt hA

/-- If only the first horizontal component is correlated with the vertical one, pixel by pixel, the bilinear form of the
cross-covariance is a sum over the pixels, and it is at most `ρ₀` times the product of the deviations. -/
theorem pixel_bound {ι : Type*} [Fintype ι] {σH : ι × Fin 2 → ℝ} {σz : ι → ℝ} {CHz : Matrix (ι × Fin 2) ι ℝ} {ρ₀ : ℝ}
    (h0 : 0 ≤ ρ₀) (hoff : ∀ a j, a ≠ (j, 0) → CHz a j = 0) (hon : ∀ j, |CHz (j, 0) j| ≤ ρ₀ * (|σH (j, 0)| * |σz j|))
    (x : ι × Fin 2 → ℝ) (y : ι → ℝ) :
    |x ⬝ᵥ (CHz *ᵥ y)| ≤ ρ₀ * √((∑ a, (x a * σH a) ^ 2) * ∑ j, (y j * σz j) ^ 2) := by
  classical
  have hsum : x ⬝ᵥ (CHz *ᵥ y) = ∑ j, x (j, 0) * CHz (j, 0) j * y j := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (j, 0)]
    · ring
    · intro a _ ha
      rw [hoff a j ha, zero_mul, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hCS : (∑ j, |x (j, 0) * σH (j, 0)| * |y j * σz j|) ^ 2 ≤
      (∑ j, (x (j, 0) * σH (j, 0)) ^ 2) * ∑ j, (y j * σz j) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |x (j, 0) * σH (j, 0)|) fun j => |y j * σz j|
    simpa only [sq_abs] using h
  have hle : ∑ j, (x (j, 0) * σH (j, 0)) ^ 2 ≤ ∑ a, (x a * σH a) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun j _ => ?_
    exact Finset.single_le_sum (f := fun c => (x (j, c) * σH (j, c)) ^ 2) (fun c _ => sq_nonneg _) (Finset.mem_univ 0)
  rw [hsum]
  calc |∑ j, x (j, 0) * CHz (j, 0) j * y j| ≤ ∑ j, |x (j, 0) * CHz (j, 0) j * y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ρ₀ * (|x (j, 0) * σH (j, 0)| * |y j * σz j|) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul, abs_mul, abs_mul]
        calc |x (j, 0)| * |CHz (j, 0) j| * |y j| ≤ |x (j, 0)| * (ρ₀ * (|σH (j, 0)| * |σz j|)) * |y j| := by
              gcongr
              exact hon j
          _ = _ := by ring
    _ = ρ₀ * ∑ j, |x (j, 0) * σH (j, 0)| * |y j * σz j| := by rw [Finset.mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (hCS.trans ?_)) h0
        exact mul_le_mul_of_nonneg_right hle (Finset.sum_nonneg fun j _ => sq_nonneg _)

end NoiseExpansion



/-- **Theorem 4 (1) (ii)**, for second moments, which are variances and covariances if the errors have mean zero. The matrices of
the second moments of `ε_H` and of `ε_z` are diagonal, so for mean zero the errors are uncorrelated within `ε_H` and within `ε_z`.
For a direction `c` let `V_H`, `V_z` be the second moments of the projected horizontal and vertical errors, `q = V_z/V_H`, and,
for positive `V_H` and `V_z`, `ρ_c` their normalized mixed moment, the correlation for mean zero. Then the cross term changes the
second moment by the fraction `2 |ρ_c| √q/(1 + q) ≤ |ρ_c| ≤ 1`. It vanishes if `V_H = 0` or `V_z = 0`. Let `ρ ≥ 0`. If only
`ε_x` and `ε_z` in the same pixel have a mixed moment, of absolute value at most `ρ |σ_x σ_z|`, then `|ρ_c| ≤ ρ` for positive
`V_H` and `V_z`. -/
theorem cross_covariance_bound (JH : Matrix κ (ι × Fin 2) ℝ) (Jz : Matrix κ ι ℝ) {σH : ι × Fin 2 → ℝ} {σz : ι → ℝ}
    {CHz : Matrix (ι × Fin 2) ι ℝ} {εH : ι × Fin 2 → Ω → ℝ} {εz : ι → Ω → ℝ} (hH : ∀ a, MemLp (εH a) 2 P)
    (hz : ∀ j, MemLp (εz j) 2 P) (cH : ∀ a b, ∫ ω, εH a ω * εH b ω ∂P = if a = b then σH a ^ 2 else 0)
    (cz : ∀ i j, ∫ ω, εz i ω * εz j ω ∂P = if i = j then σz i ^ 2 else 0)
    (cc : ∀ a j, ∫ ω, εH a ω * εz j ω ∂P = CHz a j) (c : κ → ℝ) :
    let VH := c ⬝ᵥ ((JH * diagonal (fun a => σH a ^ 2) * JHᵀ) *ᵥ c)
    let Vz := c ⬝ᵥ ((Jz * diagonal (fun j => σz j ^ 2) * Jzᵀ) *ᵥ c)
    let X := c ⬝ᵥ ((JH * CHz * Jzᵀ + Jz * CHzᵀ * JHᵀ) *ᵥ c)
    let ρ := c ⬝ᵥ ((JH * CHz * Jzᵀ) *ᵥ c) / √(VH * Vz)
    (VH = 0 ∨ Vz = 0 → X = 0) ∧
      (0 < VH → 0 < Vz → |X| / (VH + Vz) = 2 * |ρ| * √(Vz / VH) / (1 + Vz / VH) ∧
        2 * |ρ| * √(Vz / VH) / (1 + Vz / VH) ≤ |ρ| ∧ |ρ| ≤ 1) ∧
      ∀ ρ₀ : ℝ, 0 ≤ ρ₀ → (∀ a j, a ≠ (j, 0) → CHz a j = 0) → (∀ j, |CHz (j, 0) j| ≤ ρ₀ * (|σH (j, 0)| * |σz j|)) →
        0 < VH → 0 < Vz → |ρ| ≤ ρ₀ := by
  intro VH Vz X ρ
  have cH' : ∀ a b, ∫ ω, εH a ω * εH b ω ∂P = diagonal (fun a => σH a ^ 2) a b := fun a b => by
    rw [cH, diagonal_apply]
  have cz' : ∀ i j, ∫ ω, εz i ω * εz j ω ∂P = diagonal (fun j => σz j ^ 2) i j := fun i j => by
    rw [cz, diagonal_apply]
  set x := JHᵀ *ᵥ c with hx
  set y := Jzᵀ *ᵥ c with hy
  have eH : VH = x ⬝ᵥ (diagonal (fun a => σH a ^ 2) *ᵥ x) := NoiseExpansion.triple_form _ _ _ _ _
  have ez : Vz = y ⬝ᵥ (diagonal (fun j => σz j ^ 2) *ᵥ y) := NoiseExpansion.triple_form _ _ _ _ _
  have eA : c ⬝ᵥ ((JH * CHz * Jzᵀ) *ᵥ c) = x ⬝ᵥ (CHz *ᵥ y) := NoiseExpansion.triple_form _ _ _ _ _
  have eA' : c ⬝ᵥ ((Jz * CHzᵀ * JHᵀ) *ᵥ c) = x ⬝ᵥ (CHz *ᵥ y) := by
    rw [NoiseExpansion.triple_form, ← hx, ← hy, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have eX : X = 2 * (x ⬝ᵥ (CHz *ᵥ y)) := by
    change c ⬝ᵥ ((JH * CHz * Jzᵀ + Jz * CHzᵀ * JHᵀ) *ᵥ c) = _
    rw [add_mulVec, dotProduct_add, eA, eA', two_mul]
  have eρ : ρ = (x ⬝ᵥ (CHz *ᵥ y)) / √(VH * Vz) := by
    change c ⬝ᵥ ((JH * CHz * Jzᵀ) *ᵥ c) / √(VH * Vz) = _
    rw [eA]
  have sH : VH = ∑ a, (x a * σH a) ^ 2 := eH.trans (NoiseExpansion.diagonal_form _ _)
  have sz : Vz = ∑ j, (y j * σz j) ^ 2 := ez.trans (NoiseExpansion.diagonal_form _ _)
  have hA : (x ⬝ᵥ (CHz *ᵥ y)) ^ 2 ≤ VH * Vz := by
    rw [eH, ez, ← NoiseExpansion.integral_dot_mul_dot hH hz cc, ← NoiseExpansion.integral_dot_mul_dot hH hH cH',
      ← NoiseExpansion.integral_dot_mul_dot hz hz cz']
    exact NoiseExpansion.integral_mul_sq_le (NoiseExpansion.memLp_dot hH x) (NoiseExpansion.memLp_dot hz y)
  obtain ⟨h1, h2⟩ := NoiseExpansion.scalar_bound hA
  rw [eX, eρ]
  refine ⟨h1, h2, fun ρ₀ h0 hoff hon _ _ => ?_⟩
  have hb := NoiseExpansion.pixel_bound h0 hoff hon x y
  rw [← sH, ← sz] at hb
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_of_le_mul₀ (Real.sqrt_nonneg _) h0 hb

end SolarMHSVirial

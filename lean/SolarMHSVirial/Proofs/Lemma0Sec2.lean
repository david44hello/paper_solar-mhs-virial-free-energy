-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Proofs.Auxiliary
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The divergence of the Maxwell stress, and bounds on an exterior field
-/

@[expose] public section

namespace SolarMHSVirial

open Matrix Real MeasureTheory Filter Topology

/-! ## The divergence of the Maxwell stress -/

lemma maxwellStress_apply (B : Vec3) (i j : Fin 3) :
    maxwellStress B i j =
      (1 / (4 * π)) * (B i * B j - (1 / 2) * (∑ k, B k * B k) * (1 : Mat3) i j) := by
  simp [maxwellStress, vecMulVec_apply, dotProduct]

lemma fderiv_maxwellStress_entry (B : Vec3 → Vec3) (x : Vec3) (hB : DifferentiableAt ℝ B x)
    (i j : Fin 3) (v : Vec3) :
    fderiv ℝ (fun y => maxwellStress (B y) i j) x v =
      (1 / (4 * π)) * (B x i * fderiv ℝ B x v j + B x j * fderiv ℝ B x v i
        - (1 / 2) * (∑ k, (B x k * fderiv ℝ B x v k + B x k * fderiv ℝ B x v k)) *
          (1 : Mat3) i j) := by
  have hc : ∀ k : Fin 3, HasFDerivAt (fun y => B y k)
      ((ContinuousLinearMap.proj k).comp (fderiv ℝ B x)) x :=
    hasFDerivAt_pi'.mp hB.hasFDerivAt
  have hsum := HasFDerivAt.sum (u := Finset.univ) (fun k _ => (hc k).mul (hc k))
  have h := (((hc i).mul (hc j)).sub ((hsum.const_mul (1 / 2)).mul_const
    ((1 : Mat3) i j))).const_mul (1 / (4 * π))
  have h' := h.congr_of_eventuallyEq (f₁ := fun y => maxwellStress (B y) i j)
    (Eventually.of_forall fun y => by simp [maxwellStress_apply, Finset.sum_apply])
  rw [h'.fderiv]
  simp only [_root_.smul_apply, _root_.sub_apply, _root_.add_apply, FunLike.coe_sum,
    Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

theorem sec2_divStress_proof (B : Vec3 → Vec3) (x : Vec3) (hB : DifferentiableAt ℝ B x)
    (hdiv : div B x = 0) :
    divMat (fun y => maxwellStress (B y)) x = (1 / (4 * π)) • (crossProduct (curl B x) (B x)) ∧
      (curl B x = 0 → divMat (fun y => maxwellStress (B y)) x = 0) := by
  have hd : fderiv ℝ B x (Pi.single 0 1) 0 + fderiv ℝ B x (Pi.single 1 1) 1 +
      fderiv ℝ B x (Pi.single 2 1) 2 = 0 := by
    simpa [div, pd, Fin.sum_univ_three] using hdiv
  have key : divMat (fun y => maxwellStress (B y)) x =
      (1 / (4 * π)) • (crossProduct (curl B x) (B x)) := by
    funext i
    simp only [divMat, fderiv_maxwellStress_entry B x hB]
    fin_cases i
    · simp [Fin.sum_univ_three, cross_apply, curl, pd, Matrix.one_apply]
      linear_combination (1 / (4 * π)) * B x 0 * hd
    · simp [Fin.sum_univ_three, cross_apply, curl, pd, Matrix.one_apply]
      linear_combination (1 / (4 * π)) * B x 1 * hd
    · simp [Fin.sum_univ_three, cross_apply, curl, pd, Matrix.one_apply]
      linear_combination (1 / (4 * π)) * B x 2 * hd
  refine ⟨key, fun hc => ?_⟩
  rw [key, hc]
  simp

/-! ## Lengths and squares -/

lemma dot_self_nonneg (v : Vec3) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma integrable_dot_self {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → Vec3}
    (hF : MemLp F 2 μ) : Integrable (fun x => F x ⬝ᵥ F x) μ := by
  have hk : ∀ k : Fin 3, MemLp (fun x => F x k) 2 μ := fun k =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).comp_memLp' hF
  have : (fun x => F x ⬝ᵥ F x) = fun x => ∑ k, (F x k) ^ 2 := by
    funext x; simp [dotProduct, sq]
  rw [this]
  exact integrable_finsetSum _ fun k _ => (hk k).integrable_sq

/-! ## Bounds on an exterior field -/

lemma eucl_nonneg (v : Vec3) : 0 ≤ eucl v := Real.sqrt_nonneg _

lemma dot_self_eq_eucl_sq (v : Vec3) : v ⬝ᵥ v = eucl v ^ 2 :=
  (Real.sq_sqrt (dot_self_nonneg v)).symm

lemma eucl_eq_norm (v : Vec3) : eucl v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [eucl, dotProduct, sq]

lemma eucl_smul (c : ℝ) (v : Vec3) : eucl (c • v) = |c| * eucl v := by
  rw [eucl_eq_norm, eucl_eq_norm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

/-- `|∫ f| ≤ ∫ |f|` for the Euclidean length. -/
lemma eucl_integral_le {β : Type*} [MeasurableSpace β] (ν : Measure β) (f : β → Vec3) :
    eucl (∫ s, f s ∂ν) ≤ ∫ s, eucl (f s) ∂ν := by
  have hcomm := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.integral_comp_comm
    f (μ := ν)
  simp only [PiLp.continuousLinearEquiv_symm_apply] at hcomm
  rw [eucl_eq_norm, ← hcomm]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [eucl_eq_norm]

lemma eucl_kernel (Bz : ℝ) (w : Vec3) :
    eucl ((Bz / eucl w ^ 3) • w) = |Bz| / eucl w ^ 2 := by
  rw [eucl_smul, abs_div, abs_pow, abs_of_nonneg (eucl_nonneg w)]
  rcases eq_or_ne (eucl w) 0 with h | h
  · simp [h]
  · have h3 : eucl w ^ 3 = eucl w ^ 2 * eucl w := by ring
    rw [h3, div_mul_eq_mul_div, mul_div_mul_right _ _ h]

lemma eucl_potFieldOn_le (U : Set (Fin 2 → ℝ)) (Bz : (Fin 2 → ℝ) → ℝ) (r : Vec3) :
    eucl (potFieldOn U Bz r) ≤ (1 / (2 * π)) * ∫ s in U, |Bz s| / eucl (r - photo s) ^ 2 := by
  unfold potFieldOn
  rw [eucl_smul, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ((eucl_integral_le _ _).trans_eq ?_) (by positivity)
  simp only [eucl_kernel]

lemma integral_kernel_le (U : Set (Fin 2 → ℝ)) (hU : MeasurableSet U)
    (Bz : (Fin 2 → ℝ) → ℝ) (hBz : IntegrableOn Bz U) (r : Vec3) (D : ℝ) (hD : 0 < D)
    (hdist : ∀ s ∈ U, D ≤ eucl (r - photo s)) :
    ∫ s in U, |Bz s| / eucl (r - photo s) ^ 2 ≤ (∫ s in U, |Bz s|) / D ^ 2 := by
  rw [← integral_div]
  refine integral_mono_of_nonneg (Eventually.of_forall fun s => by positivity)
    (hBz.abs.div_const _) (ae_restrict_of_forall_mem hU fun s hs => ?_)
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (pow_le_pow_left₀ hD.le (hdist s hs) 2)

theorem lem0_2_dipole_tail_proof (U : Set (Fin 2 → ℝ)) (hU : MeasurableSet U)
    (Bz : (Fin 2 → ℝ) → ℝ) (hBz : IntegrableOn Bz U) (r : Vec3) (D : ℝ) (hD : 0 < D)
    (hdist : ∀ s ∈ U, D ≤ eucl (r - photo s)) :
    eucl (potFieldOn U Bz r) ≤ (∫ s in U, |Bz s|) / (2 * π * D ^ 2) :=
  calc eucl (potFieldOn U Bz r)
      ≤ (1 / (2 * π)) * ∫ s in U, |Bz s| / eucl (r - photo s) ^ 2 := eucl_potFieldOn_le U Bz r
    _ ≤ (1 / (2 * π)) * ((∫ s in U, |Bz s|) / D ^ 2) :=
        mul_le_mul_of_nonneg_left (integral_kernel_le U hU Bz hBz r D hD hdist) (by positivity)
    _ = (∫ s in U, |Bz s|) / (2 * π * D ^ 2) := by field_simp

/-- A pointwise bound `|F| ≤ M` on `Ω` bounds the energy of `F` over `Ω`. -/
lemma energy_le_of_eucl_le (Ω : Set Vec3) (hΩ : MeasurableSet Ω) (hfin : volume Ω < ⊤)
    (F : Vec3 → Vec3) (M : ℝ) (hF : ∀ r ∈ Ω, eucl (F r) ≤ M) :
    energy (volume.restrict Ω) F ≤ (1 / (8 * π)) * (M ^ 2 * volume.real Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hfin.ne
  unfold energy
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∫ r, F r ⬝ᵥ F r ∂(volume.restrict Ω) ≤ ∫ r, M ^ 2 ∂(volume.restrict Ω) :=
        integral_mono_of_nonneg (Eventually.of_forall fun r => dot_self_nonneg _)
          (integrable_const _) (ae_restrict_of_forall_mem hΩ fun r hr => by
            dsimp only; rw [dot_self_eq_eucl_sq]; exact pow_le_pow_left₀ (eucl_nonneg _) (hF r hr) 2)
    _ = M ^ 2 * volume.real Ω := by simp [mul_comm]

theorem lem0_2_ext_energy_proof (Ω : Set Vec3) (hΩ : MeasurableSet Ω) (hfin : volume Ω < ⊤)
    (U : Set (Fin 2 → ℝ)) (hU : MeasurableSet U) (Bz : (Fin 2 → ℝ) → ℝ)
    (hBz : IntegrableOn Bz U) (D : ℝ) (hD : 0 < D)
    (hdist : ∀ r ∈ Ω, ∀ s ∈ U, D ≤ eucl (r - photo s)) :
    energy (volume.restrict Ω) (potFieldOn U Bz) ≤
      (∫ s in U, |Bz s|) ^ 2 * volume.real Ω / (32 * π ^ 3 * D ^ 4) := by
  refine (energy_le_of_eucl_le Ω hΩ hfin _ _ fun r hr =>
    lem0_2_dipole_tail_proof U hU Bz hBz r D hD (hdist r hr)).trans_eq ?_
  field_simp
  ring

/-! ## The kernel of an annulus -/

/-- Radial profile of the annulus kernel: `1/y²` on `[a, b]`, `0` elsewhere. -/
noncomputable def annK (a b : ℝ) (y : ℝ) : ℝ := (Set.Icc a b).indicator (fun y => (y ^ 2)⁻¹) y

lemma annK_nonneg (a b y : ℝ) : 0 ≤ annK a b y :=
  Set.indicator_nonneg (fun y _ => inv_nonneg.mpr (sq_nonneg y)) y

lemma annK_of_mem {a b y : ℝ} (h : y ∈ Set.Icc a b) : annK a b y = (y ^ 2)⁻¹ :=
  Set.indicator_of_mem h _

lemma finrank_E2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp

lemma volume_real_ball_E2 : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = π := by
  simp [Measure.real, EuclideanSpace.volume_ball_fin_two, Real.pi_pos.le]

end SolarMHSVirial

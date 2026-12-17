-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs.Basic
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
# Section 2 and Lemma 0(1)–(2)

* `sec2_divStress_proof`: `∇·T_M(B) = (1/4π)(∇×B)×B` where `∇·B = 0` (product rule).
* `lem0_2_triangle_proof`: monotonicity of the set integral and Minkowski in `L²`
  (via the quadratic-form Cauchy–Schwarz inequality).
* `lem0_2_dipole_tail_proof`, `lem0_2_ext_energy_proof`: `‖∫ f‖ ≤ ∫ ‖f‖` in the Euclidean
  norm and `|r − r'| ≥ D`.
* `lem0_2_quietSun_proof`: the planar annulus integral `∫_{D ≤ ρ ≤ 2R} ρ⁻² = 2π ln(2R/D)`.
-/

@[expose] public section

namespace SolarMHSVirial

open Matrix Real MeasureTheory Filter Topology

/-! ## Section 2: divergence of the Maxwell stress -/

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

/-! ## Lemma 0(2): the triangle inequality -/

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

lemma integrable_dot {α : Type*} [MeasurableSpace α] {μ : Measure α} {F G : α → Vec3}
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) : Integrable (fun x => F x ⬝ᵥ G x) μ := by
  have h1 := integrable_dot_self (hF.add hG)
  have h2 := integrable_dot_self hF
  have h3 := integrable_dot_self hG
  have : (fun x => F x ⬝ᵥ G x) = fun x =>
      (1 / 2 : ℝ) * (((F + G) x ⬝ᵥ (F + G) x - F x ⬝ᵥ F x) - G x ⬝ᵥ G x) := by
    funext x
    simp only [Pi.add_apply, add_dotProduct, dotProduct_add, dotProduct_comm (G x) (F x)]
    ring
  rw [this]
  exact ((h1.sub h2).sub h3).const_mul _

/-- Cauchy–Schwarz from a nonnegative quadratic form. -/
lemma le_sqrt_mul_sqrt_of_quad {A C X : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 2 * t * X ≤ A + t ^ 2 * C) : X ≤ Real.sqrt A * Real.sqrt C := by
  rcases hC.eq_or_lt with hC0 | hCpos
  · rw [← hC0, Real.sqrt_zero, mul_zero]
    by_contra hX
    push Not at hX
    have h1 := h ((A + 1) / (2 * X))
    rw [← hC0] at h1
    have h2 : 2 * ((A + 1) / (2 * X)) * X = A + 1 := by field_simp
    linarith
  · have h1 := h (X / C)
    have e1 : 2 * (X / C) * X = 2 * (X ^ 2 / C) := by ring
    have e2 : (X / C) ^ 2 * C = X ^ 2 / C := by field_simp
    rw [e1, e2] at h1
    have h3 : X ^ 2 / C ≤ A := by linarith
    have hX2 : X ^ 2 ≤ A * C := by
      rw [div_le_iff₀ hCpos] at h3; linarith
    calc X ≤ |X| := le_abs_self X
      _ ≤ Real.sqrt (A * C) := Real.abs_le_sqrt hX2
      _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA C

/-- Minkowski for the energy: `√E(b + e) ≤ √E(b) + √E(e)`. -/
lemma sqrt_energy_add_le {α : Type*} [MeasurableSpace α] (ν : Measure α) (b e : α → Vec3)
    (hb : MemLp b 2 ν) (he : MemLp e 2 ν) :
    Real.sqrt (energy ν (b + e)) ≤ Real.sqrt (energy ν b) + Real.sqrt (energy ν e) := by
  set A := ∫ x, b x ⬝ᵥ b x ∂ν with hAdef
  set C := ∫ x, e x ⬝ᵥ e x ∂ν with hCdef
  set X := ∫ x, b x ⬝ᵥ e x ∂ν with hXdef
  have iA := integrable_dot_self hb
  have iC := integrable_dot_self he
  have iX := integrable_dot hb he
  have hA : 0 ≤ A := integral_nonneg fun x => dot_self_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun x => dot_self_nonneg _
  have hsplit : ∫ x, (b + e) x ⬝ᵥ (b + e) x ∂ν = A + 2 * X + C := by
    have : (fun x => (b + e) x ⬝ᵥ (b + e) x) =
        fun x => (b x ⬝ᵥ b x + 2 * (b x ⬝ᵥ e x)) + e x ⬝ᵥ e x := by
      funext x
      simp only [Pi.add_apply, add_dotProduct, dotProduct_add, dotProduct_comm (e x) (b x)]
      ring
    rw [this, integral_add (f := fun x => b x ⬝ᵥ b x + 2 * (b x ⬝ᵥ e x))
      (iA.add (iX.const_mul 2)) iC, integral_add iA (iX.const_mul 2), integral_const_mul]
  have hquad : ∀ t : ℝ, 2 * t * X ≤ A + t ^ 2 * C := by
    intro t
    have hm : ∫ x, 2 * t * (b x ⬝ᵥ e x) ∂ν ≤ ∫ x, (b x ⬝ᵥ b x + t ^ 2 * (e x ⬝ᵥ e x)) ∂ν := by
      refine integral_mono (iX.const_mul _) (iA.add (iC.const_mul _)) fun x => ?_
      have hx : 0 ≤ (b x - t • e x) ⬝ᵥ (b x - t • e x) := dot_self_nonneg _
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, dotProduct_comm (e x) (b x)] at hx
      nlinarith
    rwa [integral_const_mul, integral_add iA (iC.const_mul _), integral_const_mul] at hm
  have hX := le_sqrt_mul_sqrt_of_quad hA hC hquad
  have key : Real.sqrt (A + 2 * X + C) ≤ Real.sqrt A + Real.sqrt C := by
    have hsA := Real.sq_sqrt hA
    have hsC := Real.sq_sqrt hC
    calc Real.sqrt (A + 2 * X + C) ≤ Real.sqrt ((Real.sqrt A + Real.sqrt C) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = Real.sqrt A + Real.sqrt C := Real.sqrt_sq (by positivity)
  have hk : (0 : ℝ) ≤ 1 / (8 * π) := by positivity
  show Real.sqrt (1 / (8 * π) * ∫ x, (b + e) x ⬝ᵥ (b + e) x ∂ν) ≤
    Real.sqrt (1 / (8 * π) * A) + Real.sqrt (1 / (8 * π) * C)
  rw [hsplit, Real.sqrt_mul hk, Real.sqrt_mul hk, Real.sqrt_mul hk, ← mul_add]
  exact mul_le_mul_of_nonneg_left key (Real.sqrt_nonneg _)

set_option linter.unusedVariables false in
theorem lem0_2_triangle_proof {α : Type*} [MeasurableSpace α] (μ : Measure α) (Ω : Set α)
    (hΩ : MeasurableSet Ω) (b Bext : α → Vec3) (hb : MemLp b 2 μ) (hext : MemLp Bext 2 μ) :
    Real.sqrt (energy (μ.restrict Ω) b) ≤ Real.sqrt (energy μ b) ∧
      max 0 (Real.sqrt (energy (μ.restrict Ω) (b + Bext)) -
          Real.sqrt (energy (μ.restrict Ω) Bext)) ≤ Real.sqrt (energy (μ.restrict Ω) b) := by
  constructor
  · apply Real.sqrt_le_sqrt
    unfold energy
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact setIntegral_le_integral (integrable_dot_self hb)
      (Eventually.of_forall fun x => dot_self_nonneg _)
  · refine max_le (Real.sqrt_nonneg _) ?_
    have := sqrt_energy_add_le (μ.restrict Ω) b Bext (hb.restrict Ω) (hext.restrict Ω)
    linarith

/-! ## Lemma 0(2): the exterior field — Euclidean norm of an integral -/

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

/-! ## Lemma 0(2): the quiet-Sun annulus -/

/-- Radial profile of the annulus kernel: `1/y²` on `[a, b]`, `0` elsewhere. -/
noncomputable def annK (a b : ℝ) (y : ℝ) : ℝ := (Set.Icc a b).indicator (fun y => (y ^ 2)⁻¹) y

lemma annK_nonneg (a b y : ℝ) : 0 ≤ annK a b y :=
  Set.indicator_nonneg (fun y _ => inv_nonneg.mpr (sq_nonneg y)) y

lemma annK_of_mem {a b y : ℝ} (h : y ∈ Set.Icc a b) : annK a b y = (y ^ 2)⁻¹ :=
  Set.indicator_of_mem h _

lemma pow_smul_annK {a b y : ℝ} (hy : 0 < y) :
    y ^ (2 - 1) • annK a b y = (Set.Icc a b).indicator (fun y => y⁻¹) y := by
  by_cases h : y ∈ Set.Icc a b
  · rw [annK_of_mem h, Set.indicator_of_mem h, smul_eq_mul,
      show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    field_simp
  · rw [annK, Set.indicator_of_notMem h, Set.indicator_of_notMem h, smul_zero]

lemma integrableOn_pow_smul_annK {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ => y ^ (2 - 1) • annK a b y) (Set.Ioi 0) := by
  have heq : Set.EqOn (fun y : ℝ => y ^ (2 - 1) • annK a b y)
      ((Set.Icc a b).indicator fun y => y⁻¹) (Set.Ioi 0) := fun y hy => pow_smul_annK hy
  rw [integrableOn_congr_fun heq measurableSet_Ioi]
  have hI : IntegrableOn (fun y : ℝ => y⁻¹) (Set.Icc a b) :=
    (continuousOn_inv₀.mono fun y hy =>
      Set.mem_compl_singleton_iff.mpr (ha.trans_le hy.1).ne').integrableOn_Icc
  exact (hI.integrable_indicator measurableSet_Icc).integrableOn

lemma setIntegral_pow_smul_annK {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ y in Set.Ioi (0 : ℝ), y ^ (2 - 1) • annK a b y = Real.log (b / a) := by
  have heq : Set.EqOn (fun y : ℝ => y ^ (2 - 1) • annK a b y)
      ((Set.Icc a b).indicator fun y => y⁻¹) (Set.Ioi 0) := fun y hy => pow_smul_annK hy
  have hsub : Set.Ioi (0 : ℝ) ∩ Set.Icc a b = Set.Icc a b :=
    Set.inter_eq_right.mpr fun y hy => show (0 : ℝ) < y from ha.trans_le hy.1
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    setIntegral_indicator measurableSet_Icc, hsub, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]

lemma finrank_E2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp

lemma volume_real_ball_E2 : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = π := by
  simp [Measure.real, EuclideanSpace.volume_ball_fin_two, Real.pi_pos.le]

lemma integrable_annK_E2 {a b : ℝ} (ha : 0 < a) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) => annK a b ‖x‖) := by
  rw [integrable_fun_norm_addHaar volume, finrank_E2]
  exact integrableOn_pow_smul_annK ha

lemma integral_annK_E2 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x : EuclideanSpace ℝ (Fin 2), annK a b ‖x‖ = 2 * π * Real.log (b / a) := by
  rw [integral_fun_norm_addHaar volume (annK a b), finrank_E2, volume_real_ball_E2,
    setIntegral_pow_smul_annK ha hab, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

lemma eucl_photo_sub (c s : Fin 2 → ℝ) :
    eucl (photo c - photo s) = ‖(WithLp.toLp 2 (s - c) : EuclideanSpace ℝ (Fin 2))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp only [eucl, photo, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, Pi.sub_apply,
    Real.norm_eq_abs, sq_abs]
  congr 1
  simp
  ring

/-- The planar annulus integral `∫_{a ≤ |s − c| ≤ b} |s − c|⁻² ds = 2π ln(b/a)`. -/
lemma annulus_integral (c : Fin 2 → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Integrable (fun s : Fin 2 → ℝ => annK a b (eucl (photo c - photo s))) ∧
      ∫ s : Fin 2 → ℝ, annK a b (eucl (photo c - photo s)) = 2 * π * Real.log (b / a) := by
  simp only [eucl_photo_sub]
  have hmp := PiLp.volume_preserving_toLp (Fin 2)
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding
  have hI : Integrable (fun t : Fin 2 → ℝ =>
      annK a b ‖(WithLp.toLp 2 t : EuclideanSpace ℝ (Fin 2))‖) :=
    (hmp.integrable_comp_emb hemb (g := fun x => annK a b ‖x‖)).mpr (integrable_annK_E2 ha)
  refine ⟨hI.comp_sub_right c, ?_⟩
  rw [integral_sub_right_eq_self (fun t : Fin 2 → ℝ =>
      annK a b ‖(WithLp.toLp 2 t : EuclideanSpace ℝ (Fin 2))‖) c,
    hmp.integral_comp hemb (fun x : EuclideanSpace ℝ (Fin 2) => annK a b ‖x‖)]
  exact integral_annK_E2 ha hab

lemma eucl_horiz_le (r : Vec3) (s : Fin 2 → ℝ) :
    eucl (photo ![r 0, r 1] - photo s) ≤ eucl (r - photo s) := by
  unfold eucl
  apply Real.sqrt_le_sqrt
  simp [photo, dotProduct, Fin.sum_univ_three]
  nlinarith [mul_self_nonneg (r 2)]

set_option linter.unusedVariables false in
theorem lem0_2_quietSun_proof (Ω : Set Vec3) (hΩ : MeasurableSet Ω) (hfin : volume Ω < ⊤)
    (U : Set (Fin 2 → ℝ)) (hU : MeasurableSet U) (Bz : (Fin 2 → ℝ) → ℝ)
    (hBz : IntegrableOn Bz U) (Bqs Rsun D : ℝ) (hD : 0 < D) (hDR : D ≤ 2 * Rsun)
    (hqs : ∀ s ∈ U, |Bz s| ≤ Bqs)
    (hann : ∀ r ∈ Ω, ∀ s ∈ U, D ≤ eucl (photo ![r 0, r 1] - photo s) ∧
      eucl (photo ![r 0, r 1] - photo s) ≤ 2 * Rsun) :
    energy (volume.restrict Ω) (potFieldOn U Bz) ≤
      (1 / (8 * π)) * Bqs ^ 2 * volume.real Ω * Real.log (2 * Rsun / D) ^ 2 := by
  by_cases hB : 0 ≤ Bqs
  swap
  · have hUe : U = ∅ := Set.eq_empty_of_forall_notMem fun s hs =>
      hB ((abs_nonneg _).trans (hqs s hs))
    subst hUe
    have h0 : potFieldOn ∅ Bz = fun _ => 0 := by funext r; simp [potFieldOn]
    rw [h0]
    simp only [energy, dotProduct_zero, integral_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (by positivity) measureReal_nonneg) (by positivity)
  refine (energy_le_of_eucl_le Ω hΩ hfin _ (Bqs * Real.log (2 * Rsun / D))
    fun r hr => ?_).trans_eq (by ring)
  obtain ⟨hint, hval⟩ := annulus_integral ![r 0, r 1] hD hDR
  have hg : Integrable (fun s =>
      Bqs * annK D (2 * Rsun) (eucl (photo ![r 0, r 1] - photo s))) := hint.const_mul Bqs
  calc eucl (potFieldOn U Bz r)
      ≤ (1 / (2 * π)) * ∫ s in U, |Bz s| / eucl (r - photo s) ^ 2 := eucl_potFieldOn_le U Bz r
    _ ≤ (1 / (2 * π)) *
          ∫ s in U, Bqs * annK D (2 * Rsun) (eucl (photo ![r 0, r 1] - photo s)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine integral_mono_of_nonneg (Eventually.of_forall fun s => by positivity)
          hg.integrableOn (ae_restrict_of_forall_mem hU fun s hs => ?_)
        obtain ⟨h1, h2⟩ := hann r hr s hs
        dsimp only
        rw [annK_of_mem ⟨h1, h2⟩, ← div_eq_mul_inv]
        have hρ : 0 < eucl (photo ![r 0, r 1] - photo s) := hD.trans_le h1
        exact div_le_div₀ hB (hqs s hs) (by positivity)
          (pow_le_pow_left₀ hρ.le (eucl_horiz_le r s) 2)
    _ ≤ (1 / (2 * π)) *
          ∫ s, Bqs * annK D (2 * Rsun) (eucl (photo ![r 0, r 1] - photo s)) :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral hg
          (Eventually.of_forall fun s => mul_nonneg hB (annK_nonneg _ _ _))) (by positivity)
    _ = Bqs * Real.log (2 * Rsun / D) := by
        rw [integral_const_mul, hval]
        field_simp

end SolarMHSVirial

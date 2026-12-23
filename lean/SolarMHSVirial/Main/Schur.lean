-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs
public import SolarMHSVirial.Main.WeakIdentity
public import SolarMHSVirial.Proofs.ShearWitness
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.Module

public section

/-!
# Theorem 2B: the pointwise Schur complement bound
-/

namespace SolarMHSVirial

open Matrix Real MeasureTheory Set Filter Topology

variable {C : Cutout} {g : ℝ → ℝ} {B : Vec3 → Vec3} {p ρ : Vec3 → ℝ} {Bobs : (Fin 2 → ℝ) → Vec3} {ψ : Vec3 → ℝ}

/-! ## The box and the strain -/

namespace Schur

theorem isOpen_box (C : Cutout) : IsOpen C.box := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

theorem box_subset (C : Cutout) : C.box ⊆ C.closedBox := fun _ hr =>
  ⟨fun i => (hr i (mem_univ i)).1.le, fun i => (hr i (mem_univ i)).2.le⟩

theorem box_height (C : Cutout) {r : Vec3} (hr : r ∈ C.box) : 0 < r 2 := (hr 2 (mem_univ 2)).1

theorem testField_contDiff {ψ : Vec3 → ℝ} (h : ContDiff ℝ 2 ψ) : ContDiff ℝ 1 (testField ψ) := by
  have hp (j : Fin 3) : ContDiff ℝ 1 fun y => fderiv ℝ ψ y (Pi.single j 1) :=
    (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact (hp 1).neg
  · exact hp 0
  · exact contDiff_const

theorem strain_continuous {ψ : Vec3 → ℝ} (h : ContDiff ℝ 2 ψ) : Continuous (strain ψ) := by
  have hc := (testField_contDiff h).continuous_fderiv one_ne_zero
  have hp (i j : Fin 3) : Continuous fun r => pd (testField ψ) r i j :=
    (continuous_apply i).comp (hc.clm_apply continuous_const)
  exact continuous_matrix fun i j => ((hp i j).add (hp j i)).div_const 2

theorem strain_symm (ψ : Vec3 → ℝ) (r : Vec3) : (strain ψ r).IsSymm := by
  ext i j
  simp [strain, symJac, add_comm]

theorem testField_combo {ψ₁ ψ₂ : Vec3 → ℝ} (h₁ : ContDiff ℝ 2 ψ₁) (h₂ : ContDiff ℝ 2 ψ₂) (a b : ℝ) :
    testField (a • ψ₁ + b • ψ₂) = a • testField ψ₁ + b • testField ψ₂ := by
  funext x
  have d₁ := h₁.differentiable two_ne_zero x
  have d₂ := h₂.differentiable two_ne_zero x
  have he : fderiv ℝ (a • ψ₁ + b • ψ₂) x = a • fderiv ℝ ψ₁ x + b • fderiv ℝ ψ₂ x := by
    rw [fderiv_add (d₁.const_smul a) (d₂.const_smul b), fderiv_const_smul d₁, fderiv_const_smul d₂]
  ext i
  fin_cases i
  · simp [testField, he]
    ring
  · simp [testField, he]
  · simp [testField]

/-- The strain is linear in the stream function. -/
theorem strain_combo {ψ₁ ψ₂ : Vec3 → ℝ} (h₁ : ContDiff ℝ 2 ψ₁) (h₂ : ContDiff ℝ 2 ψ₂) (a b : ℝ) (r : Vec3) :
    strain (a • ψ₁ + b • ψ₂) r = a • strain ψ₁ r + b • strain ψ₂ r := by
  have d₁ := (testField_contDiff h₁).differentiable one_ne_zero r
  have d₂ := (testField_contDiff h₂).differentiable one_ne_zero r
  ext i j
  simp only [strain, symJac, pd, testField_combo h₁ h₂, fderiv_add (d₁.const_smul a) (d₂.const_smul b),
    fderiv_const_smul d₁, fderiv_const_smul d₂, Matrix.add_apply, Matrix.smul_apply, _root_.add_apply,
    _root_.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem isTest_combo {ψ₁ ψ₂ : Vec3 → ℝ} (h₁ : C.IsTest ψ₁) (h₂ : C.IsTest ψ₂) (a b : ℝ) :
    C.IsTest (a • ψ₁ + b • ψ₂) := by
  refine ⟨(contDiff_const.smul h₁.contDiff).add (contDiff_const.smul h₂.contDiff), fun r hr hrb hz => ?_⟩
  obtain ⟨e₁, f₁⟩ := h₁.wall r hr hrb hz
  obtain ⟨e₂, f₂⟩ := h₂.wall r hr hrb hz
  have d₁ := h₁.contDiff.differentiable two_ne_zero r
  have d₂ := h₂.contDiff.differentiable two_ne_zero r
  constructor
  · simp [e₁, e₂]
  · rw [fderiv_add (d₁.const_smul a) (d₂.const_smul b), fderiv_const_smul d₁, fderiv_const_smul d₂, f₁, f₂]
    simp

/-! ## Matrices -/

theorem one_combo {a b : ℝ} (hab : a + b = 1) (S T : Mat3) :
    (1 : Mat3) + (2 : ℝ) • (a • S + b • T) = a • (1 + (2 : ℝ) • S) + b • (1 + (2 : ℝ) • T) := by
  obtain rfl : b = 1 - a := by linarith
  module

theorem isSchur_combo {ψ₁ ψ₂ : Vec3 → ℝ} (h₁ : C.IsSchur ψ₁) (h₂ : C.IsSchur ψ₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : C.IsSchur (a • ψ₁ + b • ψ₂) := by
  refine ⟨isTest_combo h₁.1 h₂.1 a b, fun r hr => ?_⟩
  rw [strain_combo h₁.1.contDiff h₂.1.contDiff, one_combo hab]
  exact (SolarMHSVirial.Shear.schurConvex (h₁.2 r hr) (h₂.2 r hr) 0 0 ha hb hab).1

/-- The quadratic form in the variational description of the inverse is below the supremum away from the maximizer. -/
theorem variation_lt {A : Mat3} (hA : A.PosDef) {q x : Vec3} (hx : A *ᵥ x ≠ q) :
    2 * (x ⬝ᵥ q) - x ⬝ᵥ A *ᵥ x < q ⬝ᵥ A⁻¹ *ᵥ q := by
  have hs : (A⁻¹ *ᵥ q) ⬝ᵥ A *ᵥ x = x ⬝ᵥ q := by
    simpa [SolarMHSVirial.Shear.solveInv hA] using hA.isHermitian.star_dotProduct_mulVec_comm (A⁻¹ *ᵥ q) x
  have hne : x - A⁻¹ *ᵥ q ≠ 0 := fun h => hx (by rw [sub_eq_zero.mp h, SolarMHSVirial.Shear.solveInv hA])
  have h := hA.dotProduct_mulVec_pos hne
  simp only [star_trivial, mulVec_sub, SolarMHSVirial.Shear.solveInv hA, sub_dotProduct, dotProduct_sub, hs,
    dotProduct_comm (A⁻¹ *ᵥ q) q] at h
  linarith

/-- Strict convexity of the penalty `(S P)ᵀ (I + 2 S)⁻¹ (S P)` along the line `S₀ + t D` if `D (I + 2 S₀)⁻¹ P ≠ 0`. -/
theorem penalty_strict {S₀ D : Mat3} {P : Vec3} (h₀ : (1 + (2 : ℝ) • S₀).PosDef) {t₁ t₂ : ℝ} (ht : t₁ ≠ t₂)
    (h₁ : (1 + (2 : ℝ) • (S₀ + t₁ • D)).PosDef) (h₂ : (1 + (2 : ℝ) • (S₀ + t₂ • D)).PosDef)
    (hD : D *ᵥ ((1 + (2 : ℝ) • S₀)⁻¹ *ᵥ P) ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    SolarMHSVirial.Shear.penalty P (a • (S₀ + t₁ • D) + b • (S₀ + t₂ • D)) <
      a * SolarMHSVirial.Shear.penalty P (S₀ + t₁ • D) + b * SolarMHSVirial.Shear.penalty P (S₀ + t₂ • D) := by
  set S₁ := S₀ + t₁ • D with hS₁
  set S₂ := S₀ + t₂ • D with hS₂
  set A₁ := (1 : Mat3) + (2 : ℝ) • S₁ with hA₁
  set A₂ := (1 : Mat3) + (2 : ℝ) • S₂ with hA₂
  have hM : ((1 : Mat3) + (2 : ℝ) • (a • S₁ + b • S₂)).PosDef := by
    rw [one_combo hab]
    exact (SolarMHSVirial.Shear.schurConvex h₁ h₂ 0 0 ha.le hb.le hab).1
  set x := ((1 : Mat3) + (2 : ℝ) • (a • S₁ + b • S₂))⁻¹ *ᵥ ((a • S₁ + b • S₂) *ᵥ P) with hx
  have hMx : ((1 : Mat3) + (2 : ℝ) • (a • S₁ + b • S₂)) *ᵥ x = (a • S₁ + b • S₂) *ᵥ P := by
    rw [hx, SolarMHSVirial.Shear.solveInv hM]
  have hval : SolarMHSVirial.Shear.penalty P (a • S₁ + b • S₂) =
      a * (2 * (x ⬝ᵥ S₁ *ᵥ P) - x ⬝ᵥ A₁ *ᵥ x) + b * (2 * (x ⬝ᵥ S₂ *ᵥ P) - x ⬝ᵥ A₂ *ᵥ x) := by
    have e1 : SolarMHSVirial.Shear.penalty P (a • S₁ + b • S₂) = x ⬝ᵥ ((a • S₁ + b • S₂) *ᵥ P) := by
      rw [SolarMHSVirial.Shear.penalty, dotProduct_comm]
    have e2 : x ⬝ᵥ ((1 : Mat3) + (2 : ℝ) • (a • S₁ + b • S₂)) *ᵥ x = x ⬝ᵥ ((a • S₁ + b • S₂) *ᵥ P) := by rw [hMx]
    rw [one_combo hab] at e2
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, hA₁, hA₂] at e1 e2 ⊢
    linarith
  have hle₁ := SolarMHSVirial.Shear.schurVariation h₁ (S₁ *ᵥ P) x
  have hle₂ := SolarMHSVirial.Shear.schurVariation h₂ (S₂ *ᵥ P) x
  rw [hval]
  unfold SolarMHSVirial.Shear.penalty
  by_cases hx₁ : A₁ *ᵥ x = S₁ *ᵥ P
  · by_cases hx₂ : A₂ *ᵥ x = S₂ *ᵥ P
    · exfalso
      apply hD
      let z := P - (2 : ℝ) • x
      have hz₁ : A₁ *ᵥ z = P := by
        simp only [z, mulVec_sub, mulVec_smul, hx₁]
        simp only [hA₁, add_mulVec, one_mulVec, smul_mulVec, add_sub_cancel_right]
      have hz₂ : A₂ *ᵥ z = P := by
        simp only [z, mulVec_sub, mulVec_smul, hx₂]
        simp only [hA₂, add_mulVec, one_mulVec, smul_mulVec, add_sub_cancel_right]
      have hdiff : (2 * (t₁ - t₂)) • (D *ᵥ z) = 0 := by
        have h3 : A₁ *ᵥ z - A₂ *ᵥ z = 0 := by rw [hz₁, hz₂, sub_self]
        rw [← h3, ← sub_mulVec, ← smul_mulVec]
        congr 1
        simp only [hA₁, hA₂, hS₁, hS₂]
        module
      have hDz : D *ᵥ z = 0 :=
        (smul_eq_zero.mp hdiff).resolve_left (mul_ne_zero two_ne_zero (sub_ne_zero.mpr ht))
      have hz₀ : (1 + (2 : ℝ) • S₀) *ᵥ z = P := by
        have h4 : A₁ *ᵥ z = (1 + (2 : ℝ) • S₀) *ᵥ z + (2 * t₁) • (D *ᵥ z) := by
          rw [← smul_mulVec, ← add_mulVec]
          congr 1
          simp only [hA₁, hS₁]
          module
        rw [← hz₁, h4, hDz, smul_zero, add_zero]
      have hy : (1 + (2 : ℝ) • S₀)⁻¹ *ᵥ P = z := by
        rw [← hz₀, mulVec_mulVec, nonsing_inv_mul _ (((1 : Mat3) + (2 : ℝ) • S₀).isUnit_iff_isUnit_det.mp h₀.isUnit),
          one_mulVec]
      rw [hy, hDz]
    · have hlt := variation_lt h₂ hx₂
      linarith [mul_le_mul_of_nonneg_left hle₁ ha.le, mul_lt_mul_of_pos_left hlt hb]
  · have hlt := variation_lt h₁ hx₁
    linarith [mul_lt_mul_of_pos_left hlt ha, mul_le_mul_of_nonneg_left hle₂ hb.le]

/-! ## Square-integrable fields -/

theorem memLp_of_dot {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : α → Vec3} (hm : AEStronglyMeasurable u μ)
    (hi : Integrable (fun x => u x ⬝ᵥ u x) μ) : MemLp u 2 μ := by
  rw [memLp_pi_iff]
  intro i
  have hmi : AEStronglyMeasurable (fun x => u x i) μ := (continuous_apply i).comp_aestronglyMeasurable hm
  rw [memLp_two_iff_integrable_sq hmi]
  refine hi.mono' (hmi.pow 2) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact Finset.single_le_sum (f := fun j => u x j * u x j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem memLp_vertical {S : Set (Fin 2 → ℝ)} (h : MemLp Bobs 2 (volume.restrict S)) :
    MemLp (fun s => Bobs s 2) 2 (volume.restrict S) := memLp_pi_iff.mp h 2

/-- The potential field of the cutout is continuous above the photosphere. -/
theorem pot_continuousAt (h : MemLp (fun s => Bobs s 2) 2 (volume.restrict C.base)) {r : Vec3} (hr : 0 < r 2) :
    ContinuousAt (C.pot Bobs) r := by
  have hbase : IsCompact C.base := isCompact_Icc
  have : IsFiniteMeasure (volume.restrict C.base) := ⟨by simpa using hbase.measure_lt_top⟩
  exact Trace.potFieldOn_continuousAt (h.integrable (by norm_num)) hr

/-- The potential field of the cutout is square-integrable in the box. -/
theorem memLp_pot (h : MemLp (fun s => Bobs s 2) 2 (volume.restrict C.base)) :
    MemLp (C.pot Bobs) 2 (volume.restrict C.box) := by
  refine memLp_of_dot ?_ (cutout_trace C h).2.2
  exact ContinuousOn.aestronglyMeasurable (fun r hr => (pot_continuousAt h (box_height C hr)).continuousWithinAt)
    (isOpen_box C).measurableSet

/-- The boundary values of the potential field of the cutout are square-integrable. -/
theorem memLp_potTrace (h : MemLp (fun s => Bobs s 2) 2 (volume.restrict C.base)) :
    MemLp (C.potTrace Bobs) 2 (volume.restrict C.base) := by
  have hbase : IsCompact C.base := isCompact_Icc
  have : IsFiniteMeasure (volume.restrict C.base) := ⟨by simpa using hbase.measure_lt_top⟩
  have hfi : IntegrableOn (fun s => Bobs s 2) C.base := h.integrable (by norm_num)
  have hc {z : ℝ} (hz : 0 < z) : Continuous fun s => C.pot Bobs (lift s z) := Trace.potFieldOn_lift_continuous hfi hz
  have hpos : ∀ᶠ z in toPhotosphere, 0 < z :=
    Eventually.filter_mono (inf_le_left : toPhotosphere ≤ 𝓝[>] 0) self_mem_nhdsWithin
  have hlim := Trace.eLpNorm_of_hasTrace (cutout_trace C h).1 (hpos.mono fun z hz => (hc hz).aestronglyMeasurable)
  have hsmall := hlim.eventually_lt_const (show (0 : ENNReal) < ⊤ by simp)
  obtain ⟨z, hz, hzs⟩ := (hpos.and hsmall).exists
  obtain ⟨K, hK⟩ := hbase.exists_bound_of_continuousOn (hc hz).continuousOn
  have h1 : MemLp (fun s => C.pot Bobs (lift s z)) 2 (volume.restrict C.base) :=
    MemLp.of_bound (hc hz).aestronglyMeasurable K (ae_restrict_of_forall_mem hbase.measurableSet hK)
  have h2 : MemLp (fun s => C.pot Bobs (lift s z) - C.potTrace Bobs s) 2 (volume.restrict C.base) := hzs
  have h3 := h1.sub h2
  refine h3.congr_norm (cutout_trace C h).1.1 (Eventually.of_forall fun s => ?_)
  simp

/-- A quadratic form with coefficients that are continuous on the closed box is integrable for square-integrable fields. -/
theorem integrable_form {M : Vec3 → Mat3} (hM : ContinuousOn M C.closedBox) {u v : Vec3 → Vec3}
    (hu : MemLp u 2 (volume.restrict C.box)) (hv : MemLp v 2 (volume.restrict C.box)) :
    IntegrableOn (fun r => u r ⬝ᵥ (M r *ᵥ v r)) C.box := by
  have he : (fun r => u r ⬝ᵥ (M r *ᵥ v r)) = fun r => ∑ i, ∑ j, M r i j * (u r i * v r j) := by
    funext r
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [he]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have h1 : IntegrableOn (fun r => u r i * v r j) C.box := (memLp_pi_iff.mp hu i).integrable_mul (memLp_pi_iff.mp hv j)
  have h2 : ContinuousOn (fun r => M r i j) C.closedBox :=
    (continuous_id.matrix_elem i j).comp_continuousOn hM
  exact IntegrableOn.continuousOn_mul_of_subset h2 h1 isCompact_Icc
    (isOpen_box C).measurableSet (box_subset C)

/-- The integrand of `𝓘(w)` is integrable. -/
theorem integrable_shear {w : (Fin 2 → ℝ) → Vec3} (hw : Continuous w) {u : (Fin 2 → ℝ) → Vec3} {f : (Fin 2 → ℝ) → ℝ}
    (hu : MemLp u 2 (volume.restrict C.base)) (hf : MemLp f 2 (volume.restrict C.base)) :
    IntegrableOn (fun s => (w s ⬝ᵥ u s) * f s) C.base := by
  have he : (fun s => (w s ⬝ᵥ u s) * f s) = fun s => ∑ i, w s i * (u s i * f s) := by
    funext s
    simp only [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  refine integrable_finsetSum _ fun i _ => ?_
  have h1 : IntegrableOn (fun s => u s i * f s) C.base := (memLp_pi_iff.mp hu i).integrable_mul hf
  exact IntegrableOn.continuousOn_mul_of_subset ((continuous_apply i).comp hw).continuousOn h1 isCompact_Icc
    (isCompact_Icc (a := C.lo) (b := C.hi)).measurableSet subset_rfl

theorem photo_continuous : Continuous photo := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_const

/-- The functional `𝓘` is linear in the stream function. -/
theorem shear_combo (h : MemLp Bobs 2 (volume.restrict C.base)) {ψ₁ ψ₂ : Vec3 → ℝ} (h₁ : ContDiff ℝ 2 ψ₁)
    (h₂ : ContDiff ℝ 2 ψ₂) (a b : ℝ) :
    C.shear Bobs (a • ψ₁ + b • ψ₂) = a * C.shear Bobs ψ₁ + b * C.shear Bobs ψ₂ := by
  have hd : MemLp (fun s => Bobs s - C.potTrace Bobs s) 2 (volume.restrict C.base) :=
    h.sub (memLp_potTrace (memLp_vertical h))
  have hi {ψ : Vec3 → ℝ} (hψ : ContDiff ℝ 2 ψ) :
      IntegrableOn (fun s => (testField ψ (photo s) ⬝ᵥ (Bobs s - C.potTrace Bobs s)) * Bobs s 2) C.base :=
    integrable_shear ((testField_contDiff hψ).continuous.comp photo_continuous) hd (memLp_vertical h)
  have he : ∫ s in C.base, (testField (a • ψ₁ + b • ψ₂) (photo s) ⬝ᵥ (Bobs s - C.potTrace Bobs s)) * Bobs s 2 =
      a * (∫ s in C.base, (testField ψ₁ (photo s) ⬝ᵥ (Bobs s - C.potTrace Bobs s)) * Bobs s 2) +
        b * ∫ s in C.base, (testField ψ₂ (photo s) ⬝ᵥ (Bobs s - C.potTrace Bobs s)) * Bobs s 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hi h₁).const_mul a) ((hi h₂).const_mul b)]
    congr 1
    funext s
    simp only [testField_combo h₁ h₂, Pi.add_apply, Pi.smul_apply, add_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  unfold Cutout.shear
  rw [he]
  ring

/-! ## The integrand of the bound -/

theorem inverse_continuousOn {ψ : Vec3 → ℝ} (h : C.IsSchur ψ) :
    ContinuousOn (fun r => ((1 : Mat3) + (2 : ℝ) • strain ψ r)⁻¹) C.closedBox := by
  intro r hr
  have hs := strain_continuous h.1.contDiff
  have hc : Continuous fun r => (1 : Mat3) + (2 : ℝ) • strain ψ r := by fun_prop
  have hd : ((1 : Mat3) + (2 : ℝ) • strain ψ r).det ≠ 0 := (h.2 r hr).det_pos.ne'
  have hi : ContinuousAt Inv.inv ((1 : Mat3) + (2 : ℝ) • strain ψ r) :=
    continuousAt_matrix_inv _ (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hd)
  exact (ContinuousAt.comp (f := fun r => (1 : Mat3) + (2 : ℝ) • strain ψ r) hi hc.continuousAt).continuousWithinAt

/-- The coefficients `S (I₃ + 2 S)⁻¹ S` of the integrand. -/
noncomputable def coeff (ψ : Vec3 → ℝ) (r : Vec3) : Mat3 :=
  strain ψ r * ((1 : Mat3) + (2 : ℝ) • strain ψ r)⁻¹ * strain ψ r

theorem coeff_continuousOn {ψ : Vec3 → ℝ} (h : C.IsSchur ψ) : ContinuousOn (coeff ψ) C.closedBox := by
  have hs := (strain_continuous h.1.contDiff).continuousOn (s := C.closedBox)
  exact (hs.mul (inverse_continuousOn h)).mul hs

theorem density_eq (ψ : Vec3 → ℝ) (r : Vec3) :
    C.schurDensity Bobs ψ r = C.pot Bobs r ⬝ᵥ (coeff ψ r *ᵥ C.pot Bobs r) := by
  rw [Cutout.schurDensity, coeff, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (C.pot Bobs r),
    ← mulVec_transpose, (strain_symm ψ r).eq]

/-- The integrand of the bound (10) is integrable. -/
theorem integrable_density (h : MemLp (fun s => Bobs s 2) 2 (volume.restrict C.base)) {ψ : Vec3 → ℝ} (hψ : C.IsSchur ψ) :
    IntegrableOn (C.schurDensity Bobs ψ) C.box := by
  rw [show C.schurDensity Bobs ψ = _ from funext (density_eq ψ)]
  exact integrable_form (coeff_continuousOn hψ) (memLp_pot h) (memLp_pot h)

theorem density_continuousOn (h : MemLp (fun s => Bobs s 2) 2 (volume.restrict C.base)) {ψ : Vec3 → ℝ}
    (hψ : C.IsSchur ψ) : ContinuousOn (C.schurDensity Bobs ψ) C.box := by
  rw [show C.schurDensity Bobs ψ = _ from funext (density_eq ψ)]
  have hc : Continuous (fun z : Vec3 × Mat3 => z.1 ⬝ᵥ z.2 *ᵥ z.1) :=
    continuous_fst.dotProduct (continuous_snd.matrix_mulVec continuous_fst)
  have hp : ContinuousOn (C.pot Bobs) C.box := fun r hr => (pot_continuousAt h (box_height C hr)).continuousWithinAt
  exact hc.comp_continuousOn (hp.prodMk ((coeff_continuousOn hψ).mono (box_subset C)))

theorem density_nonneg {ψ : Vec3 → ℝ} (hψ : C.IsSchur ψ) {r : Vec3} (hr : r ∈ C.box) :
    0 ≤ C.schurDensity Bobs ψ r := by
  simpa only [Cutout.schurDensity, star_trivial] using
    (hψ.2 r (box_subset C hr)).inv.posSemidef.dotProduct_mulVec_nonneg (strain ψ r *ᵥ C.pot Bobs r)

/-- The integrand is a convex function of the stream function. -/
theorem density_convex {ψ₁ ψ₂ : Vec3 → ℝ} (h₁ : C.IsSchur ψ₁) (h₂ : C.IsSchur ψ₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) {r : Vec3} (hr : r ∈ C.box) :
    C.schurDensity Bobs (a • ψ₁ + b • ψ₂) r ≤ a * C.schurDensity Bobs ψ₁ r + b * C.schurDensity Bobs ψ₂ r := by
  have hc := (SolarMHSVirial.Shear.schurConvex (h₁.2 r (box_subset C hr)) (h₂.2 r (box_subset C hr))
    (strain ψ₁ r *ᵥ C.pot Bobs r) (strain ψ₂ r *ᵥ C.pot Bobs r) ha hb hab).2
  unfold Cutout.schurDensity
  rw [strain_combo h₁.1.contDiff h₂.1.contDiff, one_combo hab, add_mulVec, smul_mulVec, smul_mulVec]
  exact hc

/-- The gain of `𝒥` at a convex combination is the integral of the convexity gap of the integrand. -/
theorem bound_combo (h : MemLp Bobs 2 (volume.restrict C.base)) {ψ₁ ψ₂ : Vec3 → ℝ} (h₁ : C.IsSchur ψ₁)
    (h₂ : C.IsSchur ψ₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    C.schurBound Bobs (a • ψ₁ + b • ψ₂) = a * C.schurBound Bobs ψ₁ + b * C.schurBound Bobs ψ₂ +
      1 / (2 * π) * ∫ r in C.box, (a * C.schurDensity Bobs ψ₁ r + b * C.schurDensity Bobs ψ₂ r -
        C.schurDensity Bobs (a • ψ₁ + b • ψ₂) r) := by
  have hv := memLp_vertical h
  have i₁ := (integrable_density hv h₁).const_mul a
  have i₂ := (integrable_density hv h₂).const_mul b
  have he : ∫ r in C.box, (a * C.schurDensity Bobs ψ₁ r + b * C.schurDensity Bobs ψ₂ r -
      C.schurDensity Bobs (a • ψ₁ + b • ψ₂) r) = a * (∫ r in C.box, C.schurDensity Bobs ψ₁ r) +
        b * (∫ r in C.box, C.schurDensity Bobs ψ₂ r) - ∫ r in C.box, C.schurDensity Bobs (a • ψ₁ + b • ψ₂) r := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i₁ i₂]
    exact integral_sub (i₁.add i₂) (integrable_density hv (isSchur_combo h₁ h₂ ha hb hab))
  rw [he, Cutout.schurBound, Cutout.schurBound, Cutout.schurBound, shear_combo h h₁.1.contDiff h₂.1.contDiff]
  ring

/-- In the open box the block inequality of (11) says that `t` is at least the integrand of (10). -/
theorem block_iff {ψ : Vec3 → ℝ} (hψ : C.IsSchur ψ) {r : Vec3} (hr : r ∈ C.box) (t : ℝ) :
    (schurBlock (1 + (2 : ℝ) • strain ψ r) (strain ψ r *ᵥ C.pot Bobs r) t).PosSemidef ↔
      C.schurDensity Bobs ψ r ≤ t :=
  thm2B_schur_lmi_proof _ (hψ.2 r (box_subset C hr)) _ _

end Schur

/-- **Theorem 2B**, the bound (10), for every equilibrium in the cutout with the observed values on `Σ₀` and every `w` in
`𝒞_Schur`: the integrand is integrable, and `Ẽ_free(Ω_B) ≥ 𝒥(w)`. -/
theorem schurBound_le (h : C.IsEquilibrium g B p ρ Bobs) (hψ : C.IsSchur ψ) :
    IntegrableOn (C.schurDensity Bobs ψ) C.box ∧ C.schurBound Bobs ψ ≤ C.freeEnergy B Bobs := by
  have hobs := h.memLp_obs
  have hv := Schur.memLp_vertical hobs
  have hP := Schur.memLp_pot hv
  have hb := (Schur.memLp_of_dot h.mhs.measurable h.finite_energy).sub hP
  have hden := Schur.integrable_density hv hψ
  refine ⟨hden, ?_⟩
  have hS := (Schur.strain_continuous hψ.1.contDiff).continuousOn (s := C.closedBox)
  have h0 : IntegrableOn (fun r => (B r - C.pot Bobs r) ⬝ᵥ (B r - C.pot Bobs r)) C.box := memLpDot hb hb
  have h1 : IntegrableOn (fun r => (B r - C.pot Bobs r) ⬝ᵥ (strain ψ r *ᵥ C.pot Bobs r)) C.box :=
    Schur.integrable_form hS hb hP
  have h2 : IntegrableOn (fun r => (B r - C.pot Bobs r) ⬝ᵥ (strain ψ r *ᵥ (B r - C.pot Bobs r))) C.box :=
    Schur.integrable_form hS hb hb
  have hm := setIntegral_mono_on (hden.const_mul (-(1 / (2 * π))))
    ((h0.const_mul (1 / (8 * π))).add ((h1.const_mul (1 / (2 * π))).add (h2.const_mul (1 / (4 * π)))))
    (Schur.isOpen_box C).measurableSet fun r hr =>
      (thm2B_pointwise_proof _ (Schur.strain_symm ψ r) (hψ.2 r (Schur.box_subset C hr)) (B r - C.pot Bobs r)
        (C.pot Bobs r)).trans_eq (add_assoc _ _ _)
  rw [integral_add' (h0.const_mul _) ((h1.const_mul _).add (h2.const_mul _)), integral_const_mul,
    integral_const_mul] at hm
  have hi := weak_identity h hψ.1
  unfold Cutout.schurBound Cutout.freeEnergy energy
  rw [hi]
  simp only [Pi.add_apply] at hm
  linarith

/-- **Theorem 2B**, concavity, for square-integrable observed values: `𝒞_Schur` is convex and `𝒥` is concave on it. Along a variation `δ` by a test stream function, with `S_δ (I₃ + 2 S_w)⁻¹ B_pot ≠ 0` at some point of the box, `𝒥` is
strictly concave on the part of the line that lies in `𝒞_Schur`. -/
theorem schurBound_concave (h : MemLp Bobs 2 (volume.restrict C.base)) :
    ConcaveOn ℝ {ψ | C.IsSchur ψ} (C.schurBound Bobs) ∧
      ∀ ψ δ, C.IsSchur ψ → C.IsTest δ →
        (∃ r ∈ C.box, strain δ r *ᵥ ((1 + (2 : ℝ) • strain ψ r)⁻¹ *ᵥ C.pot Bobs r) ≠ 0) →
        StrictConcaveOn ℝ {t : ℝ | C.IsSchur (ψ + t • δ)} fun t => C.schurBound Bobs (ψ + t • δ) := by
  have hv := Schur.memLp_vertical h
  have hpi := Real.pi_pos
  refine ⟨⟨fun ψ₁ h₁ ψ₂ h₂ a b ha hb hab => Schur.isSchur_combo h₁ h₂ ha hb hab, fun ψ₁ h₁ ψ₂ h₂ a b ha hb hab => ?_⟩,
    fun ψ δ hψ hδ hne => ?_⟩
  · rw [Schur.bound_combo h h₁ h₂ ha hb hab]
    have hnn := setIntegral_nonneg (μ := volume) (Schur.isOpen_box C).measurableSet fun r hr =>
      sub_nonneg.mpr (Schur.density_convex (Bobs := Bobs) h₁ h₂ ha hb hab hr)
    have := mul_nonneg (show 0 ≤ 1 / (2 * π) by positivity) hnn
    simp only [smul_eq_mul]
    linarith
  · have hline (a b t₁ t₂ : ℝ) (hab : a + b = 1) :
        ψ + (a • t₁ + b • t₂) • δ = a • (ψ + t₁ • δ) + b • (ψ + t₂ • δ) := by
      obtain rfl : b = 1 - a := by linarith
      simp only [smul_eq_mul]
      module
    refine ⟨fun t₁ h₁ t₂ h₂ a b ha hb hab => ?_, fun t₁ h₁ t₂ h₂ ht a b ha hb hab => ?_⟩
    · change C.IsSchur _
      rw [hline a b t₁ t₂ hab]
      exact Schur.isSchur_combo h₁ h₂ ha hb hab
    · change C.IsSchur _ at h₁ h₂
      beta_reduce
      rw [hline a b t₁ t₂ hab, Schur.bound_combo h h₁ h₂ ha.le hb.le hab]
      simp only [smul_eq_mul]
      have hc := Schur.isSchur_combo h₁ h₂ ha.le hb.le hab
      let gap : Vec3 → ℝ := fun r => a * C.schurDensity Bobs (ψ + t₁ • δ) r + b * C.schurDensity Bobs (ψ + t₂ • δ) r -
        C.schurDensity Bobs (a • (ψ + t₁ • δ) + b • (ψ + t₂ • δ)) r
      have hgap : ContinuousOn gap C.box :=
        ((continuousOn_const.mul (Schur.density_continuousOn hv h₁)).add
          (continuousOn_const.mul (Schur.density_continuousOn hv h₂))).sub (Schur.density_continuousOn hv hc)
      have hgi : IntegrableOn gap C.box :=
        (((Schur.integrable_density hv h₁).const_mul a).add ((Schur.integrable_density hv h₂).const_mul b)).sub
          (Schur.integrable_density hv hc)
      have hgn : 0 ≤ᵐ[volume.restrict C.box] gap :=
        ae_restrict_of_forall_mem (Schur.isOpen_box C).measurableSet fun r hr =>
          sub_nonneg.mpr (Schur.density_convex h₁ h₂ ha.le hb.le hab hr)
      obtain ⟨r, hr, hrne⟩ := hne
      have hstr (t : ℝ) : strain (ψ + t • δ) r = strain ψ r + t • strain δ r := by
        simpa only [one_smul] using Schur.strain_combo hψ.1.contDiff hδ.contDiff 1 t r
      have hrc := Schur.box_subset C hr
      have hrpos : 0 < gap r := by
        have p₁ := h₁.2 r hrc
        have p₂ := h₂.2 r hrc
        rw [hstr] at p₁ p₂
        have hs := Schur.penalty_strict (hψ.2 r hrc) ht p₁ p₂ hrne ha hb hab
        rw [← hstr, ← hstr, ← Schur.strain_combo h₁.1.contDiff h₂.1.contDiff] at hs
        exact sub_pos.mpr hs
      have hpos : 0 < ∫ r in C.box, gap r := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae hgn hgi]
        have ho : IsOpen (C.box ∩ gap ⁻¹' Ioi 0) := hgap.isOpen_inter_preimage (Schur.isOpen_box C) isOpen_Ioi
        exact (ho.measure_pos volume ⟨r, hr, hrpos⟩).trans_le
          (measure_mono fun x hx => ⟨(show 0 < gap x from hx.2).ne', hx.1⟩)
      have := mul_pos (show 0 < 1 / (2 * π) by positivity) hpos
      simp only [gap] at this
      linarith

/-- **Theorem 2B**, the semidefinite program (11), for square-integrable observed values: the feasible pairs form a convex set,
and the objective is affine on it. Over any set `V` of stream functions, for instance the span of finitely
many, its supremum is the supremum of `𝒥` over the members of `V` in `𝒞_Schur`. -/
theorem schur_program (h : MemLp Bobs 2 (volume.restrict C.base)) :
    Convex ℝ {x : (Vec3 → ℝ) × (Vec3 → ℝ) | C.IsLMI Bobs x.1 x.2} ∧
      (∀ x y : (Vec3 → ℝ) × (Vec3 → ℝ), C.IsLMI Bobs x.1 x.2 → C.IsLMI Bobs y.1 y.2 → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        C.lmiValue Bobs (a • x.1 + b • y.1) (a • x.2 + b • y.2) = a * C.lmiValue Bobs x.1 x.2 + b * C.lmiValue Bobs y.1 y.2) ∧
      ∀ V : Set (Vec3 → ℝ),
        sSup {e : EReal | ∃ ψ ∈ V, ∃ t, C.IsLMI Bobs ψ t ∧ e = ((C.lmiValue Bobs ψ t : ℝ) : EReal)} =
          sSup {e : EReal | ∃ ψ ∈ V, C.IsSchur ψ ∧ e = ((C.schurBound Bobs ψ : ℝ) : EReal)} := by
  have hv := Schur.memLp_vertical h
  have hbox := (Schur.isOpen_box C).measurableSet
  refine ⟨?_, ?_, fun V => le_antisymm (sSup_le ?_) (sSup_le ?_)⟩
  · rintro ⟨ψ₁, t₁⟩ h₁ ⟨ψ₂, t₂⟩ h₂ a b ha hb hab
    change C.IsLMI Bobs ψ₁ t₁ at h₁
    change C.IsLMI Bobs ψ₂ t₂ at h₂
    change C.IsLMI Bobs (a • ψ₁ + b • ψ₂) (a • t₁ + b • t₂)
    have hs := Schur.isSchur_combo h₁.schur h₂.schur ha hb hab
    refine ⟨hs, (h₁.integrable.smul a).add (h₂.integrable.smul b), fun r hr => ?_, fun r hr => ?_⟩
    · exact add_nonneg (mul_nonneg ha (h₁.nonneg r hr)) (mul_nonneg hb (h₂.nonneg r hr))
    · refine (Schur.block_iff hs hr _).mpr ((Schur.density_convex h₁.schur h₂.schur ha hb hab hr).trans ?_)
      exact add_le_add (mul_le_mul_of_nonneg_left ((Schur.block_iff h₁.schur hr _).mp (h₁.block r hr)) ha)
        (mul_le_mul_of_nonneg_left ((Schur.block_iff h₂.schur hr _).mp (h₂.block r hr)) hb)
  · rintro ⟨ψ₁, t₁⟩ ⟨ψ₂, t₂⟩ h₁ h₂ a b - - -
    have he : ∫ r in C.box, (a • t₁ + b • t₂) r = a * (∫ r in C.box, t₁ r) + b * ∫ r in C.box, t₂ r := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_add (h₁.integrable.const_mul a) (h₂.integrable.const_mul b)
    unfold Cutout.lmiValue
    rw [he, Schur.shear_combo h h₁.schur.1.contDiff h₂.schur.1.contDiff]
    ring
  · rintro _ ⟨ψ, hψV, t, ht, rfl⟩
    refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (le_sSup ⟨ψ, hψV, ht.schur, rfl⟩)
    have hm := setIntegral_mono_on (Schur.integrable_density hv ht.schur) ht.integrable hbox fun r hr =>
      (Schur.block_iff ht.schur hr _).mp (ht.block r hr)
    have hpi := Real.pi_pos
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hm (by positivity)) _
  · rintro _ ⟨ψ, hψV, hψ, rfl⟩
    exact le_sSup ⟨ψ, hψV, C.schurDensity Bobs ψ, ⟨hψ, Schur.integrable_density hv hψ,
      fun r hr => Schur.density_nonneg hψ hr, fun r hr => (Schur.block_iff hψ hr _).mpr le_rfl⟩, rfl⟩

end SolarMHSVirial

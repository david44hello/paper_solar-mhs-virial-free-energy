-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Proofs.Auxiliary
public import SolarMHSVirial.Proofs.Kernel
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The potential field is free of curl and divergence above the photosphere
-/

@[expose] public section
noncomputable section

namespace SolarMHSVirial
open MeasureTheory Matrix Real Filter Topology

namespace PotentialField

abbrev Differential := Vec3 →L[ℝ] Vec3

def entry (i j : Fin 3) : Differential →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ).comp
    (ContinuousLinearMap.apply ℝ Vec3 (Pi.single j 1 : Vec3))

theorem entryJac (i j : Fin 3) (v : Vec3) :
    entry i j (jac v) = (eucl v ^ 3)⁻¹ * (if i = j then 1 else 0) -
      3 / eucl v ^ 5 * (v j * v i) := by
  change jac v (Pi.single j 1) i = _
  rw [jac_apply, dotProduct_single]
  simp [Pi.single_apply]

theorem traceJac {v : Vec3} (hv : 0 < eucl v) :
    ∑ i, entry i i (jac v) = 0 := by
  simp only [entryJac, ite_true, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  change 3 * (eucl v ^ 3)⁻¹ - 3 / eucl v ^ 5 * (v ⬝ᵥ v) = 0
  rw [← sqEucl]
  field_simp
  ring

theorem symmJac (v : Vec3) (i j : Fin 3) :
    entry i j (jac v) = entry j i (jac v) := by
  simp only [entryJac, eq_comm (a := i), mul_comm (v i) (v j)]

theorem zeroDerivativeFunctional {U : Set Plane} {Bz : Plane → ℝ}
    (hB : IntegrableOn Bz U) {r : Vec3} (hr : 0 < r 2)
    (L : Differential →L[ℝ] ℝ) (hl : ∀ v, 0 < eucl v → L (jac v) = 0) :
    L (fderiv ℝ (potFieldOn U Bz) r) = 0 := by
  rw [(potentialDerivative hB hr).fderiv, map_smul, ← L.integral_comp_comm (jacIntegrable hB hr)]
  simp only [map_smul, hl _ (hr.trans_le (zBound r _)), smul_zero, integral_zero]

/-- The field of any integrable photospheric flux is potential above the plane. -/
theorem harmonicField {U : Set Plane} {Bz : Plane → ℝ} (hB : IntegrableOn Bz U)
    {r : Vec3} (hr : 0 < r 2) :
    DifferentiableAt ℝ (potFieldOn U Bz) r ∧ div (potFieldOn U Bz) r = 0 ∧
      curl (potFieldOn U Bz) r = 0 := by
  have ht := zeroDerivativeFunctional hB hr (∑ i : Fin 3, entry i i) (by
    intro v hv
    rw [_root_.sum_apply]
    exact traceJac hv)
  have hs (i j : Fin 3) : pd (potFieldOn U Bz) r i j - pd (potFieldOn U Bz) r j i = 0 :=
    zeroDerivativeFunctional hB hr (entry i j - entry j i) (by
      intro v _
      rw [_root_.sub_apply, symmJac v i j, sub_self])
  rw [_root_.sum_apply] at ht
  exact ⟨(potentialDerivative hB hr).differentiableAt, ht, by
    rw [curl, hs, hs, hs]
    ext i
    fin_cases i <;> rfl⟩

/-- With a symmetric Jacobian, the derivative of the isotropic term
cancels the gradient part of the derivative of the outer product. -/
theorem stressOfSymmetric {F : Vec3 → Vec3} {x : Vec3}
    (hd : DifferentiableAt ℝ F x) (ht : div F x = 0)
    (hs : ∀ i j, pd F x i j = pd F x j i) :
    divMat (fun y => maxwellStress (F y)) x = 0 := by
  have hc (i : Fin 3) : DifferentiableAt ℝ (fun y => F y i) x :=
    differentiableAt_pi.mp hd i
  have hsq : DifferentiableAt ℝ (fun y => F y ⬝ᵥ F y) x :=
    DifferentiableAt.fun_sum fun k _ => (hc k).mul (hc k)
  have hdq (j : Fin 3) :
      fderiv ℝ (fun y => F y ⬝ᵥ F y) x (Pi.single j 1) =
        2 * ∑ k, F x k * pd F x k j := by
    unfold dotProduct
    rw [fderiv_fun_sum (A := fun k y => F y k * F y k)
      (fun k _ => (hc k).mul (hc k)), _root_.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [fderiv_fun_mul (hc k) (hc k), fderiv_apply hd k, two_mul]
    rfl
  have he (i j : Fin 3) :
      fderiv ℝ (fun y => maxwellStress (F y) i j) x (Pi.single j 1) =
        (1 / (4 * π)) * (F x i * pd F x j j + F x j * pd F x i j -
          (∑ k, F x k * pd F x k j) * (1 : Mat3) i j) := by
    simp only [maxwellStress, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, vecMulVec_apply]
    have h1 : DifferentiableAt ℝ (fun y => F y i * F y j) x := (hc i).mul (hc j)
    have h2 := (hsq.const_mul (1 / 2 : ℝ)).mul_const ((1 : Mat3) i j)
    have h12 : DifferentiableAt ℝ (fun y => F y i * F y j - 1 / 2 * (F y ⬝ᵥ F y) *
        (1 : Mat3) i j) x := h1.sub h2
    rw [fderiv_const_mul h12, fderiv_fun_sub h1 h2,
      fderiv_fun_mul (hc i) (hc j), fderiv_mul_const (hsq.const_mul _),
      fderiv_const_mul hsq, fderiv_apply hd i, fderiv_apply hd j]
    simp only [_root_.smul_apply, _root_.sub_apply, _root_.add_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hdq, pd]
    ring
  ext i
  simp only [divMat, he, Pi.zero_apply]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, show ∑ j, pd F x j j = 0 from ht]
  simp [Matrix.one_apply, hs i]

end PotentialField

theorem lem0_1_cutout_potential_proof (U : Set (Fin 2 → ℝ)) (_hU : MeasurableSet U)
    (Bz : (Fin 2 → ℝ) → ℝ) (hBz : IntegrableOn Bz U) (r : Vec3) (hr : 0 < r 2) :
    DifferentiableAt ℝ (potFieldOn U Bz) r ∧ div (potFieldOn U Bz) r = 0 ∧
      curl (potFieldOn U Bz) r = 0 ∧
      divMat (fun y => maxwellStress (potFieldOn U Bz y)) r = 0 := by
  obtain ⟨hd, ht, hc⟩ := PotentialField.harmonicField hBz hr
  refine ⟨hd, ht, hc, PotentialField.stressOfSymmetric hd ht ?_⟩
  intro i j
  exact sub_eq_zero.mp (PotentialField.zeroDerivativeFunctional hBz hr
    (PotentialField.entry i j - PotentialField.entry j i) (by
      intro v _
      rw [_root_.sub_apply, PotentialField.symmJac v i j, sub_self]))

end SolarMHSVirial

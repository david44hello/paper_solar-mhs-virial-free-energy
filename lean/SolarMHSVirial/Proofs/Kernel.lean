-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Proofs.Auxiliary
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The kernel `v / |v|³` and its derivative
-/

@[expose] public section
noncomputable section

namespace SolarMHSVirial
open MeasureTheory Matrix Real Filter Topology

namespace PotentialField

abbrev Plane := Fin 2 → ℝ

theorem sqEucl (v : Vec3) : eucl v ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))

theorem coordBound (v : Vec3) (i : Fin 3) : |v i| ≤ eucl v := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, sq]
  exact Finset.single_le_sum (f := fun j => v j * v j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem normBound (v : Vec3) : ‖v‖ ≤ eucl v := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  exact coordBound v i

theorem zBound (r : Vec3) (s : Plane) : r 2 ≤ eucl (r - photo s) := by
  simpa [photo] using (le_abs_self _).trans (coordBound (r - photo s) 2)

theorem dotBound (v u : Vec3) : |v ⬝ᵥ u| ≤ 3 * eucl v * ‖u‖ := by
  calc
    _ ≤ ∑ i, |v i * u i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 3, eucl v * ‖u‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (coordBound v i) (norm_le_pi_norm u i) (abs_nonneg _)
        (Real.sqrt_nonneg _)
    _ = _ := by simp [mul_assoc]

def projection (v : Vec3) : Vec3 →L[ℝ] ℝ :=
  ∑ i : Fin 3, v i • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)

theorem projection_apply (v u : Vec3) : projection v u = v ⬝ᵥ u := by
  simp [projection, dotProduct, _root_.sum_apply]

def kernel (v : Vec3) := (eucl v ^ 3)⁻¹ • v

def jac (v : Vec3) : Vec3 →L[ℝ] Vec3 :=
  (eucl v ^ 3)⁻¹ • ContinuousLinearMap.id ℝ Vec3 -
    (3 / eucl v ^ 5) • (projection v).smulRight v

theorem jac_apply (v u : Vec3) :
    jac v u = (eucl v ^ 3)⁻¹ • u - (3 / eucl v ^ 5) • ((v ⬝ᵥ u) • v) := by
  simp [jac, projection_apply]

theorem jacBound {v : Vec3} (hv : 0 < eucl v) : ‖jac v‖ ≤ 10 / eucl v ^ 3 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [jac_apply]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (eucl v ^ 3)⁻¹),
    abs_of_pos (by positivity : 0 < 3 / eucl v ^ 5)]
  refine (add_le_add (mul_le_mul_of_nonneg_left le_rfl (by positivity))
    (mul_le_mul_of_nonneg_left
      (mul_le_mul (dotBound v u) (normBound v) (norm_nonneg _) (by positivity))
      (by positivity))).trans_eq ?_
  field_simp
  ring

theorem kernelBound {v : Vec3} (hv : 0 < eucl v) : ‖kernel v‖ ≤ 1 / eucl v ^ 2 := by
  rw [kernel, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (normBound v) (by positivity)).trans_eq ?_
  field_simp

theorem kernelDerivative {v : Vec3} (hv : 0 < eucl v) :
    HasFDerivAt kernel (jac v) v := by
  let L := fun i => (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)
  have hs : HasFDerivAt (fun x : Vec3 => x ⬝ᵥ x) ((2 : ℝ) • projection v) v := by
    have h (i : Fin 3) : HasFDerivAt (fun x : Vec3 => x i * x i)
        (v i • L i + v i • L i) v := (L i).hasFDerivAt.mul (L i).hasFDerivAt
    simpa only [dotProduct, projection, L, two_smul, Finset.sum_add_distrib] using
      HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)
  have hpos : 0 < v ⬝ᵥ v := by rw [← sqEucl]; positivity
  have hrt := hs.sqrt hpos.ne'
  have hpow := hrt.pow 3
  have hinv := (hasDerivAt_inv (pow_ne_zero 3 hv.ne')).comp_hasFDerivAt v hpow
  refine (hinv.smul (hasFDerivAt_id v)).congr_fderiv ?_
  ext u i
  simp only [jac_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    _root_.add_apply, _root_.smul_apply, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, projection_apply, Nat.cast_ofNat, nsmul_eq_mul, smul_eq_mul,
    id_eq, Function.comp_apply]
  unfold eucl at *
  field_simp
  ring

theorem photoContinuous : Continuous photo := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [photo] <;> fun_prop

theorem euclContinuous : Continuous eucl :=
  (continuous_id.dotProduct continuous_id).sqrt

theorem kernelContinuous {r : Vec3} (hr : 0 < r 2) :
    Continuous (fun s => kernel (r - photo s)) := by
  have hd := continuous_const (y := r) |>.sub photoContinuous
  exact ((euclContinuous.comp hd).pow 3).inv₀
    (fun s => pow_ne_zero _ (hr.trans_le (zBound r s)).ne') |>.smul hd

theorem jacContinuous {r : Vec3} (hr : 0 < r 2) :
    Continuous (fun s => jac (r - photo s)) := by
  have hd := continuous_const (y := r) |>.sub photoContinuous
  have hn := euclContinuous.comp hd
  have hp (k : ℕ) (s : Plane) : eucl (r - photo s) ^ k ≠ 0 :=
    pow_ne_zero _ (hr.trans_le (zBound r s)).ne'
  have hpr : Continuous (fun s => projection (r - photo s)) := by
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp hd).smul continuous_const
  have hc : Continuous (fun s => (projection (r - photo s)).smulRight (r - photo s)) :=
    ((ContinuousLinearMap.smulRightL ℝ Vec3 Vec3).continuous.comp hpr).clm_apply hd
  exact (((hn.pow 3).inv₀ (hp 3)).smul continuous_const).sub
    ((continuous_const.div (hn.pow 5) (hp 5)).smul hc)

theorem kernelIntegrable {U : Set Plane} {Bz : Plane → ℝ} (hB : IntegrableOn Bz U)
    {r : Vec3} (hr : 0 < r 2) :
    IntegrableOn (fun s => Bz s • kernel (r - photo s)) U := by
  apply (hB.abs.mul_const (1 / (r 2)^2)).mono'
    (hB.aestronglyMeasurable.smul (kernelContinuous hr).aestronglyMeasurable)
  filter_upwards with s
  change ‖Bz s • kernel (r - photo s)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (kernelBound (hr.trans_le (zBound r s))).trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hr.le (zBound r s) _))

theorem jacIntegrable {U : Set Plane} {Bz : Plane → ℝ} (hB : IntegrableOn Bz U)
    {r : Vec3} (hr : 0 < r 2) :
    IntegrableOn (fun s => Bz s • jac (r - photo s)) U := by
  apply (hB.abs.mul_const (10 / (r 2)^3)).mono'
    (hB.aestronglyMeasurable.smul (jacContinuous hr).aestronglyMeasurable)
  filter_upwards with s
  change ‖Bz s • jac (r - photo s)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (jacBound (hr.trans_le (zBound r s))).trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ hr.le (zBound r s) _))

theorem potential_eq (U : Set Plane) (Bz : Plane → ℝ) :
    potFieldOn U Bz = fun r => (1 / (2 * π)) • ∫ s in U, Bz s • kernel (r - photo s) := by
  funext r
  simp only [potFieldOn, kernel, div_eq_mul_inv, smul_smul]

theorem potentialDerivative {U : Set Plane} {Bz : Plane → ℝ} (hB : IntegrableOn Bz U)
    {r : Vec3} (hr : 0 < r 2) :
    HasFDerivAt (potFieldOn U Bz)
      ((1 / (2 * π)) • ∫ s in U, Bz s • jac (r - photo s)) r := by
  rw [potential_eq]
  let V : Set Vec3 := {x | r 2 / 2 < x 2}
  have hV : V ∈ 𝓝 r := (continuous_apply (2 : Fin 3)).continuousAt.preimage_mem_nhds
    (lt_mem_nhds (half_lt_self hr))
  refine HasFDerivAt.const_smul (f := fun x => ∫ s in U, Bz s • kernel (x - photo s))
    (f' := ∫ s in U, Bz s • jac (r - photo s)) ?_ (1 / (2 * π))
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x s => Bz s • kernel (x - photo s))
    (F' := fun x s => Bz s • jac (x - photo s)) hV _
    (kernelIntegrable hB hr) (jacIntegrable hB hr).aestronglyMeasurable _
    (hB.abs.mul_const (10 / (r 2 / 2) ^ 3))
  · filter_upwards with s
    intro x hx
    have hpos := lt_trans (half_pos hr) (show r 2 / 2 < x 2 from hx)
    have h := kernelDerivative (hpos.trans_le (zBound x s))
    have ht := h.comp x ((hasFDerivAt_id x).sub_const (photo s))
    simp only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] at ht
    exact ht.const_smul (Bz s)
  · filter_upwards [hV] with x hx
    exact (kernelIntegrable hB (lt_trans (half_pos hr) (show r 2 / 2 < x 2 from hx))).aestronglyMeasurable
  · filter_upwards with s
    intro x hx
    have hlow := (show r 2 / 2 < x 2 from hx).le.trans (zBound x s)
    rw [norm_smul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (jacBound ((half_pos hr).trans_le hlow)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (half_pos hr).le hlow _))

end PotentialField
end SolarMHSVirial

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Proofs.Auxiliary
public import SolarMHSVirial.Proofs.Kernel
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The mass of the Poisson kernel in the plane
-/

@[expose] public section
noncomputable section

namespace SolarMHSVirial
open MeasureTheory Matrix Real Filter Topology

namespace PotentialField
open Set

/-- Unnormalized planar Poisson kernel of a source at height z. -/
def poisson (z : ℝ) (s : Plane) :=
  z / Real.sqrt (s 0 ^ 2 + s 1 ^ 2 + z ^ 2) ^ 3

theorem radialMass {z : ℝ} (hz : 0 < z) :
    (∫ t in Ioi (0 : ℝ), t * (z / Real.sqrt (t ^ 2 + z ^ 2) ^ 3)) = 1 := by
  let g := fun t : ℝ => -z / Real.sqrt (t ^ 2 + z ^ 2)
  have hd (t : ℝ) (_ : t ∈ Ici (0 : ℝ)) :
      HasDerivAt g (t * (z / Real.sqrt (t ^ 2 + z ^ 2) ^ 3)) t := by
    have hpos : 0 < t ^ 2 + z ^ 2 := by positivity
    have hsq := (((hasDerivAt_id' t).pow 2).add_const (z ^ 2)).sqrt hpos.ne'
    have hs := Real.sqrt_pos.mpr hpos
    convert (hasDerivAt_const t (-z)).div hsq hs.ne' using 1
    norm_num
    field_simp
  have ht : Tendsto g atTop (𝓝 0) := by
    have htop : Tendsto (fun t : ℝ => t ^ 2 + z ^ 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop (by norm_num))
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp htop)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd _ ht]
  · simp [g, Real.sqrt_sq hz.le, hz.ne']
  · intro t ht'
    have : 0 < t := ht'
    positivity

theorem mass {z : ℝ} (hz : 0 < z) : (∫ s, poisson z s) = 2 * π := by
  let f := fun p : ℝ × ℝ => z / Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + z ^ 2) ^ 3
  have hf : poisson z = fun s => f (MeasurableEquiv.finTwoArrow s) := by
    funext s
    rfl
  rw [hf, (volume_preserving_finTwoArrow ℝ).integral_comp' f, ← integral_comp_polarCoord_symm,
    polarCoord_target]
  have hpolar (p : ℝ × ℝ) : p.1 • f (polarCoord.symm p) =
      p.1 * (z / Real.sqrt (p.1 ^ 2 + z ^ 2) ^ 3) * (1 : ℝ) := by
    change p.1 * (z / Real.sqrt ((p.1 * Real.cos p.2) ^ 2 +
      (p.1 * Real.sin p.2) ^ 2 + z ^ 2) ^ 3) = _
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, mul_one]
  simp_rw [hpolar]
  have h := setIntegral_prod_mul
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (s := Ioi (0 : ℝ)) (t := Ioo (-π) π)
    (fun t : ℝ => t * (z / Real.sqrt (t ^ 2 + z ^ 2) ^ 3)) (fun _ => (1 : ℝ))
  rw [Measure.volume_eq_prod, h, radialMass hz, one_mul, integral_const,
    measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]), smul_eq_mul, mul_one]
  ring

theorem massAt {z : ℝ} (hz : 0 < z) (a : Plane) :
    (∫ s, poisson z (s - a)) = 2 * π := by
  rw [integral_sub_right_eq_self, mass hz]

theorem poissonIntegrable {z : ℝ} (hz : 0 < z) (a : Plane) :
    Integrable (fun s => poisson z (s - a)) :=
  Integrable.of_integral_ne_zero (by rw [massAt hz]; positivity)

end PotentialField
end SolarMHSVirial

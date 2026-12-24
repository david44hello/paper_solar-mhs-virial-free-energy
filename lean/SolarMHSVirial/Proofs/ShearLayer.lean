-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Proofs.Auxiliary
public import SolarMHSVirial.Proofs.ShearMatrix
public import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Algebra of the slack matrix
-/

@[expose] public section
noncomputable section

namespace SolarMHSVirial
open Matrix Real MeasureTheory Filter Topology

theorem cor3A_split_proof (B : Vec3) (R : Mat3) :
    liftedStress (vecMulVec B B + R) = maxwellStress B - effPressure R := by
  rw [liftedStress, maxwellStress, effPressure, trace_add, trace_vecMulVec]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem cor3A_peff_psd_proof (R : Mat3) (hR : R.IsSymm) :
    (effPressure R).PosSemidef ↔ ∀ v, v ⬝ᵥ (R *ᵥ v) ≤ (1 / 2) * R.trace * (v ⬝ᵥ v) := by
  have he : (effPressure R).IsHermitian := by
    apply isHermitian_iff_isSymm.mpr
    simp only [effPressure, IsSymm, transpose_smul, transpose_sub, transpose_one, hR.eq]
  rw [posSemidef_iff_dotProduct_mulVec, and_iff_right he]
  apply forall_congr'
  intro v
  simp only [star_trivial, effPressure, smul_mulVec, sub_mulVec, one_mulVec,
    dotProduct_smul, dotProduct_sub, smul_eq_mul]
  rw [mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg]

theorem cor3A_isotropic_proof (B : Vec3) (peff : ℝ) :
    liftedStress (vecMulVec B B + (8 * π * peff) • (1 : Mat3)) =
        maxwellStress B - peff • (1 : Mat3) ∧
      (1 / (8 * π)) * (vecMulVec B B + (8 * π * peff) • (1 : Mat3)).trace =
        (B ⬝ᵥ B) / (8 * π) + 3 * peff := by
  have := Real.pi_pos
  rw [cor3A_split_proof, effPressure, trace_add, trace_smul, trace_one,
    trace_vecMulVec, Fintype.card_fin]
  constructor
  · ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_ofNat]
    field_simp
    ring
  · simp only [smul_eq_mul, Nat.cast_ofNat]
    field_simp

theorem cor3A_1ii_slack_proof (Bx Bz b : ℝ) :
    (collapseSlack Bx Bz b).PosSemidef ∧
      (collapseSlack Bx Bz b).charpoly =
        Polynomial.X * (Polynomial.X - Polynomial.C (Real.sqrt (Bx ^ 2 + Bz ^ 2) * |b|)) *
          (Polynomial.X - Polynomial.C (2 * (Real.sqrt (Bx ^ 2 + Bz ^ 2) * |b|))) := by
  let c := Real.sqrt (Bx ^ 2 + Bz ^ 2) * |b|
  have he : c ^ 2 = (Bx*b) ^ 2 + (Bz*b) ^ 2 := by
    unfold c
    rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
    ring
  refine ⟨SolarMHSVirial.Shear.layerPsd (u := Bx*b) (v := Bz*b) (c := c) (by unfold c; positivity) he, ?_⟩
  have hp := congrArg (Polynomial.C (R := ℝ)) he
  simp only [map_pow, map_add, map_mul] at hp
  change (SolarMHSVirial.Shear.layerSlack (Bx*b) (Bz*b) c).charpoly = Polynomial.X *
    (Polynomial.X - Polynomial.C c) * (Polynomial.X - Polynomial.C (2 * c))
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix, SolarMHSVirial.Shear.layerSlack, map_ofNat]
  linear_combination (Polynomial.X - Polynomial.C c) * hp

theorem cor3A_2_pinning_proof (B : Vec3) (R : Mat3) (peff : ℝ)
    (hpin : vecMulVec B B + R = vecMulVec B B) (hiso : R = (8 * π * peff) • (1 : Mat3)) :
    R = 0 ∧ peff = 0 := by
  have hr : R = 0 := add_left_cancel (hpin.trans (add_zero _).symm)
  have h := congrFun (congrFun (hiso.symm.trans hr) 0) 0
  simp [Real.pi_ne_zero] at h
  exact ⟨hr, h⟩

theorem cor3A_2_noisy_proof (b e : Vec3) (a : ℝ) :
    (1 / 2 : ℝ) • (vecMulVec (b + a • e) (b + a • e) + vecMulVec (b - a • e) (b - a • e)) =
        vecMulVec b b + a ^ 2 • vecMulVec e e ∧
      (1 / 2 : ℝ) • ((b + a • e) + (b - a • e)) = b := by
  constructor
  · ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  · ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

end SolarMHSVirial

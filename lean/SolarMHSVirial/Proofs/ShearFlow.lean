-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Proofs.Auxiliary
public import SolarMHSVirial.Proofs.ShearBox
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# The stress of a flow against the strain of the test field
-/

@[expose] public section
noncomputable section

namespace SolarMHSVirial

open Matrix Real MeasureTheory

theorem symJacSymm (w : Vec3 → Vec3) (x : Vec3) : (symJac w x).IsSymm := by
  ext i j
  simp [symJac, add_comm]

theorem maxwellSymm (B : Vec3) : (maxwellStress B).IsSymm := by
  simp only [IsSymm, maxwellStress, transpose_smul, transpose_sub, transpose_one, transpose_vecMulVec]

theorem flowFrob (P b v : Vec3) (ρ p : ℝ) (S : Mat3) (hs : S.IsSymm) (ht : S.trace = 0) :
    frob (maxwellStress (P + b) - ρ • vecMulVec v v - p • (1 : Mat3) - maxwellStress P) S =
    1 / (2 * π) * (b ⬝ᵥ S *ᵥ P) + 1 / (4 * π) * (b ⬝ᵥ S *ᵥ b) -
      ρ * (v ⬝ᵥ S *ᵥ v) := by
  obtain ⟨h1, h2, h3⟩ := thm2A_contractions_proof P b S hs ht p
  rw [thm2A_stress_split_proof]
  simp only [frobTrace _ _ hs, Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add] at h1 h2 h3 ⊢
  rw [h1, h2, h3, Matrix.mul_smul, trace_smul, mul_vecMulVec, trace_vecMulVec,
    dotProduct_comm (S *ᵥ v) v, smul_eq_mul]
  ring

theorem flowBoundary (P b v w : Vec3) (ρ p : ℝ) (hb : b 2 = 0) (hv : v 2 = 0)
    (hw : w 2 = 0) :
    w ⬝ᵥ (maxwellStress (P + b) - ρ • vecMulVec v v - p • (1 : Mat3) - maxwellStress P) *ᵥ zhat =
      1 / (4 * π) * ((w 0 * b 0 + w 1 * b 1) * (P 2 + b 2)) := by
  obtain ⟨h1, h2, h3⟩ := thm2A_boundary_terms_proof P b w p hw hb
  have hzero : (ρ • vecMulVec v v) *ᵥ zhat = 0 := by
    rw [smul_mulVec, vecMulVec_mulVec]
    simp [dotProduct, Fin.sum_univ_three, zhat, hv]
  rw [thm2A_stress_split_proof]
  simp only [sub_mulVec, add_mulVec, dotProduct_add, dotProduct_sub, hzero, dotProduct_zero,
    h1, h2, h3, hb]
  ring

end SolarMHSVirial

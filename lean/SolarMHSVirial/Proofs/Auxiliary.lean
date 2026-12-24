-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs

/-!
# Further definitions that only the proofs use
-/

@[expose] public section

namespace SolarMHSVirial

open Matrix Real MeasureTheory Set Filter Topology

/-- Linearized stress `L_pot(b̃) = (1/4π)(B_pot b̃ᵀ + b̃ B_potᵀ − (B_pot·b̃) I₃)`
(proof of Theorem 2A). -/
noncomputable def linStress (Bp b : Vec3) : Mat3 :=
  (1 / (4 * π)) • (vecMulVec Bp b + vecMulVec b Bp - (Bp ⬝ᵥ b) • (1 : Mat3))

/-- The integral over the bottom face `Σ₀ = [a₀, b₀] × [a₁, b₁] × {a₂}` of a box `[a, b] ⊂ ℝ³`
(the face that Mathlib's divergence theorem names with `Fin.insertNth 2 (a 2)`). -/
noncomputable def boxBottomIntegral (a b : Vec3) (f : Vec3 → ℝ) : ℝ :=
  ∫ y in Set.Icc (a ∘ (Fin.succAbove (2 : Fin 3))) (b ∘ (Fin.succAbove (2 : Fin 3))),
    f (Fin.insertNth (2 : Fin 3) (a 2) y)

/-- Second partial derivative `∂_a ∂_b ψ` at `x`. -/
noncomputable def pd2 (ψ : Vec3 → ℝ) (x : Vec3) (a b : Fin 3) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ ψ y (Pi.single b 1)) x (Pi.single a 1)

/-- The pointwise slack matrix `R_ε` of the proof of Corollary 3A(1)(ii), for a poloidal field
`(B_x, 0, B_z)` and toroidal shear `b`, with `c = |B_pol| |b|`. -/
noncomputable def collapseSlack (Bx Bz b : ℝ) : Mat3 :=
  !![Real.sqrt (Bx ^ 2 + Bz ^ 2) * |b|, -(Bx * b), 0;
     -(Bx * b), Real.sqrt (Bx ^ 2 + Bz ^ 2) * |b|, -(Bz * b);
     0, -(Bz * b), Real.sqrt (Bx ^ 2 + Bz ^ 2) * |b|]

end SolarMHSVirial

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

/-!
# Definitions for "Horizontal Shear Breaks the Force-Free Barrier in Solar Coronal Free Energy"

Vectors of `ℝ³` are `Vec3 = Fin 3 → ℝ` with components `0 = x`, `1 = y`, `2 = z`; their
Euclidean squared length is written `v ⬝ᵥ v` (the `Pi` sup norm of Mathlib is never used for a
physical length). Matrices are `Mat3 = Matrix (Fin 3) (Fin 3) ℝ`. Gaussian CGS units: magnetic
energy density is `|B|² / (8π)`.

* Stress tensors: `maxwellStress` (`T_M(B)`), `liftedStress` (`T_M(Q)`, Theorem 3),
  `linStress` (`L_pot(b̃)`, proof of Theorem 2A), `effPressure` (`P_eff(R)`, Corollary 3A),
  the Frobenius contraction `frob` (`A : S`).
* Calculus on fields `Vec3 → Vec3` and `Vec3 → Mat3`: partial derivatives `pd`, `div`, `curl`,
  `divMat` (row divergence `(∇·M)_i = Σ_j ∂_j M_ij`), the strain `symJac`.
* Block matrices: `momentMatrix` (`[[Q, B], [Bᵀ, 1]]`, Theorem 3) and `schurBlock`
  (`[[A, q], [qᵀ, t]]`, Eq. (11)).
* The closed-form bound `closedFormLB` (Eq. (8)) and the arcade bound `arcadeLB` (Eq. (9)).
* Spherical Bessel functions `sj0`, `sj1`, `sj2` and the cavity profile (Theorem 1).
* The rectangular-pixel kernels `Gx`, `Gy`, `Gz` (Eq. (5)) as closed forms.
* `boxBottomIntegral`: the integral over the bottom face `Σ₀` of a box `[a, b] ⊂ ℝ³`.
-/

@[expose] public section

namespace SolarMHSVirial

open Matrix Real MeasureTheory

/-- A vector of `ℝ³`: components `0 = x`, `1 = y`, `2 = z`. -/
abbrev Vec3 := Fin 3 → ℝ

/-- A real `3 × 3` matrix. -/
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-- The unit vertical vector `ẑ`. -/
def zhat : Vec3 := ![0, 0, 1]

/-- Maxwell stress tensor `T_M(B) = (1/4π)(B Bᵀ − ½|B|² I₃)` (Section 2). -/
noncomputable def maxwellStress (B : Vec3) : Mat3 :=
  (1 / (4 * π)) • (vecMulVec B B - ((1 / 2 : ℝ) * (B ⬝ᵥ B)) • (1 : Mat3))

/-- Lifted Maxwell stress `T_M(Q) = (1/4π)(Q − ½ Tr(Q) I₃)` of a matrix field value (Theorem 3). -/
noncomputable def liftedStress (Q : Mat3) : Mat3 :=
  (1 / (4 * π)) • (Q - ((1 / 2 : ℝ) * Q.trace) • (1 : Mat3))

/-- Linearized stress `L_pot(b̃) = (1/4π)(B_pot b̃ᵀ + b̃ B_potᵀ − (B_pot·b̃) I₃)`
(proof of Theorem 2A). -/
noncomputable def linStress (Bp b : Vec3) : Mat3 :=
  (1 / (4 * π)) • (vecMulVec Bp b + vecMulVec b Bp - (Bp ⬝ᵥ b) • (1 : Mat3))

/-- Effective pressure tensor `P_eff(R) = (1/4π)(½ Tr(R) I₃ − R)` (Corollary 3A). -/
noncomputable def effPressure (R : Mat3) : Mat3 :=
  (1 / (4 * π)) • (((1 / 2 : ℝ) * R.trace) • (1 : Mat3) - R)

/-- Frobenius contraction `A : S = Σᵢⱼ Aᵢⱼ Sᵢⱼ`. -/
def frob (A S : Mat3) : ℝ := ∑ i, ∑ j, A i j * S i j

/-- Partial derivative `∂ⱼ Fᵢ` at `x` of a field `F : ℝ³ → ℝ³`. -/
noncomputable def pd (F : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) : ℝ :=
  fderiv ℝ F x (Pi.single j 1) i

/-- Divergence `∇·F = Σⱼ ∂ⱼ Fⱼ` at `x`. -/
noncomputable def div (F : Vec3 → Vec3) (x : Vec3) : ℝ := ∑ j, pd F x j j

/-- Curl `∇×F` at `x`. -/
noncomputable def curl (F : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  ![pd F x 2 1 - pd F x 1 2, pd F x 0 2 - pd F x 2 0, pd F x 1 0 - pd F x 0 1]

/-- Row divergence `(∇·M)ᵢ = Σⱼ ∂ⱼ Mᵢⱼ` at `x` of a matrix field `M : ℝ³ → Mat3`. -/
noncomputable def divMat (M : Vec3 → Mat3) (x : Vec3) : Vec3 :=
  fun i => ∑ j, fderiv ℝ (fun y => M y i j) x (Pi.single j 1)

/-- Strain-rate tensor `S_w = ½(∇w + ∇wᵀ)` at `x`. -/
noncomputable def symJac (w : Vec3 → Vec3) (x : Vec3) : Mat3 :=
  fun i j => (pd w x i j + pd w x j i) / 2

/-- The `4 × 4` augmented moment matrix `[[Q, B], [Bᵀ, 1]]` (Theorem 3). -/
def momentMatrix (Q : Mat3) (B : Vec3) : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ :=
  fromBlocks Q (replicateCol (Fin 1) B) (replicateRow (Fin 1) B) 1

/-- The `4 × 4` Schur block `[[A, q], [qᵀ, t]]` of the linear matrix inequality (11). -/
def schurBlock (A : Mat3) (q : Vec3) (t : ℝ) : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ :=
  fromBlocks A (replicateCol (Fin 1) q) (replicateRow (Fin 1) q) (fun _ _ => t)

/-- The closed-form quadratic lower bound of Eq. (8):
`((√(C₁² + 4 C₂ |I|) − C₁) / (2 C₂))²`. -/
noncomputable def closedFormLB (C1 C2 I : ℝ) : ℝ :=
  ((Real.sqrt (C1 ^ 2 + 4 * C2 * |I|) - C1) / (2 * C2)) ^ 2

/-- The 2.5D arcade bound of Eq. (9): `W²/(4 E_pot)` if `W ≤ 2 E_pot`, else `W − E_pot`. -/
noncomputable def arcadeLB (W Epot : ℝ) : ℝ :=
  if W ≤ 2 * Epot then W ^ 2 / (4 * Epot) else W - Epot

/-- Spherical Bessel function `j₀(u) = sin u / u`. -/
noncomputable def sj0 (u : ℝ) : ℝ := Real.sin u / u

/-- Spherical Bessel function `j₁(u) = sin u / u² − cos u / u`. -/
noncomputable def sj1 (u : ℝ) : ℝ := Real.sin u / u ^ 2 - Real.cos u / u

/-- Spherical Bessel function `j₂(u) = (3/u³ − 1/u) sin u − 3 cos u / u²`. -/
noncomputable def sj2 (u : ℝ) : ℝ := (3 / u ^ 3 - 1 / u) * Real.sin u - 3 * Real.cos u / u ^ 2

/-- The general regular radial solution `Φ(r) = −(4π c₀/α²) r² + C r j₁(α r)` (proof of
Theorem 1). -/
noncomputable def cavityPhi (c0 α C : ℝ) (r : ℝ) : ℝ :=
  -(4 * π * c0 / α ^ 2) * r ^ 2 + C * (r * sj1 (α * r))

/-- The cavity profile of Eq. (6): `Φ(r) = (4π c₀ R⁴/u²)(r j₁(u r/R)/(R j₁(u)) − r²/R²)`. -/
noncomputable def cavityProfile (c0 R u : ℝ) (r : ℝ) : ℝ :=
  4 * π * c0 * R ^ 4 / u ^ 2 * (r * sj1 (u * r / R) / (R * sj1 u) - r ^ 2 / R ^ 2)

/-- Kernel `G_x(u₁, u₂; v₁, v₂; z)` of Eq. (5) in closed form. -/
noncomputable def Gx (u1 u2 v1 v2 z : ℝ) : ℝ :=
  (1 / (2 * π)) *
    ((arsinh (v2 / Real.sqrt (u1 ^ 2 + z ^ 2)) - arsinh (v2 / Real.sqrt (u2 ^ 2 + z ^ 2))) -
      (arsinh (v1 / Real.sqrt (u1 ^ 2 + z ^ 2)) - arsinh (v1 / Real.sqrt (u2 ^ 2 + z ^ 2))))

/-- Kernel `G_y(u₁, u₂; v₁, v₂; z)` of Eq. (5) in closed form. -/
noncomputable def Gy (u1 u2 v1 v2 z : ℝ) : ℝ :=
  (1 / (2 * π)) *
    ((arsinh (u2 / Real.sqrt (v1 ^ 2 + z ^ 2)) - arsinh (u2 / Real.sqrt (v2 ^ 2 + z ^ 2))) -
      (arsinh (u1 / Real.sqrt (v1 ^ 2 + z ^ 2)) - arsinh (u1 / Real.sqrt (v2 ^ 2 + z ^ 2))))

/-- The corner function `arctan(u v / (z √(u² + v² + z²)))` of `G_z`. -/
noncomputable def gzCorner (u v z : ℝ) : ℝ :=
  Real.arctan (u * v / (z * Real.sqrt (u ^ 2 + v ^ 2 + z ^ 2)))

/-- Kernel `G_z(u₁, u₂; v₁, v₂; z)` of Eq. (5) in closed form (double difference of corners). -/
noncomputable def Gz (u1 u2 v1 v2 z : ℝ) : ℝ :=
  (1 / (2 * π)) *
    ((gzCorner u2 v2 z - gzCorner u1 v2 z) - (gzCorner u2 v1 z - gzCorner u1 v1 z))

/-- The open box `(a, b) = Πᵢ (aᵢ, bᵢ)`. -/
def openBox (a b : Vec3) : Set Vec3 := Set.pi Set.univ fun i => Set.Ioo (a i) (b i)

/-- The integral over the bottom face `Σ₀ = [a₀, b₀] × [a₁, b₁] × {a₂}` of a box `[a, b] ⊂ ℝ³`
(the face that Mathlib's divergence theorem names with `Fin.insertNth 2 (a 2)`). -/
noncomputable def boxBottomIntegral (a b : Vec3) (f : Vec3 → ℝ) : ℝ :=
  ∫ y in Set.Icc (a ∘ (Fin.succAbove (2 : Fin 3))) (b ∘ (Fin.succAbove (2 : Fin 3))),
    f (Fin.insertNth (2 : Fin 3) (a 2) y)

/-- Energy `(1/8π) ∫ |F|² dμ` of a field `F` on a measure space. -/
noncomputable def energy {α : Type*} [MeasurableSpace α] (μ : Measure α) (F : α → Vec3) : ℝ :=
  (1 / (8 * π)) * ∫ x, F x ⬝ᵥ F x ∂μ

/-- Euclidean length `|v| = √(v·v)` of a vector of `ℝ³`. -/
noncomputable def eucl (v : Vec3) : ℝ := Real.sqrt (v ⬝ᵥ v)

/-- The photospheric point `(s₀, s₁, 0)` of `Γ₀ = {z = 0}`. -/
def photo (s : Fin 2 → ℝ) : Vec3 := ![s 0, s 1, 0]

/-- The potential field at `r` of the photospheric vertical field `B_z` restricted to a set
`U ⊆ Γ₀`: Eq. (3) with the integral over `U`,
`(1/2π) ∫_U B_z(r') (r − r')/|r − r'|³ dS'`. With `U = Σ₀` it is `B_pot^{Σ₀}`; with
`U = Γ₀ \ Σ₀` it is `B_ext`. -/
noncomputable def potFieldOn (U : Set (Fin 2 → ℝ)) (Bz : (Fin 2 → ℝ) → ℝ) (r : Vec3) : Vec3 :=
  (1 / (2 * π)) • ∫ s in U, (Bz s / eucl (r - photo s) ^ 3) • (r - photo s)

/-- The horizontal test field `w = (−∂_y ψ, ∂_x ψ, 0)` of a stream function `ψ` (Section 3.2). -/
noncomputable def testField (ψ : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  ![-(fderiv ℝ ψ x (Pi.single 1 1)), fderiv ℝ ψ x (Pi.single 0 1), 0]

/-- Second partial derivative `∂_a ∂_b ψ` at `x`. -/
noncomputable def pd2 (ψ : Vec3 → ℝ) (x : Vec3) (a b : Fin 3) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ ψ y (Pi.single b 1)) x (Pi.single a 1)

/-- The discrete boundary observable of Theorem 4 for one basis mode, on a finite pixel set `ι`
with pixel area `ΔA`: `ĝ = (ΔA/4π) Σⱼ (w_{H,j} · (B_{H,j} − (G_H B_z)ⱼ)) B_{z,j}`, where
`G k` is the linear Green's operator of the horizontal component `k` (Lemma 0). -/
noncomputable def gHat {ι : Type*} [Fintype ι] (dA : ℝ) (w : ι → Fin 2 → ℝ)
    (G : Fin 2 → Matrix ι ι ℝ) (BH : ι → Fin 2 → ℝ) (Bz : ι → ℝ) : ℝ :=
  dA / (4 * π) * ∑ j, (∑ k, w j k * (BH j k - (G k *ᵥ Bz) j)) * Bz j

/-- The pointwise slack matrix `R_ε` of the proof of Corollary 3A(1)(ii), for a poloidal field
`(B_x, 0, B_z)` and toroidal shear `b`, with `c = |B_pol| |b|`. -/
noncomputable def collapseSlack (Bx Bz b : ℝ) : Mat3 :=
  !![Real.sqrt (Bx ^ 2 + Bz ^ 2) * |b|, -(Bx * b), 0;
     -(Bx * b), Real.sqrt (Bx ^ 2 + Bz ^ 2) * |b|, -(Bz * b);
     0, -(Bz * b), Real.sqrt (Bx ^ 2 + Bz ^ 2) * |b|]

end SolarMHSVirial

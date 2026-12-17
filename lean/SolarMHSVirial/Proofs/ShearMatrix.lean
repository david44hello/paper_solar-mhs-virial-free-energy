-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

namespace SolarMHSVirial.Shear

open Matrix
open scoped MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n] {A R : Matrix n n ℝ}

/-- The Schur epigraph with a scalar lower-right block. -/
theorem schurIff (hA : A.PosDef) (q : n → ℝ) (t : ℝ) :
    (fromBlocks A (replicateCol (Fin 1) q) (replicateRow (Fin 1) q)
      (diagonal fun _ : (Fin 1) => t)).PosSemidef ↔ q ⬝ᵥ A⁻¹ *ᵥ q ≤ t := by
  let := hA.isUnit.invertible
  have he : (replicateCol (Fin 1) q)ᴴ = replicateRow (Fin 1) q := by simp
  rw [← he, PosDef.fromBlocks₁₁ _ _ hA, he, Matrix.mul_assoc, ← replicateCol_mulVec]
  have hblock : diagonal (fun _ : (Fin 1) => t) -
      replicateRow (Fin 1) q * replicateCol (Fin 1) (A⁻¹ *ᵥ q) =
      diagonal (fun _ : (Fin 1) => t - q ⬝ᵥ A⁻¹ *ᵥ q) := by
    ext i j
    simp [Subsingleton.elim i j]
  rw [hblock, posSemidef_diagonal_iff]
  simp

omit [DecidableEq n] in
/-- Shor lifting is equivalent to positivity of the residual second moment. -/
theorem shorIff (Q : Matrix n n ℝ) (B : n → ℝ) :
    (fromBlocks Q (replicateCol (Fin 1) B) (replicateRow (Fin 1) B)
      (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef ↔ (Q - vecMulVec B B).PosSemidef := by
  let := (isUnit_one : IsUnit (1 : Matrix (Fin 1) (Fin 1) ℝ)).invertible
  have he : (replicateCol (Fin 1) B)ᴴ = replicateRow (Fin 1) B := by simp
  have hprod : replicateCol (Fin 1) B * replicateRow (Fin 1) B = vecMulVec B B := by
    ext i j
    simp [Matrix.mul_apply, vecMulVec_apply]
  rw [← he, PosDef.fromBlocks₂₂ _ _ PosDef.one, he, inv_one, Matrix.mul_one, hprod]

/-- The trace pairing of two positive semidefinite matrices has the right sign,
even when the product is not symmetric. -/
theorem tracePair (ha : A.PosSemidef) (hr : R.PosSemidef) : 0 ≤ (A * R).trace := by
  obtain ⟨M, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hr.nonneg
  rw [star_eq_conjTranspose, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  exact (ha.mul_mul_conjTranspose_same M).trace_nonneg

theorem solveInv (hA : A.PosDef) (q : n → ℝ) : A *ᵥ (A⁻¹ *ᵥ q) = q := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (A.isUnit_iff_isUnit_det.mp hA.isUnit), one_mulVec]

/-- A variational description of the inverse quadratic form. -/
theorem schurVariation (hA : A.PosDef) (q x : n → ℝ) :
    2 * (x ⬝ᵥ q) - x ⬝ᵥ A *ᵥ x ≤ q ⬝ᵥ A⁻¹ *ᵥ q := by
  have hs : (A⁻¹ *ᵥ q) ⬝ᵥ A *ᵥ x = x ⬝ᵥ q := by
    simpa [solveInv hA] using hA.isHermitian.star_dotProduct_mulVec_comm (A⁻¹ *ᵥ q) x
  have h := hA.posSemidef.dotProduct_mulVec_nonneg (x - A⁻¹ *ᵥ q)
  simp only [star_trivial, mulVec_sub, solveInv hA, sub_dotProduct, dotProduct_sub, hs,
    dotProduct_comm (A⁻¹ *ᵥ q) q] at h
  linarith

/-- The signed shear contribution and the Shor slack have a common lower bound. -/
theorem schurSquare (hA : A.PosDef) (hr : R.PosSemidef) (q b : n → ℝ) :
    0 ≤ b ⬝ᵥ A *ᵥ b + 4 * (b ⬝ᵥ q) + 4 * (q ⬝ᵥ A⁻¹ *ᵥ q) + (A * R).trace := by
  have h := schurVariation hA q ((-(1/2) : ℝ) • b)
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h
  linarith [tracePair hA.posSemidef hr]

/-- An eigenvalue floor controls the Schur penalty. -/
theorem schurPenalty (hA : A.PosDef) (q : n → ℝ) {d : ℝ} (hd : 0 < d)
    (hfloor : ∀ y : n → ℝ, d * (y ⬝ᵥ y) ≤ y ⬝ᵥ A *ᵥ y) :
    q ⬝ᵥ A⁻¹ *ᵥ q ≤ (q ⬝ᵥ q) / d := by
  let y := A⁻¹ *ᵥ q
  have hy : A *ᵥ y = q := solveInv hA q
  have h := hfloor y
  rw [hy, dotProduct_comm y q] at h
  have hz := (PosSemidef.one (n := n) (R := ℝ)).dotProduct_mulVec_nonneg (q - d • y)
  simp only [one_mulVec, star_trivial, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, dotProduct_comm y q] at hz
  apply (le_div_iff₀ hd).mpr
  change (q ⬝ᵥ y) * d ≤ _
  linarith [mul_le_mul_of_nonneg_left h hd.le]

omit [DecidableEq n] in
/-- Vanishing slack is detected by the rank of the augmented matrix.
The minor on rows i, last and columns j, last is the ij slack entry. -/
theorem augmentedRank (Q : Matrix n n ℝ) (B : n → ℝ) :
    (fromBlocks Q (replicateCol (Fin 1) B) (replicateRow (Fin 1) B)
      (1 : Matrix (Fin 1) (Fin 1) ℝ)).rank = 1 ↔ Q = vecMulVec B B := by
  let M := fromBlocks Q (replicateCol (Fin 1) B) (replicateRow (Fin 1) B)
    (1 : Matrix (Fin 1) (Fin 1) ℝ)
  constructor
  · intro h
    ext i j
    let pair := fun k : n => (![Sum.inl k, Sum.inr 0] : Fin 2 → n ⊕ (Fin 1))
    have hd : (M.submatrix (pair i) (pair j)).det = 0 := by
      by_contra hne
      have hr := M.rank_submatrix_le (pair i) (pair j)
      rw [rank_of_det_ne_zero hne, show M.rank = 1 from h] at hr
      simp at hr
    rw [Matrix.det_fin_two] at hd
    simp [M, pair, vecMulVec_apply] at hd ⊢
    exact sub_eq_zero.mp hd
  · intro h
    change M.rank = 1
    apply le_antisymm
    · let v : n ⊕ (Fin 1) → ℝ := Sum.elim B (fun _ => 1)
      have hm : M = vecMulVec v v := by
        ext i j
        cases i <;> cases j <;> simp [M, h, v, vecMulVec_apply, Matrix.one_apply]
        exact Subsingleton.elim _ _
      rw [hm]
      exact rank_vecMulVec_le v v
    · have hr := M.rank_submatrix_le Sum.inr Sum.inr
      change (1 : Matrix (Fin 1) (Fin 1) ℝ).rank ≤ M.rank at hr
      simpa using hr

/-- A common maximizing vector for the interpolated variational problem
compares its value with the weighted sum of separate maxima. -/
theorem schurConvex {D : Matrix n n ℝ} (hA : A.PosDef) (hD : D.PosDef)
    (p q : n → ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    let M := s • A + t • D
    let r := s • p + t • q
    M.PosDef ∧ r ⬝ᵥ M⁻¹ *ᵥ r ≤ s * (p ⬝ᵥ A⁻¹ *ᵥ p) + t * (q ⬝ᵥ D⁻¹ *ᵥ q) := by
  intro M r
  have hm : M.PosDef := by
    rcases hs.eq_or_lt with h | h
    · exact PosDef.posSemidef_add (hA.posSemidef.smul hs) (hD.smul (by linarith))
    · exact (hA.smul h).add_posSemidef (hD.posSemidef.smul ht)
  refine ⟨hm, ?_⟩
  let x := M⁻¹ *ᵥ r
  calc
    _ = 2 * (x ⬝ᵥ r) - x ⬝ᵥ M *ᵥ x := by
      rw [show M *ᵥ x = r from solveInv hm r, dotProduct_comm x r]
      change r ⬝ᵥ x = _
      ring
    _ = s * (2 * (x ⬝ᵥ p) - x ⬝ᵥ A *ᵥ x) + t * (2 * (x ⬝ᵥ q) - x ⬝ᵥ D *ᵥ x) := by
      simp only [M, r, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (schurVariation hA p x) hs)
      (mul_le_mul_of_nonneg_left (schurVariation hD q x) ht)

end SolarMHSVirial.Shear

namespace SolarMHSVirial.Shear

open Matrix MeasureTheory
open scoped Real

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Unnormalized shifted energy, contraction and inverse penalty. -/
def energyTerm (P B : n → ℝ) (Q : Matrix n n ℝ) : ℝ :=
  Q.trace - 2 * (P ⬝ᵥ B) + P ⬝ᵥ P

def contraction (P : n → ℝ) (S Q : Matrix n n ℝ) : ℝ :=
  (S * Q).trace - P ⬝ᵥ S *ᵥ P

def penalty (P : n → ℝ) (S : Matrix n n ℝ) : ℝ :=
  (S *ᵥ P) ⬝ᵥ (1 + (2 : ℝ) • S)⁻¹ *ᵥ (S *ᵥ P)

omit [DecidableEq n] in
theorem shiftedDecomposition (P B : n → ℝ) (Q : Matrix n n ℝ) :
    energyTerm P B Q = (B - P) ⬝ᵥ (B - P) + (Q - vecMulVec B B).trace := by
  rw [energyTerm, trace_sub, trace_vecMulVec, sub_dotProduct, dotProduct_sub,
    dotProduct_sub, dotProduct_comm B P]
  ring

omit [DecidableEq n] in
theorem shiftedNonneg (P B : n → ℝ) (Q : Matrix n n ℝ)
    (hr : (Q - vecMulVec B B).PosSemidef) : 0 ≤ energyTerm P B Q := by
  rw [shiftedDecomposition]
  exact add_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg ((B-P) i)) hr.trace_nonneg

/-- Pointwise comparison using the raw lifted stress and the potential field. -/
theorem stressComparison (P B : n → ℝ) (S Q : Matrix n n ℝ)
    (hs : S.IsSymm) (ha : (1 + (2 : ℝ) • S).PosDef)
    (hr : (Q - vecMulVec B B).PosSemidef) :
    0 ≤ energyTerm P B Q + 2 * contraction P S Q + 4 * penalty P S := by
  have h := schurSquare ha hr (S *ᵥ P) (B - P)
  have hsym : P ⬝ᵥ S *ᵥ B = B ⬝ᵥ S *ᵥ P := by
    simpa only [hs.eq] using dotProduct_transpose_mulVec S P B
  simp only [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub,
    mul_vecMulVec, trace_add, trace_sub, trace_smul, trace_vecMulVec, add_mulVec,
    smul_mulVec, one_mulVec, mulVec_sub, sub_dotProduct, add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, dotProduct_comm B P, dotProduct_comm (S *ᵥ B) B, hsym] at h
  unfold energyTerm contraction penalty
  linarith

end SolarMHSVirial.Shear

namespace SolarMHSVirial.Shear

open Matrix

def layerSlack (u v c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![c, -u, 0; -u, c, -v; 0, -v, c]

/-- The layer is allowed to vanish, including at zeros of the poloidal field. -/
theorem layerPsd {u v c : ℝ} (hc : 0 ≤ c) (he : c ^ 2 = u ^ 2 + v ^ 2) :
    (layerSlack u v c).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr ?_) ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  intro w
  simp [layerSlack, dotProduct, mulVec, Fin.sum_univ_three]
  rcases hc.eq_or_lt with hz | h
  · subst c
    have hu : u = 0 := by nlinarith [sq_nonneg v]
    have hv : v = 0 := by nlinarith [sq_nonneg u]
    simp [hu, hv]
  · apply nonneg_of_mul_nonneg_left _ h
    linarith [sq_nonneg (c * w 0 - u * w 1), sq_nonneg (c * w 2 - v * w 1),
      congrArg (fun z => z * (w 1) ^ 2) he]

end SolarMHSVirial.Shear

namespace SolarMHSVirial

open Matrix Real MeasureTheory

theorem frobTrace (T S : Mat3) (hs : S.IsSymm) :
    frob T S = (S * T).trace := by
  simp only [frob, trace, diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm, show S j i = S i j from congrFun (congrFun hs.eq i) j]

/-- Contracting with a horizontal, trace-free test removes the unknown
gas pressure, the isotropic terms in both stresses and vertical gravity. -/
theorem pressureFreeVolume (Q S : Mat3) (P w : Vec3) (p ρ g : ℝ)
    (hs : S.IsSymm) (ht : S.trace = 0) (hz : w 2 = 0) :
    frob (liftedStress Q - maxwellStress P - p • (1 : Mat3)) S +
      ρ * g * (w ⬝ᵥ zhat) = (1 / (4 * π)) * SolarMHSVirial.Shear.contraction P S Q := by
  have hw : w ⬝ᵥ zhat = 0 := by simp [dotProduct, zhat, Fin.sum_univ_three, hz]
  rw [frobTrace _ _ hs, hw]
  simp only [liftedStress, maxwellStress, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul, ht, mul_vecMulVec,
    trace_vecMulVec, dotProduct_comm (S *ᵥ P) P, SolarMHSVirial.Shear.contraction]
  ring

/-- Exact pinning of the horizontal traction recovers the boundary shear. -/
theorem pressureFreeBoundary (Q : Mat3) (P B w : Vec3) (p : ℝ)
    (h0 : Q 0 2 = B 0 * B 2) (h1 : Q 1 2 = B 1 * B 2)
    (hb : P 2 = B 2) (hw : w 2 = 0) :
    w ⬝ᵥ (liftedStress Q - maxwellStress P - p • (1 : Mat3)) *ᵥ zhat =
    1 / (4 * π) * (w ⬝ᵥ (B - P)) * B 2 := by
  simp [dotProduct, mulVec, zhat, Fin.sum_univ_three, liftedStress,
    maxwellStress, vecMulVec_apply, Matrix.one_apply, h0, h1, hb, hw]
  ring

end SolarMHSVirial

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Probability.Independence.CharacteristicFunction

public section

/-!
# Theorem 4: the law of the linear noise, and correlations between the components
-/

namespace SolarMHSVirial

open Matrix Real MeasureTheory Set Filter Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

namespace NoiseLaw

omit [DecidableEq κ] in
/-- The quadratic form of `A C Bᵀ` in the direction `c` is the bilinear form of `C` at `Aᵀ c` and `Bᵀ c`. -/
lemma dotProduct_mul_mul_transpose {α β : Type*} [Fintype α] [Fintype β] (A : Matrix κ α ℝ) (C : Matrix α β ℝ)
    (B : Matrix κ β ℝ) (c : κ → ℝ) : c ⬝ᵥ ((A * C * Bᵀ) *ᵥ c) = (Aᵀ *ᵥ c) ⬝ᵥ (C *ᵥ (Bᵀ *ᵥ c)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

omit [DecidableEq κ] in
/-- The quadratic form of `J diag(s) Jᵀ` is a weighted sum of squares. -/
lemma dotProduct_mul_diagonal_mul_transpose {α : Type*} [Fintype α] [DecidableEq α] (J : Matrix κ α ℝ) (s : α → ℝ)
    (c : κ → ℝ) : c ⬝ᵥ ((J * diagonal s * Jᵀ) *ᵥ c) = ∑ a, s a * (Jᵀ *ᵥ c) a ^ 2 := by
  rw [dotProduct_mul_mul_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun a _ => by ring

omit [DecidableEq κ] in
/-- `J diag(σ²) Jᵀ` is positive semidefinite. -/
lemma posSemidef_mul_diagonal_sq_mul_transpose {α : Type*} [Fintype α] [DecidableEq α] (J : Matrix κ α ℝ) (σ : α → ℝ) :
    (J * diagonal (fun a => σ a ^ 2) * Jᵀ).PosSemidef := by
  have h := (PosSemidef.diagonal (n := α) (R := ℝ) (d := fun a => σ a ^ 2) fun a => sq_nonneg _).mul_mul_conjTranspose_same J
  rwa [conjTranspose_eq_transpose_of_trivial] at h

omit [DecidableEq κ] in
/-- The quadratic form of the covariance `Σ_g`. -/
lemma dotProduct_noiseCov (JH : Matrix κ (ι × Fin 2) ℝ) (Jz : Matrix κ ι ℝ) (σH : ι × Fin 2 → ℝ) (σz : ι → ℝ) (c : κ → ℝ) :
    c ⬝ᵥ (noiseCov JH Jz σH σz *ᵥ c) =
      ∑ a, σH a ^ 2 * (JHᵀ *ᵥ c) a ^ 2 + ∑ j, σz j ^ 2 * (Jzᵀ *ᵥ c) j ^ 2 := by
  rw [noiseCov, add_mulVec, dotProduct_add, dotProduct_mul_diagonal_mul_transpose, dotProduct_mul_diagonal_mul_transpose]

omit [DecidableEq κ] in
/-- The covariance `Σ_g` is positive semidefinite. -/
lemma posSemidef_noiseCov (JH : Matrix κ (ι × Fin 2) ℝ) (Jz : Matrix κ ι ℝ) (σH : ι × Fin 2 → ℝ) (σz : ι → ℝ) :
    (noiseCov JH Jz σH σz).PosSemidef :=
  (posSemidef_mul_diagonal_sq_mul_transpose JH σH).add (posSemidef_mul_diagonal_sq_mul_transpose Jz σz)

omit [DecidableEq κ] in
/-- The characteristic function of a linear image of a vector of independent centred Gaussian variables. -/
lemma charFun_map_mulVec {α : Type*} [Fintype α] (A : Matrix κ α ℝ) {σ : α → ℝ} {X : α → Ω → ℝ}
    (hm : ∀ a, Measurable (X a)) (hi : ProbabilityTheory.iIndepFun X P)
    (hX : ∀ a, P.map (X a) = ProbabilityTheory.gaussianReal 0 (σ a ^ 2).toNNReal) (t : EuclideanSpace ℝ κ) :
    charFun (P.map fun ω => WithLp.toLp 2 (A *ᵥ fun a => X a ω)) t =
      Complex.exp (-((∑ a, σ a ^ 2 * (Aᵀ *ᵥ t.ofLp) a ^ 2 : ℝ) : ℂ) / 2) := by
  have hmv : Measurable fun ω => WithLp.toLp 2 (A *ᵥ fun a => X a ω) := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun k => ?_)
    simp only [mulVec, dotProduct]
    fun_prop
  have hXv : Measurable fun ω => WithLp.toLp 2 (fun a => X a ω) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 hm)
  have h1 : charFun (P.map fun ω => WithLp.toLp 2 (A *ᵥ fun a => X a ω)) t =
      charFun (P.map fun ω => WithLp.toLp 2 (fun a => X a ω)) (WithLp.toLp 2 (Aᵀ *ᵥ t.ofLp)) := by
    rw [charFun_apply, charFun_apply, integral_map hmv.aemeasurable (by fun_prop),
      integral_map hXv.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have h : inner ℝ (WithLp.toLp 2 (A *ᵥ fun a => X a ω)) t =
        inner ℝ (WithLp.toLp 2 fun a => X a ω) (WithLp.toLp 2 (Aᵀ *ᵥ t.ofLp)) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [dotProduct_mulVec, ← mulVec_transpose]
    simp only [h]
  rw [h1, (ProbabilityTheory.iIndepFun_iff_charFun_pi fun a => (hm a).aemeasurable).1 hi]
  simp only [hX, ProbabilityTheory.charFun_gaussianReal]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.coe_toNNReal _ (sq_nonneg _)]
  push_cast
  ring

omit [Fintype κ] [DecidableEq κ] in
/-- The two parts of the linear error as one linear image of the vector of all errors. -/
lemma fromCols_mulVec_sum {α β : Type*} [Fintype α] [Fintype β] (A : Matrix κ α ℝ) (B : Matrix κ β ℝ) (x : α ⊕ β → ℝ) :
    fromCols A B *ᵥ x = A *ᵥ (fun a => x (.inl a)) + B *ᵥ fun b => x (.inr b) := by
  rw [fromCols_mulVec]
  rfl

end NoiseLaw

/-- **Theorem 4 (2)**, the model: for independent Gaussian errors with mean zero of the horizontal and the vertical field in all
pixels, the linear part of the error of `ĝ` is Gaussian with mean zero and the covariance `Σ_g`. -/
theorem linear_noise_law (JH : Matrix κ (ι × Fin 2) ℝ) (Jz : Matrix κ ι ℝ) {σH : ι × Fin 2 → ℝ} {σz : ι → ℝ}
    {ε : (ι × Fin 2) ⊕ ι → Ω → ℝ} (hm : ∀ a, Measurable (ε a)) (hi : ProbabilityTheory.iIndepFun ε P)
    (hH : ∀ a, P.map (ε (.inl a)) = ProbabilityTheory.gaussianReal 0 (σH a ^ 2).toNNReal)
    (hz : ∀ j, P.map (ε (.inr j)) = ProbabilityTheory.gaussianReal 0 (σz j ^ 2).toNNReal) :
    (noiseCov JH Jz σH σz).PosSemidef ∧
      P.map (fun ω => WithLp.toLp 2 (JH *ᵥ (fun a => ε (.inl a) ω) + Jz *ᵥ fun j => ε (.inr j) ω)) =
        ProbabilityTheory.multivariateGaussian 0 (noiseCov JH Jz σH σz) := by
  refine ⟨NoiseLaw.posSemidef_noiseCov JH Jz σH σz, ?_⟩
  have hσ : ∀ a, P.map (ε a) = ProbabilityTheory.gaussianReal 0 (Sum.elim σH σz a ^ 2).toNNReal := by
    rintro (a | j)
    · exact hH a
    · exact hz j
  have h1 : (fun ω => WithLp.toLp 2 (JH *ᵥ (fun a => ε (.inl a) ω) + Jz *ᵥ fun j => ε (.inr j) ω)) =
      fun ω => WithLp.toLp 2 (fromCols JH Jz *ᵥ fun a => ε a ω) := by
    funext ω
    rw [NoiseLaw.fromCols_mulVec_sum]
  rw [h1]
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [NoiseLaw.charFun_map_mulVec _ hm hi hσ,
    ProbabilityTheory.charFun_multivariateGaussian (NoiseLaw.posSemidef_noiseCov JH Jz σH σz), NoiseLaw.dotProduct_noiseCov]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, neg_div, transpose_fromCols, fromRows_mulVec,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- **Theorem 4 (1) (ii)**, a bound for all directions, for positive deviations `σ_H`, `σ_z`: if `M ≥ 0` bounds the operator norm
of the whitened covariance `C_Hz(a, j)/(σ_H(a) σ_z(j))`, then the correlation `ρ_c` of the projected errors satisfies `|ρ_c| ≤ M`
in every direction `c` in which both projected variances are positive. -/
theorem correlation_le_opNorm (JH : Matrix κ (ι × Fin 2) ℝ) (Jz : Matrix κ ι ℝ) {σH : ι × Fin 2 → ℝ} {σz : ι → ℝ}
    (hH : ∀ a, 0 < σH a) (hz : ∀ j, 0 < σz j) (CHz : Matrix (ι × Fin 2) ι ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ (x : ι × Fin 2 → ℝ) (y : ι → ℝ), |∑ a, ∑ j, x a * (CHz a j / (σH a * σz j)) * y j| ≤ M * √(x ⬝ᵥ x) * √(y ⬝ᵥ y))
    (c : κ → ℝ) (hVH : 0 < c ⬝ᵥ ((JH * diagonal (fun a => σH a ^ 2) * JHᵀ) *ᵥ c))
    (hVz : 0 < c ⬝ᵥ ((Jz * diagonal (fun j => σz j ^ 2) * Jzᵀ) *ᵥ c)) :
    |c ⬝ᵥ ((JH * CHz * Jzᵀ) *ᵥ c) / √((c ⬝ᵥ ((JH * diagonal (fun a => σH a ^ 2) * JHᵀ) *ᵥ c)) *
        (c ⬝ᵥ ((Jz * diagonal (fun j => σz j ^ 2) * Jzᵀ) *ᵥ c)))| ≤ M := by
  set x : ι × Fin 2 → ℝ := fun a => σH a * (JHᵀ *ᵥ c) a with hx
  set y : ι → ℝ := fun j => σz j * (Jzᵀ *ᵥ c) j with hy
  have hnum : c ⬝ᵥ ((JH * CHz * Jzᵀ) *ᵥ c) = ∑ a, ∑ j, x a * (CHz a j / (σH a * σz j)) * y j := by
    rw [NoiseLaw.dotProduct_mul_mul_transpose]
    simp only [dotProduct, hx, hy]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (CHz *ᵥ (Jzᵀ *ᵥ c)) a = ∑ j, CHz a j * (Jzᵀ *ᵥ c) j from rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (hH a).ne'
    have := (hz j).ne'
    field_simp
  have hxx : c ⬝ᵥ ((JH * diagonal (fun a => σH a ^ 2) * JHᵀ) *ᵥ c) = x ⬝ᵥ x := by
    rw [NoiseLaw.dotProduct_mul_diagonal_mul_transpose]
    exact Finset.sum_congr rfl fun a _ => by simp only [hx]; ring
  have hyy : c ⬝ᵥ ((Jz * diagonal (fun j => σz j ^ 2) * Jzᵀ) *ᵥ c) = y ⬝ᵥ y := by
    rw [NoiseLaw.dotProduct_mul_diagonal_mul_transpose]
    exact Finset.sum_congr rfl fun a _ => by simp only [hy]; ring
  rw [hxx] at hVH
  rw [hyy] at hVz
  rw [hnum, hxx, hyy, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine div_le_of_le_mul₀ (Real.sqrt_pos.2 (mul_pos hVH hVz)).le hM ?_
  rw [Real.sqrt_mul hVH.le, ← mul_assoc]
  exact h x y

/-- **Theorem 4 (1) (ii)**, bounds for the single components are not enough: there are errors of variance `1` in one pixel, with a
joint covariance matrix that is positive semidefinite, such that each horizontal error has a correlation of at most `1/√2` with
the vertical one, but in some direction the correlation of the projected errors is `1`. An example is `ε_z = (ε_x + ε_y)/√2` with
uncorrelated `ε_x`, `ε_y`. -/
theorem correlation_components_not_enough :
    ∃ (CHz : Matrix (Fin 1 × Fin 2) (Fin 1) ℝ) (JH : Matrix (Fin 1) (Fin 1 × Fin 2) ℝ) (Jz : Matrix (Fin 1) (Fin 1) ℝ)
      (c : Fin 1 → ℝ),
      (∀ a j, |CHz a j| ≤ 1 / √2) ∧ (fromBlocks 1 CHz CHzᵀ 1).PosSemidef ∧
        c ⬝ᵥ ((JH * CHz * Jzᵀ) *ᵥ c) / √((c ⬝ᵥ ((JH * JHᵀ) *ᵥ c)) * (c ⬝ᵥ ((Jz * Jzᵀ) *ᵥ c))) = 1 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : (√2 : ℝ) ≠ 0 := by positivity
  refine ⟨Matrix.of fun _ _ => 1 / √2, Matrix.of fun _ _ => 1, 1, fun _ => 1, fun _ _ => ?_, ?_, ?_⟩
  · rw [of_apply, abs_of_nonneg (by positivity)]
  · refine .of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose, transpose_one, transpose_one,
        transpose_transpose]
    · have hq : star x ⬝ᵥ (fromBlocks 1 (Matrix.of fun _ _ => 1 / √2)
          (Matrix.of fun _ _ => 1 / √2 : Matrix (Fin 1 × Fin 2) (Fin 1) ℝ)ᵀ 1 *ᵥ x) =
          (x (.inr 0) + (x (.inl (0, 0)) + x (.inl (0, 1))) / √2) ^ 2 + (x (.inl (0, 0)) - x (.inl (0, 1))) ^ 2 / 2 := by
        simp only [dotProduct, mulVec, star_trivial, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
          Fin.sum_univ_one, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, one_apply,
          transpose_apply, of_apply]
        rw [add_sq, div_pow, h2]
        simp
        ring
      rw [hq]
      positivity
  · have hn : ((Matrix.of fun _ _ => 1 : Matrix (Fin 1) (Fin 1 × Fin 2) ℝ) *
        (Matrix.of fun _ _ => 1 / √2 : Matrix (Fin 1 × Fin 2) (Fin 1) ℝ)) 0 0 = √2 := by
      simp only [mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, of_apply]
      field_simp
      linarith
    have hd : ((Matrix.of fun _ _ => 1 : Matrix (Fin 1) (Fin 1 × Fin 2) ℝ) *
        (Matrix.of fun _ _ => 1 : Matrix (Fin 1) (Fin 1 × Fin 2) ℝ)ᵀ) 0 0 = 2 := by
      simp only [mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, of_apply, transpose_apply]
      norm_num
    simp only [dotProduct, mulVec, Fin.sum_univ_one, transpose_one, one_apply_eq, hn, hd, mul_one, one_mul]
    exact div_self h0

end SolarMHSVirial

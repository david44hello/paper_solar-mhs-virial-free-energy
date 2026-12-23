-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Proofs.Auxiliary
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The boundary functional under noise: expansion and mean value
-/

@[expose] public section

namespace SolarMHSVirial

open Matrix Real MeasureTheory Filter Topology

/-! ## Theorem 4(1): exact expansion -/

/-- Transpose pairing: `Σⱼ (Mᵀ v)ⱼ eⱼ = Σⱼ vⱼ (M e)ⱼ`. -/
lemma thm4_transpose_pair {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (v e : ι → ℝ) :
    ∑ j, (Mᵀ *ᵥ v) j * e j = ∑ j, v j * (M *ᵥ e) j := by
  have h := Matrix.dotProduct_mulVec v M e
  rw [← Matrix.mulVec_transpose] at h
  simp only [dotProduct] at h
  exact h.symm

/-- The transpose term of Eq. (16), summed over both horizontal components. -/
lemma thm4_transpose_sum {ι : Type*} [Fintype ι] (w : ι → Fin 2 → ℝ)
    (G : Fin 2 → Matrix ι ι ℝ) (Bz ez : ι → ℝ) :
    ∑ j, (∑ k, ((G k)ᵀ *ᵥ (fun i => w i k * Bz i)) j) * ez j =
      ∑ j, ∑ k, w j k * Bz j * (G k *ᵥ ez) j := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [thm4_transpose_pair]
  exact Finset.sum_comm

theorem thm4_expansion_proof {ι : Type*} [Fintype ι] (dA : ℝ) (w : ι → Fin 2 → ℝ)
    (G : Fin 2 → Matrix ι ι ℝ) (BH eH : ι → Fin 2 → ℝ) (Bz ez : ι → ℝ) :
    gHat dA w G (BH + eH) (Bz + ez) - gHat dA w G BH Bz =
      dA / (4 * π) * ∑ j, ∑ k, (w j k * Bz j) * eH j k +
        dA / (4 * π) * ∑ j, ((∑ k, w j k * (BH j k - (G k *ᵥ Bz) j)) -
          ∑ k, ((G k)ᵀ *ᵥ (fun i => w i k * Bz i)) j) * ez j +
        dA / (4 * π) * ∑ j, (∑ k, w j k * (eH j k - (G k *ᵥ ez) j)) * ez j := by
  have hsplit : ∑ j, ((∑ k, w j k * (BH j k - (G k *ᵥ Bz) j)) -
        ∑ k, ((G k)ᵀ *ᵥ (fun i => w i k * Bz i)) j) * ez j =
      ∑ j, (∑ k, w j k * (BH j k - (G k *ᵥ Bz) j)) * ez j -
        ∑ j, ∑ k, w j k * Bz j * (G k *ᵥ ez) j := by
    rw [← thm4_transpose_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => sub_mul _ _ _)
  unfold gHat
  rw [hsplit]
  simp only [Matrix.mulVec_add, Pi.add_apply]
  rw [← mul_sub, ← mul_add, ← mul_add]
  congr 1
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Fin.sum_univ_two]
  ring

/-! ## Theorem 4(1)(i): zero mean of the test field -/

/-- Slice derivative in the second variable. -/
lemma thm4_hasDerivAt_snd (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) (x y : ℝ) :
    HasDerivAt (fun t => ψ (x, t)) (fderiv ℝ ψ (x, y) (0, 1)) y := by
  have h1 : HasDerivAt (fun t : ℝ => (x, t)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  exact ((hψ.differentiable one_ne_zero) (x, y)).hasFDerivAt.comp_hasDerivAt y h1

/-- Slice derivative in the first variable. -/
lemma thm4_hasDerivAt_fst (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) (x y : ℝ) :
    HasDerivAt (fun t => ψ (t, y)) (fderiv ℝ ψ (x, y) (1, 0)) x := by
  have h1 : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
  exact ((hψ.differentiable one_ne_zero) (x, y)).hasFDerivAt.comp_hasDerivAt x h1

/-- A directional derivative of a `C¹` function is continuous. -/
lemma thm4_cont_apply (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) (v : ℝ × ℝ) :
    Continuous (fun p : ℝ × ℝ => fderiv ℝ ψ p v) :=
  (hψ.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const)

theorem thm4_zero_mean_proof (x0 x1 y0 y1 : ℝ) (hx : x0 ≤ x1) (hy : y0 ≤ y1) (ψ : ℝ × ℝ → ℝ)
    (hψ : ContDiff ℝ 1 ψ)
    (hbx : ∀ y ∈ Set.Icc y0 y1, ψ (x0, y) = 0 ∧ ψ (x1, y) = 0)
    (hby : ∀ x ∈ Set.Icc x0 x1, ψ (x, y0) = 0 ∧ ψ (x, y1) = 0) :
    (∫ x in x0..x1, ∫ y in y0..y1, fderiv ℝ ψ (x, y) (0, 1)) = 0 ∧
      (∫ x in x0..x1, ∫ y in y0..y1, fderiv ℝ ψ (x, y) (1, 0)) = 0 := by
  have hcont : ∀ v : ℝ × ℝ, Continuous (fun p : ℝ × ℝ => fderiv ℝ ψ p v) := thm4_cont_apply ψ hψ
  constructor
  · have hin : Set.EqOn (fun x => ∫ y in y0..y1, fderiv ℝ ψ (x, y) (0, 1)) (fun _ => (0 : ℝ))
        (Set.uIcc x0 x1) := by
      intro x hxI
      rw [Set.uIcc_of_le hx] at hxI
      have hc : Continuous (fun y => fderiv ℝ ψ (x, y) (0, 1)) :=
        (hcont (0, 1)).comp (continuous_const.prodMk continuous_id)
      show ∫ y in y0..y1, fderiv ℝ ψ (x, y) (0, 1) = 0
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ => thm4_hasDerivAt_snd ψ hψ x y) (hc.intervalIntegrable _ _),
        (hby x hxI).2, (hby x hxI).1, sub_self]
    rw [intervalIntegral.integral_congr hin]
    simp
  · have hint : IntegrableOn (fun x y => fderiv ℝ ψ (x, y) (1, 0)).uncurry
        (Set.uIoc x0 x1 ×ˢ Set.uIoc y0 y1) := by
      have hc : Continuous (fun x y => fderiv ℝ ψ (x, y) (1, 0)).uncurry := hcont (1, 0)
      exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [intervalIntegral_intervalIntegral_swap hint]
    have hin : Set.EqOn (fun y => ∫ x in x0..x1, fderiv ℝ ψ (x, y) (1, 0)) (fun _ => (0 : ℝ))
        (Set.uIcc y0 y1) := by
      intro y hyI
      rw [Set.uIcc_of_le hy] at hyI
      have hc : Continuous (fun x => fderiv ℝ ψ (x, y) (1, 0)) :=
        (hcont (1, 0)).comp (continuous_id.prodMk continuous_const)
      show ∫ x in x0..x1, fderiv ℝ ψ (x, y) (1, 0) = 0
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => thm4_hasDerivAt_fst ψ hψ x y) (hc.intervalIntegrable _ _),
        (hbx y hyI).2, (hbx y hyI).1, sub_self]
    rw [intervalIntegral.integral_congr hin]
    simp

end SolarMHSVirial

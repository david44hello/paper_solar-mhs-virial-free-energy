-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Theorem 4: the discrete boundary observable under noise

Proofs of the Theorem 4 rows: the exact noise expansion of `gHat`, the zero mean of the
horizontal test field, the cross-covariance bound, the chi-square guard and the printed numbers.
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

/-! ## Theorem 4(1)(ii): cross-covariance bound -/

theorem thm4_cross_cov_proof {ι : Type*} [Fintype ι] (a b σH σz ρj : ι → ℝ) (ρ : ℝ)
    (hρ : ∀ j, |ρj j| ≤ ρ) (hVH : 0 < ∑ j, (a j * σH j) ^ 2) :
    |2 * ∑ j, a j * ρj j * σH j * σz j * b j| / (∑ j, (a j * σH j) ^ 2 + ∑ j, (b j * σz j) ^ 2) ≤
      2 * ρ * Real.sqrt ((∑ j, (b j * σz j) ^ 2) / ∑ j, (a j * σH j) ^ 2) /
        (1 + (∑ j, (b j * σz j) ^ 2) / ∑ j, (a j * σH j) ^ 2) := by
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hVH
  obtain ⟨j0⟩ := hne
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans (hρ j0)
  set VH := ∑ j, (a j * σH j) ^ 2 with hVHdef
  set Vz := ∑ j, (b j * σz j) ^ 2 with hVzdef
  have hVz : 0 ≤ Vz := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  set S := ∑ j, |a j * σH j| * |b j * σz j| with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hCS : S ^ 2 ≤ VH * Vz := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |a j * σH j|)
      (fun j => |b j * σz j|)
    simpa only [sq_abs] using h
  have hT : |2 * ∑ j, a j * ρj j * σH j * σz j * b j| ≤ 2 * ρ * S := by
    rw [abs_mul, abs_two, mul_assoc]
    gcongr
    calc |∑ j, a j * ρj j * σH j * σz j * b j|
        ≤ ∑ j, |a j * ρj j * σH j * σz j * b j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |ρj j| * (|a j * σH j| * |b j * σz j|) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [show a j * ρj j * σH j * σz j * b j = ρj j * ((a j * σH j) * (b j * σz j)) by ring,
            abs_mul, abs_mul]
      _ ≤ ∑ j, ρ * (|a j * σH j| * |b j * σz j|) := by
          gcongr with j
          exact hρ j
      _ = ρ * S := by rw [Finset.mul_sum]
  have hq0 : 0 ≤ Vz / VH := div_nonneg hVz hVH.le
  have hSq : S ≤ Real.sqrt (Vz / VH) * VH := by
    have h1 : Real.sqrt (Vz / VH) * VH = Real.sqrt (VH * Vz) := by
      rw [show VH * Vz = (Vz / VH) * VH ^ 2 by field_simp, Real.sqrt_mul hq0,
        Real.sqrt_sq hVH.le]
    rw [h1]
    exact Real.le_sqrt_of_sq_le hCS
  have hden : 0 < VH + Vz := by linarith
  have hden' : 0 < 1 + Vz / VH := by linarith
  have hR : 2 * ρ * Real.sqrt (Vz / VH) / (1 + Vz / VH) =
      2 * ρ * (Real.sqrt (Vz / VH) * VH) / (VH + Vz) := by
    rw [div_eq_div_iff hden'.ne' hden.ne']
    field_simp
  rw [hR]
  apply div_le_div_of_nonneg_right _ hden.le
  calc _ ≤ 2 * ρ * S := hT
    _ ≤ 2 * ρ * (Real.sqrt (Vz / VH) * VH) := by gcongr

/-! ## Theorem 4(2): the chi-square guard -/

theorem thm4_guard_proof {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (r K : ℕ) (hrK : r ≤ K)
    (hLM : ∀ x : ℝ, 0 < x →
      P {ω | (r : ℝ) + 2 * Real.sqrt (r * x) + 2 * x ≤ X ω ^ 2} ≤ ENNReal.ofReal (Real.exp (-x)))
    (z : ℝ) (hz : 0 ≤ z) :
    P {ω | Real.sqrt K + z ≤ X ω} ≤ ENNReal.ofReal (Real.exp (-z ^ 2 / 2)) := by
  rcases hz.lt_or_eq with hzpos | hz0
  · have hx : 0 < z ^ 2 / 2 := by positivity
    have hsub : {ω | Real.sqrt K + z ≤ X ω} ⊆
        {ω | (r : ℝ) + 2 * Real.sqrt (r * (z ^ 2 / 2)) + 2 * (z ^ 2 / 2) ≤ X ω ^ 2} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      have hsK : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK0
      have hsK0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg _
      have hrK' : (r : ℝ) ≤ K := by exact_mod_cast hrK
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have h1 : Real.sqrt (r * (z ^ 2 / 2)) ≤ z * Real.sqrt K := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, hsK]
        nlinarith [sq_nonneg z]
      have h2 : (Real.sqrt K + z) ^ 2 ≤ X ω ^ 2 := pow_le_pow_left₀ (by positivity) hω 2
      nlinarith
    calc P {ω | Real.sqrt K + z ≤ X ω}
        ≤ P {ω | (r : ℝ) + 2 * Real.sqrt (r * (z ^ 2 / 2)) + 2 * (z ^ 2 / 2) ≤ X ω ^ 2} :=
          measure_mono hsub
      _ ≤ ENNReal.ofReal (Real.exp (-(z ^ 2 / 2))) := hLM _ hx
      _ = ENNReal.ofReal (Real.exp (-z ^ 2 / 2)) := by rw [neg_div]
  · subst hz0
    have h1 : Real.exp (-(0 : ℝ) ^ 2 / 2) = 1 := by norm_num
    rw [h1, ENNReal.ofReal_one]
    exact prob_le_one

/-! ## Theorem 4: printed numbers -/

/-- `e^{−25/2}` squared times `e^{25}` is `1`. -/
lemma thm4_exp_sq_mul :
    Real.exp (-(5 : ℝ) ^ 2 / 2) ^ 2 * Real.exp 1 ^ 25 = 1 := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  norm_num

theorem thm4_numerics_proof :
    (0.00516 : ℝ) < 1.00258 ^ 2 - 1 ∧ (1.00258 : ℝ) ^ 2 - 1 < 0.00517 ∧
      (0.115 : ℝ) < 2 * 0.833 * Real.sqrt (1.00258 ^ 2 - 1) / (1 + (1.00258 ^ 2 - 1)) ∧
      2 * 0.833 * Real.sqrt (1.00258 ^ 2 - 1) / (1 + (1.00258 ^ 2 - 1)) < (0.125 : ℝ) ∧
      (3.65e-6 : ℝ) < Real.exp (-(5 : ℝ) ^ 2 / 2) ∧ Real.exp (-(5 : ℝ) ^ 2 / 2) < 3.75e-6 ∧
      (2.925 : ℝ) < Real.sqrt 48 - 4 ∧ Real.sqrt 48 - 4 < 2.935 := by
  have hs1 : (0.0718 : ℝ) < Real.sqrt (1.00258 ^ 2 - 1) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : Real.sqrt (1.00258 ^ 2 - 1) < (0.072 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < 1 + (1.00258 ^ 2 - 1) := by norm_num
  generalize Real.sqrt (1.00258 ^ 2 - 1) = s at hs1 hs2 ⊢
  have ht : 0 < Real.exp (-(5 : ℝ) ^ 2 / 2) := Real.exp_pos _
  have hE := thm4_exp_sq_mul
  have hlo : (2.7182818283 : ℝ) ^ 25 < Real.exp 1 ^ 25 :=
    pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
  have hhi : Real.exp 1 ^ 25 < (2.7182818286 : ℝ) ^ 25 :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (by positivity) (by norm_num)
  generalize Real.exp (-(5 : ℝ) ^ 2 / 2) = t at ht hE ⊢
  generalize Real.exp 1 ^ 25 = F at hE hlo hhi
  have hF : 0 < F := lt_trans (by norm_num) hlo
  have ht2 : t ^ 2 = 1 / F := by rw [eq_div_iff hF.ne']; exact hE
  have h48a : (6.925 : ℝ) < Real.sqrt 48 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h48b : Real.sqrt 48 < (6.935 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, by linarith, by linarith⟩
  · rw [lt_div_iff₀ hpos]
    norm_num at hs1 ⊢
    linarith
  · rw [div_lt_iff₀ hpos]
    norm_num at hs2 ⊢
    linarith
  · refine lt_of_pow_lt_pow_left₀ 2 ht.le ?_
    rw [ht2, lt_div_iff₀ hF]
    calc (3.65e-6 : ℝ) ^ 2 * F < (3.65e-6 : ℝ) ^ 2 * (2.7182818286 : ℝ) ^ 25 := by gcongr
      _ ≤ 1 := by norm_num
  · refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [ht2, div_lt_iff₀ hF]
    calc (1 : ℝ) ≤ (3.75e-6 : ℝ) ^ 2 * (2.7182818283 : ℝ) ^ 25 := by norm_num
      _ < (3.75e-6 : ℝ) ^ 2 * F := by gcongr

end SolarMHSVirial

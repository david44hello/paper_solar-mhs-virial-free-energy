-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Proofs.Auxiliary
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FinCases

/-!
# Scalar inequalities behind the bounds (8) and (9)
-/

@[expose] public section
noncomputable section

namespace SolarMHSVirial.Shear

/-- Nonnegative quadratic root from the horizontal shear estimate. -/
theorem shearRoot {a b u : ℝ} (_ha : 0 ≤ a) (hb : 0 < b) (hu : 0 ≤ u) :
    let x := (Real.sqrt (a ^ 2 + 4 * b * u) - a) / (2 * b)
    0 ≤ x ∧ b * x ^ 2 + a * x = u ∧ (0 < u → 0 < x) := by
  intro x
  have hs := Real.sq_sqrt (show 0 ≤ a ^ 2 + 4 * b * u by positivity)
  have hx : 0 ≤ x := by
    apply div_nonneg _ (by positivity)
    exact sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by nlinarith))
  have he : b * x ^ 2 + a * x = u := by
    unfold x
    generalize Real.sqrt (a ^ 2 + 4 * b * u) = s at hs ⊢
    field_simp
    nlinarith
  refine ⟨hx, he, fun h => lt_of_le_of_ne hx ?_⟩
  intro hz
  rw [← hz] at he
  linarith

/-- Invert the estimate after Cauchy–Schwarz, including a zero measurement. -/
theorem shearQuadratic {a b u E : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hE : 0 ≤ E)
    (h : |u| ≤ a * Real.sqrt E + b * E) :
    ((Real.sqrt (a ^ 2 + 4 * b * |u|) - a) / (2 * b)) ^ 2 ≤ E ∧
    (u ≠ 0 → 0 < ((Real.sqrt (a ^ 2 + 4 * b * |u|) - a) / (2 * b)) ^ 2) := by
  let x := (Real.sqrt (a ^ 2 + 4 * b * |u|) - a) / (2 * b)
  obtain ⟨hx, he, hp⟩ := shearRoot ha hb (abs_nonneg u)
  refine ⟨?_, fun hu => pow_pos (hp (abs_pos.mpr hu)) 2⟩
  change x ^ 2 ≤ E
  change b * x ^ 2 + a * x = |u| at he
  by_contra! hlt
  have hxE : Real.sqrt E < x := (Real.sqrt_lt' (by
    by_contra! hneg
    have hz : x = 0 := le_antisymm hneg hx
    simp [hz] at hlt
    exact hE.not_gt hlt)).mpr hlt
  linarith [mul_lt_mul_of_pos_left hlt hb, mul_le_mul_of_nonneg_left hxE.le ha]

/-- Sharp lower envelope of the two energy components for the arcade estimate. -/
theorem arcadeEnvelope {P T p W : ℝ} (hp : 0 ≤ p) (hP : p ≤ P) (hT : 0 ≤ T)
    (hw : 0 ≤ W) (h : W ≤ 2 * Real.sqrt (T * P)) :
    (W ≤ 2 * p → W ^ 2 / (4 * p) ≤ T + P - p) ∧
    (2 * p ≤ W → W - p ≤ T + P - p) := by
  have hP0 := hp.trans hP
  have hs := Real.sq_sqrt (mul_nonneg hT hP0)
  have hsq : W ^ 2 ≤ 4 * T * P := by
    nlinarith [sq_le_sq₀ hw (show 0 ≤ 2 * Real.sqrt (T * P) by positivity) |>.mpr h]
  constructor
  · intro hlow
    rcases hp.eq_or_lt with hz | hp'
    · rw [← hz]
      simp
      linarith
    apply (div_le_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_left _ (hp'.trans_le hP)
    have hb : 0 ≤ 4 * p * P - W ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hlow) (show 0 ≤ 2 * p + W by positivity),
        mul_le_mul_of_nonneg_left hP hp]
    linarith [mul_le_mul_of_nonneg_left hsq hp, mul_nonneg (sub_nonneg.mpr hP) hb]
  · intro _
    have ham : W ≤ T + P := by nlinarith [sq_nonneg (T - P)]
    linarith

/-- Any upper bound for scaled Schur certificates also bounds the closed form.
In the zero-linear-coefficient case the optimum may be approached only at the
open endpoint. We use a strict intermediate value if the upper bound is too small. -/
theorem scaledSchurDominates {a b u x U : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hx : 0 ≤ x) (he : b * x ^ 2 + a * x = u)
    (hub : ∀ t : ℝ, 0 ≤ t → t * b < 1 →
      t * u - t ^ 2 * a ^ 2 / (4 * (1 - t * b)) ≤ U) :
    x ^ 2 ≤ U := by
  have hU : 0 ≤ U := by simpa using hub 0 le_rfl (by simp)
  rcases ha.eq_or_lt with hz | hap
  · subst a
    simp only [zero_mul, add_zero] at he
    by_contra! hstrict
    have hu : 0 < u := he ▸ mul_pos hb (hU.trans_lt hstrict)
    let t := (U + x ^ 2) / (2 * u)
    have ht : t * b < 1 := by
      unfold t
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      linarith [mul_lt_mul_of_pos_left hstrict hb]
    have h := hub t (by unfold t; positivity) ht
    have htu : t * u = (U + x ^ 2) / 2 := by unfold t; field_simp
    rw [htu] at h
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, sub_zero] at h
    linarith
  · let d := a + 2 * b * x
    let t := 2 * x / d
    have hd : 0 < d := by unfold d; positivity
    have hta : 1 - t * b = a / d := by
      unfold t
      field_simp
      unfold d
      ring
    have ht : t * b < 1 := sub_pos.mp (hta.symm ▸ div_pos hap hd : 0 < 1 - t * b)
    have h := hub t (by unfold t; positivity) ht
    rw [hta, ← he] at h
    refine le_trans (le_of_eq ?_) h
    unfold t
    field_simp
    unfold d
    ring

end SolarMHSVirial.Shear

namespace SolarMHSVirial
open Real Matrix MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Integrated Cauchy–Schwarz for the ordinary Euclidean product. -/
theorem integralDotSquare (u v : Ω → Vec3)
    (hu : Integrable (fun x => u x ⬝ᵥ u x) μ)
    (hv : Integrable (fun x => v x ⬝ᵥ v x) μ)
    (huv : Integrable (fun x => u x ⬝ᵥ v x) μ) :
    (∫ x, u x ⬝ᵥ v x ∂μ) ^ 2 ≤ (∫ x, u x ⬝ᵥ u x ∂μ) * (∫ x, v x ⬝ᵥ v x ∂μ) := by
  have h (t : ℝ) : 0 ≤ (∫ x, u x ⬝ᵥ u x ∂μ) * (t * t) +
      (2 * ∫ x, u x ⬝ᵥ v x ∂μ) * t + ∫ x, v x ⬝ᵥ v x ∂μ := by
    have hi : Integrable (fun x => (t*t) * (u x ⬝ᵥ u x) + (2*t) * (u x ⬝ᵥ v x)) μ :=
      (hu.const_mul _).add (huv.const_mul _)
    have hn : 0 ≤ ∫ x, (t*t) * (u x ⬝ᵥ u x) + (2*t) * (u x ⬝ᵥ v x) + v x ⬝ᵥ v x ∂μ := by
      apply integral_nonneg
      intro x
      simp only [Pi.zero_apply]
      have hsq : 0 ≤ (t • u x + v x) ⬝ᵥ (t • u x + v x) :=
        Finset.sum_nonneg fun i _ => mul_self_nonneg ((t • u x + v x) i)
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, dotProduct_comm (v x) (u x)] at hsq
      linarith
    rw [integral_add hi hv, integral_add (hu.const_mul (t*t)) (huv.const_mul (2*t)),
      integral_const_mul, integral_const_mul] at hn
    linarith
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith

/-- The pressure-free identity controls the mixed and quadratic terms
with the CGS constants of the closed form. -/
theorem weakEstimate (b q : Ω → Vec3) (r : Ω → ℝ) (N I : ℝ)
    (hb : Integrable (fun x => b x ⬝ᵥ b x) μ)
    (hq : Integrable (fun x => q x ⬝ᵥ q x) μ)
    (hbq : Integrable (fun x => b x ⬝ᵥ q x) μ)
    (hr : Integrable r μ)
    (hn : ∀ᵐ x ∂μ, |r x| ≤ N * (b x ⬝ᵥ b x))
    (hi : I = -(∫ x, 2 * (b x ⬝ᵥ q x) + r x ∂μ) / (4 * π)) :
    |I| ≤ Real.sqrt (2 / π * ∫ x, q x ⬝ᵥ q x ∂μ) * Real.sqrt (energy μ b) +
      2 * N * energy μ b := by
  have hu : 0 ≤ ∫ x, q x ⬝ᵥ q x ∂μ :=
    integral_nonneg fun x => Finset.sum_nonneg fun i _ => mul_self_nonneg (q x i)
  have he : 0 ≤ ∫ x, b x ⬝ᵥ b x ∂μ :=
    integral_nonneg fun x => Finset.sum_nonneg fun i _ => mul_self_nonneg (b x i)
  have hmix : |∫ x, b x ⬝ᵥ q x ∂μ| / (2 * π) ≤
      Real.sqrt (2 / π * ∫ x, q x ⬝ᵥ q x ∂μ) * Real.sqrt (energy μ b) := by
    unfold energy
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, sq_abs]
    have := Real.pi_pos
    field_simp
    linarith [integralDotSquare b q hb hq hbq]
  have hquad := (abs_integral_le_integral_abs (μ := μ) (f := r)).trans
    (integral_mono_ae hr.abs (hb.const_mul N) hn)
  rw [integral_const_mul] at hquad
  rw [hi, integral_add (hbq.const_mul 2) hr, integral_const_mul, abs_div, abs_neg,
    abs_of_pos (show 0 < 4 * π by positivity)]
  refine (div_le_div_of_nonneg_right (abs_add_le _ _) (by positivity)).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), add_div]
  apply add_le_add
  · refine le_trans (le_of_eq ?_) hmix
    ring
  · refine (div_le_div_of_nonneg_right hquad (by positivity)).trans_eq ?_
    unfold energy
    ring

end SolarMHSVirial

namespace SolarMHSVirial
open Matrix Real MeasureTheory Filter Topology

theorem memLpDot {α : Type*} [MeasurableSpace α] {μ : Measure α} {u v : α → Vec3}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) : Integrable (fun x => u x ⬝ᵥ v x) μ := by
  apply integrable_finsetSum
  intro i _
  let L : Vec3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact (hu.continuousLinearMap_comp L).integrable_mul (hv.continuousLinearMap_comp L)

theorem dotSelfNN (v : Vec3) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem thm2A_closed_form_proof {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (bt Bp : α → Vec3) (S : α → Mat3) (s : ℝ) (hs : 0 ≤ s)
    (hbt : MemLp bt 2 μ) (hSBp : MemLp (fun x => S x *ᵥ Bp x) 2 μ)
    (hSm : AEStronglyMeasurable S μ)
    (hSb : ∀ x v, |v ⬝ᵥ (S x *ᵥ v)| ≤ s * (v ⬝ᵥ v)) (I : ℝ)
    (hI : I = -∫ x, ((1 / (2 * π)) * (bt x ⬝ᵥ (S x *ᵥ Bp x)) +
      (1 / (4 * π)) * (bt x ⬝ᵥ (S x *ᵥ bt x))) ∂μ) :
    closedFormLB (Real.sqrt ((2 / π) * ∫ x, (S x *ᵥ Bp x) ⬝ᵥ (S x *ᵥ Bp x) ∂μ)) (2 * s) I ≤
        energy μ bt ∧
      (0 < s → I ≠ 0 →
        0 < closedFormLB (Real.sqrt ((2 / π) * ∫ x, (S x *ᵥ Bp x) ⬝ᵥ (S x *ᵥ Bp x) ∂μ))
          (2 * s) I) := by
  have he : 0 ≤ energy μ bt := mul_nonneg (by positivity)
    (integral_nonneg fun x => dotSelfNN (bt x))
  rcases hs.eq_or_lt with hz | hs'
  · subst s
    simpa [closedFormLB] using he
  let q := fun x => S x *ᵥ Bp x
  let r := fun x => bt x ⬝ᵥ S x *ᵥ bt x
  have hb := memLpDot hbt hbt
  have hq := memLpDot hSBp hSBp
  have hbq := memLpDot hbt hSBp
  have hm : AEStronglyMeasurable r μ := by
    have hc : Continuous (fun p : Vec3 × Mat3 => p.1 ⬝ᵥ p.2 *ᵥ p.1) :=
      continuous_fst.dotProduct (continuous_snd.matrix_mulVec continuous_fst)
    exact hc.comp_aestronglyMeasurable (hbt.aestronglyMeasurable.prodMk hSm)
  have hr : Integrable r μ := (hb.const_mul s).mono' hm
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hSb x (bt x))
  have hid : I = -(∫ x, 2 * (bt x ⬝ᵥ q x) + r x ∂μ) / (4 * π) := by
    rw [hI, integral_add (hbq.const_mul _) (hr.const_mul _),
      integral_add (hbq.const_mul _) hr, integral_const_mul, integral_const_mul, integral_const_mul]
    dsimp only [q, r]
    ring
  have h := weakEstimate bt q r s I hb hq hbq hr (ae_of_all _ fun x => hSb x (bt x)) hid
  obtain ⟨hle, hpos⟩ := SolarMHSVirial.Shear.shearQuadratic (Real.sqrt_nonneg _) (by positivity) he h
  exact ⟨hle, fun _ => hpos⟩

theorem thm2A_arcade_cs_proof {α : Type*} [MeasurableSpace α] (μ : Measure α) (By : α → ℝ)
    (Bpol : α → Vec3) (hBy : MemLp By 2 μ) (hBpol : MemLp Bpol 2 μ) :
    (1 / (4 * π)) * ∫ x, |By x| * eucl (Bpol x) ∂μ ≤
      2 * Real.sqrt (((1 / (8 * π)) * ∫ x, By x ^ 2 ∂μ) * energy μ Bpol) := by
  let f := fun x => |By x|
  let g := fun x => eucl (Bpol x)
  have hg : MemLp g 2 μ := by
    have hm : AEStronglyMeasurable g μ :=
      (continuous_id.dotProduct continuous_id).sqrt.comp_aestronglyMeasurable
        hBpol.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hm]
    simpa only [g, eucl, Real.sq_sqrt (dotSelfNN _)] using memLpDot hBpol hBpol
  have hf : MemLp f 2 μ := hBy.norm
  let u := fun x => (![f x, 0, 0] : Vec3)
  let v := fun x => (![g x, 0, 0] : Vec3)
  have hu : Integrable (fun x => u x ⬝ᵥ u x) μ := by
    simpa [u, dotProduct, Fin.sum_univ_three, pow_two] using hf.integrable_sq
  have hv : Integrable (fun x => v x ⬝ᵥ v x) μ := by
    simpa [v, dotProduct, Fin.sum_univ_three, pow_two] using hg.integrable_sq
  have huv : Integrable (fun x => u x ⬝ᵥ v x) μ := by
    simpa [u, v, dotProduct, Fin.sum_univ_three] using (show Integrable (fun x => f x * g x) μ from hf.integrable_mul hg)
  have hc := integralDotSquare u v hu hv huv
  have h1 (x : α) : u x ⬝ᵥ u x = By x ^ 2 := by
    simp [u, f, dotProduct, Fin.sum_univ_three, ← sq]
  have h2 (x : α) : v x ⬝ᵥ v x = Bpol x ⬝ᵥ Bpol x := by
    calc
      _ = g x * g x := by simp [v, dotProduct, Fin.sum_univ_three]
      _ = _ := Real.mul_self_sqrt (dotSelfNN (Bpol x))
  have h3 (x : α) : u x ⬝ᵥ v x = |By x| * eucl (Bpol x) := by
    simp [u, v, f, g, dotProduct, Fin.sum_univ_three]
  simp_rw [h1, h2, h3] at hc
  rw [mul_comm (2 : ℝ), ← div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply Real.le_sqrt_of_sq_le
  unfold energy
  have := Real.pi_pos
  field_simp
  linarith

end SolarMHSVirial

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs.Basic
public import SolarMHSVirial.Proofs.ShearScalar
public import SolarMHSVirial.Proofs.ShearMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

namespace SolarMHSVirial.Shear

open Matrix MeasureTheory
open scoped Real

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Rescaling a strain controls both the smallest eigenvalue and the
matrix-fractional penalty, with the correct power of the scale. -/
theorem scaleEstimate (P : n → ℝ) {S : Matrix n n ℝ} (hs : S.IsSymm)
    {b t : ℝ} (hn : ∀ y : n → ℝ, -b * (y ⬝ᵥ y) ≤ 2 * (y ⬝ᵥ S *ᵥ y))
    (ht : 0 ≤ t) (htb : t * b < 1) :
    (1 + (2 : ℝ) • (t • S)).PosDef ∧
    penalty P (t • S) ≤ (t ^ 2 / (1 - t * b)) * ((S *ᵥ P) ⬝ᵥ (S *ᵥ P)) := by
  let A := 1 + (2 : ℝ) • (t • S)
  have hd := sub_pos.mpr htb
  have hf : ∀ y : n → ℝ, (1 - t * b) * (y ⬝ᵥ y) ≤ y ⬝ᵥ A *ᵥ y := by
    intro y
    simp only [A, add_mulVec, one_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hn y) ht]
  have ha : A.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_one.add
      (((isHermitian_iff_isSymm.mpr hs).smul (show IsSelfAdjoint t by simp [IsSelfAdjoint])).smul (show IsSelfAdjoint (2 : ℝ) by simp [IsSelfAdjoint]))) ?_
    intro y hy
    have hyy : 0 < y ⬝ᵥ y := by
      simpa using (PosDef.one (n := n) (R := ℝ)).dotProduct_mulVec_pos hy
    simpa only [star_trivial] using (mul_pos hd hyy).trans_le (hf y)
  refine ⟨ha, (schurPenalty ha ((t • S) *ᵥ P) hd hf).trans_eq ?_⟩
  rw [smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Integrating the spectral estimate produces every admissible ray bound.
The observable has been oriented to be nonnegative. -/
theorem rayDominates (P : Ω → n → ℝ) (S : Ω → Matrix n n ℝ)
    {a b u U : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hu : 0 ≤ u)
    (hs : ∀ r, (S r).IsSymm)
    (hn : ∀ r, ∀ y : n → ℝ, -b * (y ⬝ᵥ y) ≤ 2 * (y ⬝ᵥ S r *ᵥ y))
    (hc : Integrable (fun r => (S r *ᵥ P r) ⬝ᵥ (S r *ᵥ P r)) μ)
    (he : a ^ 2 = 2 / π * ∫ r, (S r *ᵥ P r) ⬝ᵥ (S r *ᵥ P r) ∂μ)
    (hi : ∀ t : ℝ, 0 ≤ t → t * b < 1 → Integrable (fun r => penalty (P r) (t • S r)) μ)
    (hub : ∀ t : ℝ, 0 ≤ t → t * b < 1 → (∀ r, (1 + (2 : ℝ) • (t • S r)).PosDef) →
      t * u - (∫ r, penalty (P r) (t • S r) ∂μ) / (2 * π) ≤ U) :
    ((Real.sqrt (a ^ 2 + 4 * b * u) - a) / (2 * b)) ^ 2 ≤ U := by
  obtain ⟨hx, hxe, _⟩ := shearRoot ha hb hu
  refine scaledSchurDominates ha hb hx hxe ?_
  intro t ht htb
  have hh := fun r => scaleEstimate (P r) (hs r) (hn r) ht htb
  refine le_trans (sub_le_sub_left ?_ _) (hub t ht htb fun r => (hh r).1)
  have hm := integral_mono (hi t ht htb) (hc.const_mul (t ^ 2 / (1 - t * b))) (fun r => (hh r).2)
  rw [integral_const_mul] at hm
  apply (div_le_div_of_nonneg_right hm (show 0 ≤ 2 * π by positivity)).trans_eq
  rw [he]
  have := sub_pos.mpr htb
  field_simp
  ring

end SolarMHSVirial.Shear

namespace SolarMHSVirial
open Matrix Real MeasureTheory Filter Topology

theorem penaltyMeasurable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : α → Mat3} {P : α → Vec3} (hs : AEStronglyMeasurable S μ)
    (hq : AEStronglyMeasurable (fun x => S x *ᵥ P x) μ) (t : ℝ) :
    AEStronglyMeasurable (fun x => SolarMHSVirial.Shear.penalty (P x) (t • S x)) μ := by
  let A := fun x => (1 : Mat3) + (2 : ℝ) • (t • S x)
  have hm : AEStronglyMeasurable A μ := by
    have hc : Continuous (fun M : Mat3 => 1 + (2 : ℝ) • (t • M)) := by fun_prop
    exact hc.comp_aestronglyMeasurable hs
  have hinv : AEStronglyMeasurable (fun x => (A x)⁻¹) μ := by
    have hd : AEStronglyMeasurable (fun x => (A x).det) μ :=
      continuous_id.matrix_det.comp_aestronglyMeasurable hm
    have ha : AEStronglyMeasurable (fun x => (A x).adjugate) μ :=
      continuous_id.matrix_adjugate.comp_aestronglyMeasurable hm
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact hd.aemeasurable.inv.aestronglyMeasurable.smul ha
  have hc : Continuous (fun z : Vec3 × Mat3 => z.1 ⬝ᵥ z.2 *ᵥ z.1) :=
    continuous_fst.dotProduct (continuous_snd.matrix_mulVec continuous_fst)
  simp only [SolarMHSVirial.Shear.penalty, smul_mulVec]
  exact hc.comp_aestronglyMeasurable ((hq.const_smul t).prodMk hinv)

/-- Choose either sign of the test. The selected scaled penalty is integrable,
including in the limiting case of a vanishing linear coefficient. -/
theorem thm3_J_ge_closedForm_proof {α : Type*} [MeasurableSpace α] (μ : Measure α) (Bp : α → Vec3)
    (S : α → Mat3) (hS : ∀ x, (S x).IsSymm) (hSm : AEStronglyMeasurable S μ) (s : ℝ)
    (hs0 : 0 ≤ s) (hs : ∀ x v, |v ⬝ᵥ (S x *ᵥ v)| ≤ s * (v ⬝ᵥ v))
    (hSBp : MemLp (fun x => S x *ᵥ Bp x) 2 μ) (I ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, (∀ x, (1 + (2 : ℝ) • (t • S x)).PosDef) ∧
      Integrable (fun x => ((t • S x) *ᵥ Bp x) ⬝ᵥ
          ((1 + (2 : ℝ) • (t • S x))⁻¹ *ᵥ ((t • S x) *ᵥ Bp x))) μ ∧
      closedFormLB (Real.sqrt ((2 / π) * ∫ x, (S x *ᵥ Bp x) ⬝ᵥ (S x *ᵥ Bp x) ∂μ)) (2 * s) I - ε <
        t * I - (1 / (2 * π)) * ∫ x, ((t • S x) *ᵥ Bp x) ⬝ᵥ
          ((1 + (2 : ℝ) • (t • S x))⁻¹ *ᵥ ((t • S x) *ᵥ Bp x)) ∂μ := by
  have hq := hSBp.aestronglyMeasurable
  have hSBp := memLpDot hSBp hSBp
  let a := Real.sqrt (2 / π * ∫ x, (S x *ᵥ Bp x) ⬝ᵥ (S x *ᵥ Bp x) ∂μ)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have he : a ^ 2 = 2 / π * ∫ x, (S x *ᵥ Bp x) ⬝ᵥ (S x *ᵥ Bp x) ∂μ :=
    Real.sq_sqrt (mul_nonneg (by positivity) (integral_nonneg fun x => dotSelfNN _))
  rcases hs0.eq_or_lt with hz | hpos
  · subst s
    refine ⟨0, fun x => by simpa using (PosDef.one (n := Fin 3) (R := ℝ)), ?_, ?_⟩
    · simp
    · simpa [closedFormLB] using hε
  obtain ⟨e, he1, hei⟩ : ∃ e : ℝ, |e| = 1 ∧ e * I = |I| := by
    rcases le_total 0 I with h | h
    · exact ⟨1, by simp, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, by simp, by rw [neg_one_mul, abs_of_nonpos h]⟩
  let D := fun x => e • S x
  have hd (x) : (D x).IsSymm := by simp only [D, IsSymm, transpose_smul, (hS x).eq]
  have hdn (x) (v : Vec3) : -(2 * s) * (v ⬝ᵥ v) ≤ 2 * (v ⬝ᵥ D x *ᵥ v) := by
    have h : |v ⬝ᵥ D x *ᵥ v| ≤ s * (v ⬝ᵥ v) := by
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul, he1, one_mul]
      exact hs x v
    linarith [(abs_le.mp h).1]
  have he2 : e * e = 1 := by rw [← sq, ← sq_abs, he1, one_pow]
  have hdq : (fun x => (D x *ᵥ Bp x) ⬝ᵥ (D x *ᵥ Bp x)) =
      (fun x => (S x *ᵥ Bp x) ⬝ᵥ (S x *ᵥ Bp x)) := by
    funext x
    simp only [D, smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      ← mul_assoc, he2, one_mul]
  have hdi : Integrable (fun x => (D x *ᵥ Bp x) ⬝ᵥ (D x *ᵥ Bp x)) μ := hdq.symm ▸ hSBp
  have hdem : AEStronglyMeasurable (fun x => D x *ᵥ Bp x) μ := by
    simp only [D, smul_mulVec]
    exact hq.const_smul e
  have hp (t : ℝ) (ht : 0 ≤ t) (hts : t * (2 * s) < 1) :
      Integrable (fun x => SolarMHSVirial.Shear.penalty (Bp x) (t • D x)) μ := by
    have hm := penaltyMeasurable (S := D) (hSm.const_smul e) hdem t
    apply (hdi.const_mul (t ^ 2 / (1 - t * (2 * s)))).mono' hm
    filter_upwards with x
    obtain ⟨hposA, hle⟩ := SolarMHSVirial.Shear.scaleEstimate (Bp x) (hd x) (hdn x) ht hts
    have hnn : 0 ≤ SolarMHSVirial.Shear.penalty (Bp x) (t • D x) := by
      simpa only [SolarMHSVirial.Shear.penalty, star_trivial] using
        hposA.inv.posSemidef.dotProduct_mulVec_nonneg ((t • D x) *ᵥ Bp x)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hle
  by_contra! hh
  let U := closedFormLB a (2 * s) I - ε
  have hh' : closedFormLB a (2 * s) I ≤ U := by
    apply SolarMHSVirial.Shear.rayDominates (μ := μ) Bp D ha (by positivity) (abs_nonneg I) hd hdn hdi
      (by rw [hdq]; exact he) hp
    intro t ht htb hpd
    have hhpd : ∀ x, (1 + (2 : ℝ) • ((t * e) • S x)).PosDef := by
      simpa only [D, smul_smul] using hpd
    have hip : Integrable (fun x => SolarMHSVirial.Shear.penalty (Bp x) ((t * e) • S x)) μ := by
      simpa only [D, smul_smul] using hp t ht htb
    have hbound := hh (t * e) hhpd hip
    simp only [D, smul_smul, SolarMHSVirial.Shear.penalty]
    rw [← hei, ← mul_assoc]
    simpa only [one_div, div_eq_mul_inv, one_mul, smul_smul, mul_comm (2 * π)⁻¹, U, a] using hbound
  unfold U at hh'
  linarith

end SolarMHSVirial

namespace SolarMHSVirial
open Matrix Real MeasureTheory Filter Topology

theorem thm2B_complete_square_proof (A : Mat3) (hA : A.PosDef) (b q : Vec3) :
    -(q ⬝ᵥ (A⁻¹ *ᵥ q)) ≤ b ⬝ᵥ (A *ᵥ b) + 2 * (q ⬝ᵥ b) := by
  have h := SolarMHSVirial.Shear.schurVariation hA q (-b)
  simp only [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_comm b q] at h
  linarith

theorem thm2B_pointwise_proof (S : Mat3) (_hS : S.IsSymm) (hA : (1 + (2 : ℝ) • S).PosDef)
    (b Bp : Vec3) :
    -(1 / (2 * π)) * ((S *ᵥ Bp) ⬝ᵥ ((1 + (2 : ℝ) • S)⁻¹ *ᵥ (S *ᵥ Bp))) ≤
      (1 / (8 * π)) * (b ⬝ᵥ b) + (1 / (2 * π)) * (b ⬝ᵥ (S *ᵥ Bp)) +
        (1 / (4 * π)) * (b ⬝ᵥ (S *ᵥ b)) := by
  have h := SolarMHSVirial.Shear.schurSquare hA (R := 0) PosSemidef.zero (S *ᵥ Bp) b
  simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, Matrix.mul_zero, trace_zero] at h
  have := Real.pi_pos
  field_simp
  linarith

theorem thm2B_bound_proof {α : Type*} [MeasurableSpace α] (μ : Measure α) (bt Bp : α → Vec3)
    (S : α → Mat3) (hS : ∀ x, (S x).IsSymm) (hA : ∀ x, (1 + (2 : ℝ) • S x).PosDef)
    (hbb : Integrable (fun x => bt x ⬝ᵥ bt x) μ)
    (h1 : Integrable (fun x => bt x ⬝ᵥ (S x *ᵥ Bp x)) μ)
    (h2 : Integrable (fun x => bt x ⬝ᵥ (S x *ᵥ bt x)) μ)
    (hpen : Integrable (fun x => (S x *ᵥ Bp x) ⬝ᵥ ((1 + (2 : ℝ) • S x)⁻¹ *ᵥ (S x *ᵥ Bp x))) μ)
    (I : ℝ) (hI : I = -∫ x, ((1 / (2 * π)) * (bt x ⬝ᵥ (S x *ᵥ Bp x)) +
      (1 / (4 * π)) * (bt x ⬝ᵥ (S x *ᵥ bt x))) ∂μ) :
    I - (1 / (2 * π)) *
        ∫ x, (S x *ᵥ Bp x) ⬝ᵥ ((1 + (2 : ℝ) • S x)⁻¹ *ᵥ (S x *ᵥ Bp x)) ∂μ ≤ energy μ bt := by
  have h := integral_mono (hpen.const_mul (-(1 / (2 * π))))
    (((hbb.const_mul (1 / (8 * π))).add (h1.const_mul (1 / (2 * π)))).add
      (h2.const_mul (1 / (4 * π))))
    (fun x => thm2B_pointwise_proof (S x) (hS x) (hA x) (bt x) (Bp x))
  rw [integral_add' ((hbb.const_mul _).add (h1.const_mul _)) (h2.const_mul _),
    integral_add' (hbb.const_mul _) (h1.const_mul _)] at h
  rw [hI, integral_add (h1.const_mul _) (h2.const_mul _), energy]
  simp only [integral_const_mul] at h ⊢
  linarith

theorem thm2B_schur_lmi_proof (A : Mat3) (hA : A.PosDef) (q : Vec3) (t : ℝ) :
    (schurBlock A q t).PosSemidef ↔ q ⬝ᵥ (A⁻¹ *ᵥ q) ≤ t := by
  have hd : (fun _ _ : Fin 1 => t) = diagonal (fun _ : Fin 1 => t) := by
    ext i j
    rw [Subsingleton.elim i j, diagonal_apply_eq]
  rw [schurBlock, hd]
  exact SolarMHSVirial.Shear.schurIff hA q t

theorem thm2B_concave_proof (v : Vec3) (S1 S2 : Mat3) (_h1 : S1.IsSymm) (_h2 : S2.IsSymm)
    (hp1 : (1 + (2 : ℝ) • S1).PosDef) (hp2 : (1 + (2 : ℝ) • S2).PosDef) (θ : ℝ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) :
    (1 + (2 : ℝ) • (θ • S1 + (1 - θ) • S2)).PosDef ∧
      θ * (-((S1 *ᵥ v) ⬝ᵥ ((1 + (2 : ℝ) • S1)⁻¹ *ᵥ (S1 *ᵥ v)))) +
          (1 - θ) * (-((S2 *ᵥ v) ⬝ᵥ ((1 + (2 : ℝ) • S2)⁻¹ *ᵥ (S2 *ᵥ v)))) ≤
        -(((θ • S1 + (1 - θ) • S2) *ᵥ v) ⬝ᵥ
          ((1 + (2 : ℝ) • (θ • S1 + (1 - θ) • S2))⁻¹ *ᵥ ((θ • S1 + (1 - θ) • S2) *ᵥ v))) := by
  have hm : θ • (1 + (2 : ℝ) • S1) + (1 - θ) • (1 + (2 : ℝ) • S2) =
      1 + (2 : ℝ) • (θ • S1 + (1 - θ) • S2) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  obtain ⟨hc, hv⟩ := SolarMHSVirial.Shear.schurConvex hp1 hp2 (S1 *ᵥ v) (S2 *ᵥ v)
    hθ0 (sub_nonneg.mpr hθ1) (by ring)
  rw [hm] at hc hv
  refine ⟨hc, ?_⟩
  rw [add_mulVec, smul_mulVec, smul_mulVec]
  linarith

theorem thm2C_flow_bound_proof {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (bt Bp vel : α → Vec3) (rho : α → ℝ) (hrho : ∀ x, 0 ≤ rho x) (S : α → Mat3)
    (hS : ∀ x, (S x).IsSymm) (hA : ∀ x, (1 + (2 : ℝ) • S x).PosDef) (s : ℝ)
    (hs : ∀ x v, |v ⬝ᵥ (S x *ᵥ v)| ≤ s * (v ⬝ᵥ v))
    (hbb : Integrable (fun x => bt x ⬝ᵥ bt x) μ)
    (h1 : Integrable (fun x => bt x ⬝ᵥ (S x *ᵥ Bp x)) μ)
    (h2 : Integrable (fun x => bt x ⬝ᵥ (S x *ᵥ bt x)) μ)
    (hpen : Integrable (fun x => (S x *ᵥ Bp x) ⬝ᵥ ((1 + (2 : ℝ) • S x)⁻¹ *ᵥ (S x *ᵥ Bp x))) μ)
    (hkin : Integrable (fun x => rho x * (vel x ⬝ᵥ vel x)) μ)
    (hflow : Integrable (fun x => rho x * (vel x ⬝ᵥ (S x *ᵥ vel x))) μ)
    (I : ℝ) (hI : I = -(∫ x, ((1 / (2 * π)) * (bt x ⬝ᵥ (S x *ᵥ Bp x)) +
      (1 / (4 * π)) * (bt x ⬝ᵥ (S x *ᵥ bt x))) ∂μ) +
        ∫ x, rho x * (vel x ⬝ᵥ (S x *ᵥ vel x)) ∂μ) :
    I - (1 / (2 * π)) *
        ∫ x, (S x *ᵥ Bp x) ⬝ᵥ ((1 + (2 : ℝ) • S x)⁻¹ *ᵥ (S x *ᵥ Bp x)) ∂μ ≤
      energy μ bt + 2 * s * ((1 / 2) * ∫ x, rho x * (vel x ⬝ᵥ vel x) ∂μ) := by
  let J := -∫ x, ((1 / (2 * π)) * (bt x ⬝ᵥ (S x *ᵥ Bp x)) +
      (1 / (4 * π)) * (bt x ⬝ᵥ (S x *ᵥ bt x))) ∂μ
  have hj := thm2B_bound_proof μ bt Bp S hS hA hbb h1 h2 hpen J rfl
  have hf := integral_mono hflow (hkin.const_mul s) (fun x => calc
    _ ≤ rho x * (s * (vel x ⬝ᵥ vel x)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hs x (vel x))) (hrho x)
    _ = _ := mul_left_comm _ _ _)
  rw [integral_const_mul] at hf
  unfold J at hj
  linarith

end SolarMHSVirial

namespace SolarMHSVirial
open Matrix Real MeasureTheory Filter Topology

theorem thm3_objective_nonneg_proof (Q : Mat3) (B Bp : Vec3) (hQ : (momentMatrix Q B).PosSemidef) :
    (Q - vecMulVec B B).PosSemidef ∧ 0 ≤ Q.trace - 2 * (Bp ⬝ᵥ B) + Bp ⬝ᵥ Bp := by
  have hr := (SolarMHSVirial.Shear.shorIff Q B).mp hQ
  exact ⟨hr, SolarMHSVirial.Shear.shiftedNonneg Bp B Q hr⟩

theorem thm3_physical_proof (B Bp : Vec3) :
    (momentMatrix (vecMulVec B B) B).PosSemidef ∧
      (vecMulVec B B).trace - 2 * (Bp ⬝ᵥ B) + Bp ⬝ᵥ Bp = (B - Bp) ⬝ᵥ (B - Bp) := by
  constructor
  · apply (SolarMHSVirial.Shear.shorIff _ _).mpr
    rw [sub_self]
    exact PosSemidef.zero
  · simpa [SolarMHSVirial.Shear.energyTerm] using SolarMHSVirial.Shear.shiftedDecomposition Bp B (vecMulVec B B)

theorem thm3_rank_one_proof (Q : Mat3) (B : Vec3) :
    (momentMatrix Q B).rank = 1 ↔ Q = vecMulVec B B := by
  exact SolarMHSVirial.Shear.augmentedRank Q B

theorem thm3_counterexample_proof :
    (!![1, 0, 0; 0, 0, 0; 0, 0, 0] : Mat3).rank = 1 ∧
      (momentMatrix !![1, 0, 0; 0, 0, 0; 0, 0, 0] ![1 / 2, 0, 0]).PosSemidef ∧
      (!![1, 0, 0; 0, 0, 0; 0, 0, 0] : Mat3) ≠ vecMulVec ![1 / 2, 0, 0] ![1 / 2, 0, 0] := by
  let Q : Mat3 := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  let B : Vec3 := ![1 / 2, 0, 0]
  have he : Q - vecMulVec B B = diagonal ![(3 / 4 : ℝ), 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, B, diagonal_apply, vecMulVec_apply]
  refine ⟨?_, ?_, ?_⟩
  · have hh : Q = vecMulVec ![1, 0, 0] ![1, 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Q, vecMulVec_apply]
    change Q.rank = 1
    apply le_antisymm
    · rw [hh]
      exact rank_vecMulVec_le _ _
    · have hr := Q.rank_submatrix_le (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0)
      have h1 : Q.submatrix (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0) = 1 := by
        ext i j
        rw [Subsingleton.elim i j, Matrix.one_apply_eq]
        rfl
      rw [h1] at hr
      simpa using hr
  · apply (SolarMHSVirial.Shear.shorIff Q B).mpr
    rw [he, posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  · intro h
    have hx := congrFun (congrFun h 0) 0
    norm_num [vecMulVec_apply] at hx

theorem thm3_dual_pointwise_proof (Q S : Mat3) (B Bp : Vec3) (hQ : (momentMatrix Q B).PosSemidef)
    (hS : S.IsSymm) (hA : (1 + (2 : ℝ) • S).PosDef) :
    -(1 / (2 * π)) * ((S *ᵥ Bp) ⬝ᵥ ((1 + (2 : ℝ) • S)⁻¹ *ᵥ (S *ᵥ Bp))) ≤
      (1 / (8 * π)) * (Q.trace - 2 * (Bp ⬝ᵥ B) + Bp ⬝ᵥ Bp) +
        (1 / (4 * π)) * frob (Q - vecMulVec Bp Bp) S := by
  have hr := (SolarMHSVirial.Shear.shorIff Q B).mp hQ
  have h := SolarMHSVirial.Shear.stressComparison Bp B S Q hS hA hr
  rw [frobTrace _ _ hS, Matrix.mul_sub, trace_sub, mul_vecMulVec,
    trace_vecMulVec, dotProduct_comm (S *ᵥ Bp) Bp]
  unfold SolarMHSVirial.Shear.energyTerm SolarMHSVirial.Shear.contraction SolarMHSVirial.Shear.penalty at h
  have := Real.pi_pos
  field_simp
  linarith

theorem thm3_weak_duality_proof {α : Type*} [MeasurableSpace α] (μ : Measure α) (Q S : α → Mat3)
    (B Bp : α → Vec3) (hQ : ∀ x, (momentMatrix (Q x) (B x)).PosSemidef) (hS : ∀ x, (S x).IsSymm)
    (hA : ∀ x, (1 + (2 : ℝ) • S x).PosDef)
    (hobj : Integrable (fun x => (Q x).trace - 2 * (Bp x ⬝ᵥ B x) + Bp x ⬝ᵥ Bp x) μ)
    (hfrob : Integrable (fun x => frob (Q x - vecMulVec (Bp x) (Bp x)) (S x)) μ)
    (hpen : Integrable (fun x => (S x *ᵥ Bp x) ⬝ᵥ ((1 + (2 : ℝ) • S x)⁻¹ *ᵥ (S x *ᵥ Bp x))) μ)
    (I : ℝ) (hI : I = -(1 / (4 * π)) * ∫ x, frob (Q x - vecMulVec (Bp x) (Bp x)) (S x) ∂μ) :
    I - (1 / (2 * π)) *
        ∫ x, (S x *ᵥ Bp x) ⬝ᵥ ((1 + (2 : ℝ) • S x)⁻¹ *ᵥ (S x *ᵥ Bp x)) ∂μ ≤
      (1 / (8 * π)) * ∫ x, ((Q x).trace - 2 * (Bp x ⬝ᵥ B x) + Bp x ⬝ᵥ Bp x) ∂μ := by
  have h := integral_mono (hpen.const_mul (-(1 / (2 * π))))
    ((hobj.const_mul (1 / (8 * π))).add (hfrob.const_mul (1 / (4 * π))))
    (fun x => thm3_dual_pointwise_proof (Q x) (S x) (B x) (Bp x) (hQ x) (hS x) (hA x))
  rw [integral_add' (hobj.const_mul _) (hfrob.const_mul _)] at h
  simp only [integral_const_mul] at h
  rw [hI]
  linarith

end SolarMHSVirial

namespace SolarMHSVirial
open Matrix Real MeasureTheory Filter Topology

theorem thm2C_opnorm_proof (S : Mat3) (_hS : S.IsSymm) (htr : S.trace = 0)
    (hA : (1 + (2 : ℝ) • S).PosDef) (v : Vec3) (hv : v ≠ 0) :
    |v ⬝ᵥ (S *ᵥ v)| < v ⬝ᵥ v := by
  let A : Mat3 := 1 + (2 : ℝ) • S
  let u : Vec3 := ![0, v 2, -v 1]
  let w : Vec3 := ![-v 2, 0, v 0]
  let z : Vec3 := ![v 1, -v 0, 0]
  have hpos (x : Vec3) (hx : x ≠ 0) : 0 < x ⬝ᵥ A *ᵥ x := by
    simpa using hA.dotProduct_mulVec_pos hx
  have hnn (x : Vec3) : 0 ≤ x ⬝ᵥ A *ᵥ x := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg x
  have hu : 0 < u ⬝ᵥ A *ᵥ u + w ⬝ᵥ A *ᵥ w + z ⬝ᵥ A *ᵥ z := by
    by_cases h : u = 0
    · have hw : w ≠ 0 := by
        intro hw
        apply hv
        have h0 := congrFun hw 2
        have h1 := congrFun h 2
        have h2 := congrFun h 1
        simp [u, w] at h0 h1 h2
        ext i
        fin_cases i <;> simp [h0, h1, h2]
      linarith [hpos w hw, hnn u, hnn z]
    · linarith [hpos u h, hnn w, hnn z]
  have he : u ⬝ᵥ A *ᵥ u + w ⬝ᵥ A *ᵥ w + z ⬝ᵥ A *ᵥ z =
      A.trace * (v ⬝ᵥ v) - v ⬝ᵥ A *ᵥ v := by
    simp only [trace, diag_apply, dotProduct, mulVec, Fin.sum_univ_three, u, w]
    simp [z]
    ring
  have htrA : A.trace = 3 := by simp [A, htr]
  have hAv := hpos v hv
  rw [he, htrA] at hu
  simp only [A, add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at hu hAv
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end SolarMHSVirial

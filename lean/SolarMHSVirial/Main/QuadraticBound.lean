-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs
public import SolarMHSVirial.Main.WeakIdentity
public import SolarMHSVirial.Proofs.ShearScalar
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
# Theorem 2A (2): the quadratic lower bound
-/

namespace SolarMHSVirial

open Matrix Real MeasureTheory Set Filter Topology

variable {C : Cutout} {g : ℝ → ℝ} {B : Vec3 → Vec3} {p ρ : Vec3 → ℝ} {Bobs : (Fin 2 → ℝ) → Vec3} {ψ : Vec3 → ℝ}

namespace QuadraticBound

open PotentialField

/-! ## The operator norm -/

theorem eucl_nonneg (v : Vec3) : 0 ≤ eucl v := Real.sqrt_nonneg _

theorem eucl_zero : eucl 0 = 0 := by simp [eucl]

theorem eucl_smul (c : ℝ) (v : Vec3) : eucl (c • v) = |c| * eucl v := by
  rw [eucl, eucl, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs]

theorem eq_zero_of_eucl {v : Vec3} (h : eucl v = 0) : v = 0 :=
  norm_le_zero_iff.mp ((normBound v).trans h.le)

theorem abs_dot_le (u v : Vec3) : |u ⬝ᵥ v| ≤ eucl u * eucl v := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (eucl_nonneg u) (eucl_nonneg v))
  rw [mul_pow, sqEucl, sqEucl]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  simpa only [dotProduct, ← sq] using h

theorem frob_self_nonneg (S : Mat3) : 0 ≤ frob S S :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem eucl_mulVec_le (S : Mat3) (v : Vec3) : eucl (S *ᵥ v) ≤ √(frob S S) * eucl v := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (eucl_nonneg v))
  rw [mul_pow, sqEucl, sqEucl, Real.sq_sqrt (frob_self_nonneg S)]
  have h (i : Fin 3) := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (S i) v
  calc
    (S *ᵥ v) ⬝ᵥ (S *ᵥ v) = ∑ i, (∑ j, S i j * v j) ^ 2 := by simp only [dotProduct, mulVec, ← sq]
    _ ≤ ∑ i, (∑ j, S i j ^ 2) * ∑ j, v j ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp only [← Finset.sum_mul, frob, dotProduct, ← sq]

theorem opNorm_bddAbove (S : Mat3) : BddAbove {x | ∃ v, eucl v ≤ 1 ∧ x = eucl (S *ᵥ v)} := by
  refine ⟨√(frob S S), ?_⟩
  rintro x ⟨v, hv, rfl⟩
  exact (eucl_mulVec_le S v).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hv)

theorem opNorm_nonneg (S : Mat3) : 0 ≤ opNorm S :=
  le_csSup (opNorm_bddAbove S) ⟨0, by simp [eucl_zero], by simp [eucl_zero]⟩

theorem opNorm_le_frob (S : Mat3) : opNorm S ≤ √(frob S S) := by
  refine csSup_le ⟨_, 0, by simp [eucl_zero], rfl⟩ ?_
  rintro x ⟨v, hv, rfl⟩
  exact (eucl_mulVec_le S v).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hv)

/-- The operator norm bounds the length of the image. -/
theorem eucl_mulVec_le_opNorm (S : Mat3) (v : Vec3) : eucl (S *ᵥ v) ≤ opNorm S * eucl v := by
  rcases (eucl_nonneg v).eq_or_lt with h | h
  · rw [eq_zero_of_eucl h.symm, mulVec_zero, eucl_zero, mul_zero]
  · have h1 : eucl ((eucl v)⁻¹ • v) ≤ 1 := by
      rw [eucl_smul, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']
    have h2 : eucl (S *ᵥ ((eucl v)⁻¹ • v)) ≤ opNorm S := le_csSup (opNorm_bddAbove S) ⟨_, h1, rfl⟩
    rw [mulVec_smul, eucl_smul, abs_of_pos (inv_pos.mpr h), inv_mul_le_iff₀ h] at h2
    linarith

/-- The operator norm bounds the quadratic form. -/
theorem abs_quadratic_le (S : Mat3) (v : Vec3) : |v ⬝ᵥ (S *ᵥ v)| ≤ opNorm S * (v ⬝ᵥ v) := by
  rw [← sqEucl]
  calc
    _ ≤ eucl v * eucl (S *ᵥ v) := abs_dot_le _ _
    _ ≤ eucl v * (opNorm S * eucl v) := mul_le_mul_of_nonneg_left (eucl_mulVec_le_opNorm S v) (eucl_nonneg v)
    _ = _ := by ring

/-- A matrix with operator norm zero is zero. -/
theorem eq_zero_of_opNorm {S : Mat3} (h : opNorm S ≤ 0) : S = 0 := by
  ext i j
  have h1 : S *ᵥ Pi.single j 1 = 0 :=
    eq_zero_of_eucl (((eucl_mulVec_le_opNorm S _).trans (mul_nonpos_of_nonpos_of_nonneg h (eucl_nonneg _))).antisymm
      (eucl_nonneg _))
  simpa using congrFun h1 i

/-! ## The strain in the box -/

/-- The operator norm of the strain is bounded in the box. -/
theorem strain_bddAbove (C : Cutout) (hψ : ContDiff ℝ 2 ψ) : BddAbove ((fun r => opNorm (strain ψ r)) '' C.box) := by
  have hc : Continuous fun r => √(frob (strain ψ r) (strain ψ r)) := by
    have hS (i j : Fin 3) : Continuous fun r => strain ψ r i j :=
      WeakIdentity.continuous_symJac (WeakIdentity.contDiff_testField hψ) i j
    exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hS i j).mul (hS i j)).sqrt
  obtain ⟨c, hcb⟩ := (WeakIdentity.isCompact_closedBox C).bddAbove_image hc.continuousOn
  refine ⟨c, ?_⟩
  rintro x ⟨r, hr, rfl⟩
  exact (opNorm_le_frob _).trans (hcb ⟨r, WeakIdentity.box_subset C hr, rfl⟩)

theorem opNorm_le_strainNorm (hψ : ContDiff ℝ 2 ψ) {r : Vec3} (hr : r ∈ C.box) : opNorm (strain ψ r) ≤ C.strainNorm ψ :=
  le_csSup (strain_bddAbove C hψ) ⟨r, hr, rfl⟩

theorem strainNorm_nonneg (C : Cutout) (ψ : Vec3 → ℝ) : 0 ≤ C.strainNorm ψ := by
  refine Real.sSup_nonneg ?_
  rintro x ⟨r, _, rfl⟩
  exact opNorm_nonneg _

/-- If the norm of the strain is zero, the strain is zero in the box. -/
theorem strain_eq_zero (hψ : ContDiff ℝ 2 ψ) (h : C.C₂ ψ = 0) {r : Vec3} (hr : r ∈ C.box) : strain ψ r = 0 := by
  refine eq_zero_of_opNorm ((opNorm_le_strainNorm hψ hr).trans ?_)
  unfold Cutout.C₂ at h
  linarith

/-- The strain is measurable for every measure. -/
theorem aestronglyMeasurable_strain (hψ : ContDiff ℝ 2 ψ) (μ : Measure Vec3) : AEStronglyMeasurable (strain ψ) μ := by
  have :TopologicalSpace.PseudoMetrizableSpace Mat3 :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin 3 → Fin 3 → ℝ))
  exact (WeakIdentity.continuous_strain hψ).aestronglyMeasurable

/-- A bounded strain maps square-integrable fields to square-integrable fields. -/
theorem memLp_strain_mulVec (hψ : ContDiff ℝ 2 ψ) {F : Vec3 → Vec3} (hF : MemLp F 2 (volume.restrict C.box)) :
    MemLp (fun r => strain ψ r *ᵥ F r) 2 (volume.restrict C.box) := by
  have hm : AEStronglyMeasurable (fun r => strain ψ r *ᵥ F r) (volume.restrict C.box) := by
    have hc : Continuous fun q : Mat3 × Vec3 => q.1 *ᵥ q.2 := continuous_fst.matrix_mulVec continuous_snd
    exact hc.comp_aestronglyMeasurable
      ((aestronglyMeasurable_strain hψ _).prodMk hF.aestronglyMeasurable)
  refine WeakIdentity.memLp_of_dot hm (((memLpDot hF hF).const_mul (C.strainNorm ψ ^ 2)).mono'
    ((continuous_id.dotProduct continuous_id).comp_aestronglyMeasurable hm) ?_)
  filter_upwards [ae_restrict_mem (WeakIdentity.measurableSet_box C)] with r hr
  rw [Real.norm_of_nonneg (dotSelfNN _), ← sqEucl, ← sqEucl, ← mul_pow]
  exact pow_le_pow_left₀ (eucl_nonneg _) ((eucl_mulVec_le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (opNorm_le_strainNorm hψ hr) (eucl_nonneg _))) 2

/-- The bound is the formula (8) also for `C₂ = 0`, where both are `0`. -/
theorem quadraticBound_eq (C : Cutout) (Bobs : (Fin 2 → ℝ) → Vec3) (ψ : Vec3 → ℝ) :
    C.quadraticBound Bobs ψ = closedFormLB (C.C₁ Bobs ψ) (C.C₂ ψ) (C.shear Bobs ψ) := by
  rw [Cutout.quadraticBound]
  split_ifs with h
  · rw [h]
    simp [closedFormLB]
  · rfl

/-- The scalar estimate for the cutout. -/
theorem closed_form (h : C.IsEquilibrium g B p ρ Bobs) (hψ : C.IsTest ψ) :
    C.quadraticBound Bobs ψ ≤ C.freeEnergy B Bobs ∧
      (0 < C.strainNorm ψ → C.shear Bobs ψ ≠ 0 → 0 < C.quadraticBound Bobs ψ) := by
  classical
  rw [quadraticBound_eq]
  let S : Vec3 → Mat3 := C.box.indicator (strain ψ)
  have hm := WeakIdentity.measurableSet_box C
  have hS : ∀ r ∈ C.box, S r = strain ψ r := fun r hr => Set.indicator_of_mem hr _
  have hP := WeakIdentity.memLp_pot C (WeakIdentity.memLp_vertical h)
  have hb : MemLp (fun r => B r - C.pot Bobs r) 2 (volume.restrict C.box) := (WeakIdentity.memLp_field h).sub hP
  have hSP : MemLp (fun r => S r *ᵥ C.pot Bobs r) 2 (volume.restrict C.box) := by
    refine (memLp_congr_ae ?_).mpr (memLp_strain_mulVec hψ.contDiff hP)
    filter_upwards [ae_restrict_mem hm] with r hr
    rw [hS r hr]
  have hSm : AEStronglyMeasurable S (volume.restrict C.box) :=
    (aestronglyMeasurable_strain hψ.contDiff _).indicator hm
  have hSb (r v : Vec3) : |v ⬝ᵥ (S r *ᵥ v)| ≤ C.strainNorm ψ * (v ⬝ᵥ v) := by
    by_cases hr : r ∈ C.box
    · rw [hS r hr]
      exact (abs_quadratic_le _ _).trans (mul_le_mul_of_nonneg_right (opNorm_le_strainNorm hψ.contDiff hr) (dotSelfNN v))
    · have : S r = 0 := Set.indicator_of_notMem hr _
      rw [this, zero_mulVec, dotProduct_zero, abs_zero]
      exact mul_nonneg (strainNorm_nonneg C ψ) (dotSelfNN v)
  have hI : C.shear Bobs ψ = -∫ r in C.box, ((1 / (2 * π)) * ((B r - C.pot Bobs r) ⬝ᵥ (S r *ᵥ C.pot Bobs r)) +
      (1 / (4 * π)) * ((B r - C.pot Bobs r) ⬝ᵥ (S r *ᵥ (B r - C.pot Bobs r)))) := by
    rw [weak_identity h hψ]
    congr 1
    exact setIntegral_congr_fun hm fun r hr => by simp only [hS r hr]
  have hC : ∫ r in C.box, (S r *ᵥ C.pot Bobs r) ⬝ᵥ (S r *ᵥ C.pot Bobs r) =
      ∫ r in C.box, (strain ψ r *ᵥ C.pot Bobs r) ⬝ᵥ (strain ψ r *ᵥ C.pot Bobs r) :=
    setIntegral_congr_fun hm fun r hr => by simp only [hS r hr]
  have hfin := thm2A_closed_form_proof (volume.restrict C.box) (fun r => B r - C.pot Bobs r) (C.pot Bobs) S
    (C.strainNorm ψ) (strainNorm_nonneg C ψ) hb hSP hSm hSb (C.shear Bobs ψ) hI
  rw [hC] at hfin
  exact hfin

end QuadraticBound

/-- **Theorem 2A (2).** For every equilibrium in the cutout with the observed values on `Σ₀` and every test field: the energy
`Ẽ_free(Ω_B)` is at least `E_LB^{(C₁, C₂)}(w)`, which is positive if `𝓘(w) ≠ 0`. If `C₂ = 0`, the strain is zero in the box, `𝓘(w)
= 0`, and the bound is `0`. -/
theorem quadraticBound_le (h : C.IsEquilibrium g B p ρ Bobs) (hψ : C.IsTest ψ) :
    C.quadraticBound Bobs ψ ≤ C.freeEnergy B Bobs ∧ (C.shear Bobs ψ ≠ 0 → 0 < C.quadraticBound Bobs ψ) ∧
      (C.C₂ ψ = 0 → (∀ r ∈ C.box, strain ψ r = 0) ∧ C.shear Bobs ψ = 0 ∧ C.quadraticBound Bobs ψ = 0) := by
  have h0 : C.C₂ ψ = 0 → (∀ r ∈ C.box, strain ψ r = 0) ∧ C.shear Bobs ψ = 0 ∧ C.quadraticBound Bobs ψ = 0 := by
    intro hC
    have hS : ∀ r ∈ C.box, strain ψ r = 0 := fun r hr => QuadraticBound.strain_eq_zero hψ.contDiff hC hr
    refine ⟨hS, ?_, by rw [Cutout.quadraticBound, ite_eq_left hC]⟩
    rw [weak_identity h hψ, setIntegral_congr_fun (WeakIdentity.measurableSet_box C) (g := fun _ => (0 : ℝ))
      fun r hr => by simp [hS r hr]]
    simp
  obtain ⟨h1, h2⟩ := QuadraticBound.closed_form h hψ
  refine ⟨h1, fun hne => ?_, h0⟩
  refine h2 ((QuadraticBound.strainNorm_nonneg C ψ).lt_of_ne fun hz => hne (h0 ?_).2.1) hne
  rw [Cutout.C₂, ← hz, mul_zero]

end SolarMHSVirial

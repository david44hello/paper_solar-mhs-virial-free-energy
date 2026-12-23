-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Main.Schur
import SolarMHSVirial.Proofs.Lemma0Sec2
import SolarMHSVirial.Proofs.ShearFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

public section

/-!
# Theorem 2C: steady flows
-/

namespace SolarMHSVirial

open Matrix Real MeasureTheory Set Filter Topology

variable {C : Cutout} {g : ℝ → ℝ} {B v : Vec3 → Vec3} {p ρ : Vec3 → ℝ} {Bobs : (Fin 2 → ℝ) → Vec3} {ψ : Vec3 → ℝ}

namespace Flow

/-! ## The strain of a test field -/

theorem testField_contDiff (hψ : ContDiff ℝ 2 ψ) : ContDiff ℝ 1 (testField ψ) := by
  have hd (j : Fin 3) : ContDiff ℝ 1 fun y => fderiv ℝ ψ y (Pi.single j 1) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (hd 1).neg
  · exact hd 0
  · exact contDiff_const

theorem strain_entry_continuous (hψ : ContDiff ℝ 2 ψ) (i j : Fin 3) : Continuous fun r => strain ψ r i j := by
  have h := (testField_contDiff hψ).continuous_fderiv one_ne_zero
  have hp (i j : Fin 3) : Continuous fun r => pd (testField ψ) r i j :=
    (continuous_apply i).comp (h.clm_apply continuous_const)
  exact ((hp i j).add (hp j i)).div_const 2

theorem strain_continuous (hψ : ContDiff ℝ 2 ψ) : Continuous (strain ψ) :=
  continuous_matrix fun i j => strain_entry_continuous hψ i j

theorem strain_symm (ψ : Vec3 → ℝ) (r : Vec3) : (strain ψ r).IsSymm := symJacSymm _ _

theorem strain_trace (hψ : ContDiff ℝ 2 ψ) (r : Vec3) : (strain ψ r).trace = 0 := (sec32_strain_proof ψ hψ r).2.1

/-! ## The operator norm of a symmetric matrix -/

/-- A symmetric matrix whose quadratic form is at most `q |v|²` satisfies `|S v| ≤ q |v|`. -/
theorem eucl_mulVec_le {S : Mat3} (hS : S.IsSymm) {q : ℝ} (hq : 0 < q) (h : ∀ x, |x ⬝ᵥ (S *ᵥ x)| ≤ q * (x ⬝ᵥ x))
    (x : Vec3) : eucl (S *ᵥ x) ≤ q * eucl x := by
  have hsym : x ⬝ᵥ (S *ᵥ (S *ᵥ x)) = (S *ᵥ x) ⬝ᵥ (S *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hS.eq]
  have h1 := (abs_le.mp (h (S *ᵥ x + q • x))).2
  have h2 := (abs_le.mp (h (S *ᵥ x - q • x))).1
  simp only [mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym, dotProduct_comm x (S *ᵥ x)] at h1 h2
  have h3 : (S *ᵥ x) ⬝ᵥ (S *ᵥ x) ≤ q ^ 2 * (x ⬝ᵥ x) := by
    have : q * ((S *ᵥ x) ⬝ᵥ (S *ᵥ x)) ≤ q * (q ^ 2 * (x ⬝ᵥ x)) := by nlinarith
    exact le_of_mul_le_mul_left this hq
  unfold eucl
  rw [← Real.sqrt_sq hq.le, ← Real.sqrt_mul (sq_nonneg q)]
  exact Real.sqrt_le_sqrt h3

theorem opNorm_bddAbove {S : Mat3} {q : ℝ} (hq : 0 ≤ q) (h : ∀ x, eucl (S *ᵥ x) ≤ q * eucl x) :
    ∀ y ∈ {y | ∃ x, eucl x ≤ 1 ∧ y = eucl (S *ᵥ x)}, y ≤ q := by
  rintro y ⟨x, hx, rfl⟩
  exact (h x).trans (mul_le_of_le_one_right hq hx)

theorem opNorm_le {S : Mat3} {q : ℝ} (hq : 0 ≤ q) (h : ∀ x, eucl (S *ᵥ x) ≤ q * eucl x) : opNorm S ≤ q :=
  csSup_le ⟨_, 0, by simp [eucl], rfl⟩ (opNorm_bddAbove hq h)

theorem dot_le_eucl (x y : Vec3) : |x ⬝ᵥ y| ≤ eucl x * eucl y := by
  have h : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    simp only [dotProduct, ← sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  unfold eucl
  rw [← Real.sqrt_mul (dot_self_nonneg x)]
  exact Real.abs_le_sqrt h

theorem abs_quad_le_opNorm {S : Mat3} {q : ℝ} (hq : 0 ≤ q) (h : ∀ x, eucl (S *ᵥ x) ≤ q * eucl x) (x : Vec3) :
    |x ⬝ᵥ (S *ᵥ x)| ≤ opNorm S * (x ⬝ᵥ x) := by
  rcases eq_or_ne (eucl x) 0 with h0 | h0
  · have h1 := dot_le_eucl x (S *ᵥ x)
    rw [h0, zero_mul] at h1
    rw [dot_self_eq_eucl_sq, h0]
    simpa using h1
  · have hpos : 0 < eucl x := lt_of_le_of_ne (eucl_nonneg x) (Ne.symm h0)
    have h2 : eucl (S *ᵥ ((eucl x)⁻¹ • x)) ≤ opNorm S := by
      refine le_csSup ⟨q, opNorm_bddAbove hq h⟩ ⟨_, ?_, rfl⟩
      rw [eucl_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ h0]
    rw [mulVec_smul, eucl_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos] at h2
    calc
      _ ≤ eucl x * eucl (S *ᵥ x) := dot_le_eucl _ _
      _ ≤ eucl x * (eucl x * opNorm S) := mul_le_mul_of_nonneg_left h2 hpos.le
      _ = _ := by rw [dot_self_eq_eucl_sq]; ring

/-! ## The uniform margin on the closed box -/

theorem box_subset (C : Cutout) : C.box ⊆ C.closedBox := by
  intro r hr
  exact ⟨fun i => (hr i (mem_univ i)).1.le, fun i => (hr i (mem_univ i)).2.le⟩

theorem box_measurable (C : Cutout) : MeasurableSet C.box := MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem box_nonempty (C : Cutout) : C.box.Nonempty := by
  refine Set.univ_pi_nonempty_iff.mpr fun i => ?_
  rw [Set.nonempty_Ioo]
  fin_cases i
  · exact C.lo_lt_hi 0
  · exact C.lo_lt_hi 1
  · exact C.H_pos

theorem sphere_compact : IsCompact {x : Vec3 | x ⬝ᵥ x = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq (Continuous.dotProduct continuous_id continuous_id) continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Vec3)) (r := 1)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h : x i * x i ≤ x ⬝ᵥ x := Finset.single_le_sum (f := fun k => x k * x k) (fun k _ => mul_self_nonneg _)
    (Finset.mem_univ i)
  rw [mem_ofPred_eq] at hx
  rw [Real.norm_eq_abs, abs_le_one_iff_mul_self_le_one]
  linarith

/-- On the closed box the quadratic form of the strain is at most `q |x|²`, with one `q < 1`. -/
theorem exists_margin (h : C.IsSchur ψ) :
    ∃ q, 0 < q ∧ q < 1 ∧ ∀ r ∈ C.closedBox, ∀ x, |x ⬝ᵥ (strain ψ r *ᵥ x)| ≤ q * (x ⬝ᵥ x) := by
  have hψ := h.1.contDiff
  have hK : IsCompact (C.closedBox ×ˢ {x : Vec3 | x ⬝ᵥ x = 1}) := isCompact_Icc.prod sphere_compact
  have hne : (C.closedBox ×ˢ {x : Vec3 | x ⬝ᵥ x = 1}).Nonempty :=
    ((box_nonempty C).mono (box_subset C)).prod ⟨Pi.single 0 1, by simp⟩
  have hf : Continuous fun y : Vec3 × Vec3 => |y.2 ⬝ᵥ (strain ψ y.1 *ᵥ y.2)| :=
    (continuous_snd.dotProduct (((strain_continuous hψ).comp continuous_fst).matrix_mulVec continuous_snd)).abs
  obtain ⟨⟨r₀, x₀⟩, ⟨hr₀, hx₀⟩, hmax⟩ := hK.exists_isMaxOn hne hf.continuousOn
  have hx₁ : x₀ ⬝ᵥ x₀ = 1 := hx₀
  have hlt : |x₀ ⬝ᵥ (strain ψ r₀ *ᵥ x₀)| < 1 := by
    have h1 := thm2C_opnorm_proof (strain ψ r₀) (strain_symm ψ r₀) (strain_trace hψ r₀) (h.2 r₀ hr₀) x₀ (by
      rintro rfl
      simp at hx₁)
    rwa [hx₁] at h1
  refine ⟨max (1 / 2) |x₀ ⬝ᵥ (strain ψ r₀ *ᵥ x₀)|, by positivity, max_lt (by norm_num) hlt, fun r hr x => ?_⟩
  rcases eq_or_ne (eucl x) 0 with h0 | h0
  · have h1 := dot_le_eucl x (strain ψ r *ᵥ x)
    rw [h0, zero_mul] at h1
    rw [dot_self_eq_eucl_sq, h0]
    simpa using h1
  · have hu : ((eucl x)⁻¹ • x) ⬝ᵥ ((eucl x)⁻¹ • x) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dot_self_eq_eucl_sq]
      field_simp
    have h1 : |((eucl x)⁻¹ • x) ⬝ᵥ (strain ψ r *ᵥ ((eucl x)⁻¹ • x))| ≤ |x₀ ⬝ᵥ (strain ψ r₀ *ᵥ x₀)| :=
      hmax (show (r, (eucl x)⁻¹ • x) ∈ C.closedBox ×ˢ {x : Vec3 | x ⬝ᵥ x = 1} from ⟨hr, hu⟩)
    have h2 := h1.trans (le_max_right (1 / 2) _)
    have hsq : 0 < eucl x ^ 2 := by positivity
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, abs_mul,
      abs_of_nonneg (by have := eucl_nonneg x; positivity)] at h2
    rw [dot_self_eq_eucl_sq, ← div_le_iff₀ hsq]
    refine le_trans (le_of_eq ?_) h2
    field_simp

/-- The strain norm is less than one, and it bounds the quadratic form of the strain in the box. -/
theorem strainNorm_spec (h : C.IsSchur ψ) :
    C.strainNorm ψ < 1 ∧ ∀ r ∈ C.box, ∀ x, |x ⬝ᵥ (strain ψ r *ᵥ x)| ≤ C.strainNorm ψ * (x ⬝ᵥ x) := by
  obtain ⟨q, hq, hq1, hb⟩ := exists_margin h
  have he (r : Vec3) (hr : r ∈ C.box) := eucl_mulVec_le (strain_symm ψ r) hq (hb r (box_subset C hr))
  have hle : ∀ y ∈ (fun r => opNorm (strain ψ r)) '' C.box, y ≤ q := by
    rintro y ⟨r, hr, rfl⟩
    exact opNorm_le hq.le (he r hr)
  refine ⟨(csSup_le ((box_nonempty C).image _) hle).trans_lt hq1, fun r hr x => ?_⟩
  exact (abs_quad_le_opNorm hq.le (he r hr) x).trans
    (mul_le_mul_of_nonneg_right (le_csSup ⟨q, hle⟩ (mem_image_of_mem _ hr)) (dot_self_nonneg x))

/-! ## Integrals over the box -/

/-- A continuous factor on the closed box keeps integrability. -/
theorem integrableOn_mul {f k : Vec3 → ℝ} (hf : ContinuousOn f C.closedBox) (hk : IntegrableOn k C.box) :
    IntegrableOn (fun r => f r * k r) C.box := by
  obtain ⟨K, hK⟩ := (isCompact_Icc : IsCompact C.closedBox).exists_bound_of_continuousOn hf
  refine Integrable.bdd_mul (c := K) hk ((hf.mono (box_subset C)).aestronglyMeasurable (box_measurable C)) ?_
  filter_upwards [ae_restrict_mem (box_measurable C)] with r hr
  exact hK r (box_subset C hr)

theorem quad_expand (N : Mat3) (x y : Vec3) : x ⬝ᵥ (N *ᵥ y) = ∑ i, ∑ j, N i j * (x i * y j) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem integrableOn_quad {N : Vec3 → Mat3} {x y : Vec3 → Vec3} (hN : ∀ i j, ContinuousOn (fun r => N r i j) C.closedBox)
    (h : ∀ i j, IntegrableOn (fun r => x r i * y r j) C.box) :
    IntegrableOn (fun r => x r ⬝ᵥ (N r *ᵥ y r)) C.box := by
  simp only [quad_expand]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrableOn_mul (hN i j) (h i j)

theorem integrableOn_frob {M N : Vec3 → Mat3} (hN : ∀ i j, ContinuousOn (fun r => N r i j) C.closedBox)
    (h : ∀ i j, IntegrableOn (fun r => M r i j) C.box) : IntegrableOn (fun r => frob (M r) (N r)) C.box := by
  simp only [frob, mul_comm (M _ _ _)]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrableOn_mul (hN i j) (h i j)

theorem frob_sub (M M' S : Mat3) : frob (M - M') S = frob M S - frob M' S := by
  simp only [frob, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

section Square

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {F G : α → Vec3}

theorem memLp_of_dot (hF : AEStronglyMeasurable F μ) (h : Integrable (fun x => F x ⬝ᵥ F x) μ) : MemLp F 2 μ := by
  have h1 : ∫⁻ x, ENNReal.ofReal (eucl (F x) ^ 2) ∂μ < ⊤ := by
    simp only [← dot_self_eq_eucl_sq]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => dot_self_nonneg (F x))).mp h.2
  have h2 := (Trace.eLpNorm_sq_le hF).trans_lt h1
  have h3 : eLpNorm F 2 μ < ⊤ := (ENNReal.pow_lt_top_iff.mp h2).resolve_right two_ne_zero
  exact h3

theorem memLp_apply (hF : MemLp F 2 μ) (i : Fin 3) : MemLp (fun x => F x i) 2 μ :=
  hF.continuousLinearMap_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)

theorem integrable_apply_mul (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) (i j : Fin 3) :
    Integrable (fun x => F x i * G x j) μ :=
  (memLp_apply hF i).integrable_mul (memLp_apply hG j)

theorem integrable_maxwell (hF : MemLp F 2 μ) (i j : Fin 3) : Integrable (fun x => maxwellStress (F x) i j) μ := by
  simp only [maxwellStress_apply]
  exact ((integrable_apply_mul hF hF i j).sub (((integrable_finsetSum _ fun k _ =>
    integrable_apply_mul hF hF k k).const_mul _).mul_const _)).const_mul _

end Square

/-! ## Slices of the box -/

/-- The box is the product of the heights and the base, up to a null set. -/
theorem lift_measurePreserving (C : Cutout) : MeasurePreserving (fun y : ℝ × (Fin 2 → ℝ) => lift y.2 y.1)
    ((volume.restrict (Ioo 0 C.H)).prod (volume.restrict C.base)) (volume.restrict C.box) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have hinv (y : ℝ × (Fin 2 → ℝ)) : e.symm y = lift y.2 y.1 := by
    ext i
    fin_cases i <;> rfl
  have hs : (e.symm : ℝ × (Fin 2 → ℝ) → Vec3) = fun y => lift y.2 y.1 := funext hinv
  have h1 := (he.symm e).restrict_preimage (box_measurable C)
  rw [hs] at h1
  have hpre : (fun y : ℝ × (Fin 2 → ℝ) => lift y.2 y.1) ⁻¹' C.box =
      Ioo 0 C.H ×ˢ (Set.pi univ fun i => Ioo (C.lo i) (C.hi i)) := by
    ext y
    constructor
    · intro h
      refine ⟨h 2 (mem_univ _), fun i _ => ?_⟩
      fin_cases i
      · exact h 0 (mem_univ _)
      · exact h 1 (mem_univ _)
    · rintro ⟨h2, h⟩ i -
      fin_cases i
      · exact h 0 (mem_univ _)
      · exact h 1 (mem_univ _)
      · exact h2
  rw [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
  have hb : (volume.restrict (Set.pi univ fun i => Ioo (C.lo i) (C.hi i)) : Measure (Fin 2 → ℝ)) =
      volume.restrict C.base := Measure.restrict_congr_set Measure.univ_pi_Ioo_ae_eq_Icc
  rwa [hb] at h1

theorem eventually_slice {P : ℝ → Prop} {H : ℝ} (hH : 0 < H) (h : ∀ᵐ z ∂volume.restrict (Ioo 0 H), P z) :
    ∀ᶠ z in toPhotosphere, P z := by
  have h1 : ∀ᶠ z in toPhotosphere, z ∈ Ioo 0 H → P z :=
    Eventually.filter_mono inf_le_right ((ae_restrict_iff' measurableSet_Ioo).mp h)
  have h2 : ∀ᶠ z in toPhotosphere, z ∈ Ioo 0 H := Eventually.filter_mono inf_le_left (Ioo_mem_nhdsGT hH)
  filter_upwards [h1, h2] with z hz hz'
  exact hz hz'

theorem slice_measurable {E : Type*} [TopologicalSpace E] {F : Vec3 → E}
    (hF : AEStronglyMeasurable F (volume.restrict C.box)) :
    ∀ᶠ z in toPhotosphere, AEStronglyMeasurable (fun s => F (lift s z)) (volume.restrict C.base) :=
  eventually_slice C.H_pos (hF.comp_measurePreserving (lift_measurePreserving C)).prodMk_left

theorem slice_integrable {f : Vec3 → ℝ} (hf : IntegrableOn f C.box) :
    ∀ᶠ z in toPhotosphere, IntegrableOn (fun s => f (lift s z)) C.base :=
  eventually_slice C.H_pos ((lift_measurePreserving C).integrable_comp_of_integrable hf).prod_right_ae

/-- The boundary values of a field with finite energy in the box are square-integrable. -/
theorem memLp_trace {F : Vec3 → Vec3} {F₀ : (Fin 2 → ℝ) → Vec3} (hF : AEStronglyMeasurable F (volume.restrict C.box))
    (h : IntegrableOn (fun r => F r ⬝ᵥ F r) C.box) (htr : HasTrace C.base F F₀) :
    MemLp F₀ 2 (volume.restrict C.base) := by
  have hm := slice_measurable hF
  have h1 := (Trace.eLpNorm_of_hasTrace htr hm).eventually (gt_mem_nhds (show (0 : ENNReal) < 1 by norm_num))
  obtain ⟨z, hz, hzi, hz1⟩ := (hm.and ((slice_integrable h).and h1)).exists
  have h2 : MemLp (fun s => F (lift s z)) 2 (volume.restrict C.base) := memLp_of_dot hz hzi
  have h3 : MemLp (fun s => F (lift s z) - F₀ s) 2 (volume.restrict C.base) := hz1.trans ENNReal.one_lt_top
  have h4 := h2.sub h3
  refine h4.congr_norm htr.1 (Eventually.of_forall fun s => ?_)
  simp

/-- The potential field of the cutout is square-integrable in the box. -/
theorem memLp_pot (h : MemLp (fun s => Bobs s 2) 2 (volume.restrict C.base)) :
    MemLp (C.pot Bobs) 2 (volume.restrict C.box) := by
  have hfin : IsFiniteMeasure (volume.restrict C.base) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_Icc : IsCompact C.base).measure_lt_top⟩
  have hi : IntegrableOn (fun s => Bobs s 2) C.base := h.integrable (by norm_num)
  have hc : ContinuousOn (C.pot Bobs) C.box := fun r hr =>
    (Trace.potFieldOn_continuousAt hi (hr 2 (mem_univ _)).1).continuousWithinAt
  exact memLp_of_dot (hc.aestronglyMeasurable (box_measurable C)) (cutout_trace C h).2.2

theorem memLp_potTrace (h : MemLp (fun s => Bobs s 2) 2 (volume.restrict C.base)) :
    MemLp (C.potTrace Bobs) 2 (volume.restrict C.base) :=
  memLp_trace (memLp_pot h).aestronglyMeasurable (cutout_trace C h).2.2 (cutout_trace C h).1

/-! ## The stress of a steady flow -/

theorem stress_symm (b w : Vec3) (c : ℝ) : (maxwellStress b - c • vecMulVec w w).IsSymm := by
  simp only [IsSymm, transpose_sub, transpose_smul, transpose_vecMulVec, (maxwellSymm _).eq]

theorem abs_mul_le_dot (x : Vec3) (i j : Fin 3) : |x i * x j| ≤ x ⬝ᵥ x := by
  have h (i : Fin 3) : x i * x i ≤ x ⬝ᵥ x :=
    Finset.single_le_sum (f := fun k => x k * x k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [abs_le]
  constructor <;> nlinarith [h i, h j, sq_nonneg (x i + x j), sq_nonneg (x i - x j)]

theorem memLp_field (h : C.IsFlow g B v p ρ Bobs) : MemLp B 2 (volume.restrict C.box) :=
  memLp_of_dot h.measurable.1 h.finite_energy

/-- The observed field of a steady flow is square-integrable. -/
theorem memLp_obs (h : C.IsFlow g B v p ρ Bobs) : MemLp Bobs 2 (volume.restrict C.base) :=
  memLp_trace h.measurable.1 h.finite_energy h.trace

theorem integrable_momentum (h : C.IsFlow g B v p ρ Bobs) (i j : Fin 3) :
    IntegrableOn (fun r => ρ r * (v r i * v r j)) C.box := by
  have hv (i : Fin 3) : AEStronglyMeasurable (fun r => v r i) (volume.restrict C.box) :=
    (continuous_apply i).comp_aestronglyMeasurable h.measurable.2.1
  refine Integrable.mono' h.finite_kinetic (h.measurable.2.2.mul ((hv i).mul (hv j))) ?_
  filter_upwards [ae_restrict_mem (box_measurable C)] with r hr
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.density_nonneg r hr)]
  exact mul_le_mul_of_nonneg_left (abs_mul_le_dot _ _ _) (h.density_nonneg r hr)

/-- The entries `x-z` and `y-z` of the stress of a steady flow have the boundary values of the magnetic stress. -/
theorem stress_trace (h : C.IsFlow g B v p ρ Bobs) {i : Fin 3} (hi : i ≠ 2) :
    AEStronglyMeasurable (fun s => maxwellStress (Bobs s) i 2) (volume.restrict C.base) ∧
      Tendsto (fun z => ∫⁻ s in C.base, ENNReal.ofReal
        |(maxwellStress (B (lift s z)) - ρ (lift s z) • vecMulVec (v (lift s z)) (v (lift s z))) i 2 -
          maxwellStress (Bobs s) i 2|) toPhotosphere (𝓝 0) := by
  have hobs := memLp_obs h
  have hS : MeasurableSet C.base := measurableSet_Icc
  obtain ⟨-, ht⟩ := HasTrace.vecMulVec hS h.trace hobs i 2
  have hc : (0 : ℝ) ≤ 1 / (4 * π) := by positivity
  have hent (b : Vec3) : maxwellStress b i 2 = 1 / (4 * π) * (b i * b 2) := by
    simp [maxwellStress_apply, hi]
  refine ⟨(integrable_maxwell hobs i 2).aestronglyMeasurable, ?_⟩
  have h0 := (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 / (4 * π))) ht (Or.inr ENNReal.ofReal_ne_top)).add
    (h.no_flux i hi)
  rw [mul_zero, add_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [slice_measurable h.measurable.1] with z hz
  have hcomp {F : (Fin 2 → ℝ) → Vec3} (hF : AEStronglyMeasurable F (volume.restrict C.base)) (k : Fin 3) :
      AEStronglyMeasurable (fun s => F s k) (volume.restrict C.base) :=
    (continuous_apply k).comp_aestronglyMeasurable hF
  have hd : AEMeasurable (fun s => B (lift s z) i * B (lift s z) 2 - Bobs s i * Bobs s 2) (volume.restrict C.base) :=
    (((hcomp hz i).mul (hcomp hz 2)).sub ((hcomp hobs.aestronglyMeasurable i).mul
      (hcomp hobs.aestronglyMeasurable 2))).aemeasurable
  have hm : AEMeasurable (fun s => ENNReal.ofReal (1 / (4 * π)) *
      ENNReal.ofReal |B (lift s z) i * B (lift s z) 2 - Bobs s i * Bobs s 2|) (volume.restrict C.base) :=
    (continuous_abs.measurable.comp_aemeasurable hd).ennreal_ofReal.const_mul _
  simp only [vecMulVec_apply]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left' hm]
  refine lintegral_mono fun s => ?_
  rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Matrix.sub_apply, Matrix.smul_apply, hent, hent, vecMulVec_apply, smul_eq_mul]
  calc
    _ = |1 / (4 * π) * (B (lift s z) i * B (lift s z) 2 - Bobs s i * Bobs s 2) -
          ρ (lift s z) * v (lift s z) i * v (lift s z) 2| := by congr 1; ring
    _ ≤ _ := by
      refine (abs_sub _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_of_nonneg hc]

/-! ## The identity of a steady flow -/

theorem integrable_boundary (hψ : ContDiff ℝ 2 ψ) {F₀ : (Fin 2 → ℝ) → Vec3}
    (h : MemLp F₀ 2 (volume.restrict C.base)) :
    IntegrableOn (fun s => testField ψ (photo s) ⬝ᵥ (maxwellStress (F₀ s) *ᵥ zhat)) C.base := by
  have hphoto : Continuous photo := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [photo] <;> fun_prop
  have hw (i : Fin 3) : Continuous fun s => testField ψ (photo s) i :=
    (continuous_apply i).comp ((testField_contDiff hψ).continuous.comp hphoto)
  have he (T : Mat3) (w : Vec3) : w ⬝ᵥ (T *ᵥ zhat) = ∑ i, w i * T i 2 := by
    simp [dotProduct, mulVec, zhat, Fin.sum_univ_three]
  simp only [he]
  exact integrable_finsetSum _ fun i _ =>
    IntegrableOn.continuousOn_mul (hw i).continuousOn (integrable_maxwell h i 2) isCompact_Icc

/-- The identity of Theorem 2A for a steady flow. The momentum flux adds the last term. -/
theorem flow_identity (h : C.IsFlow g B v p ρ Bobs) (hψ : C.IsTest ψ) :
    IntegrableOn (fun r => 1 / (2 * π) * ((B r - C.pot Bobs r) ⬝ᵥ (strain ψ r *ᵥ C.pot Bobs r)) +
        1 / (4 * π) * ((B r - C.pot Bobs r) ⬝ᵥ (strain ψ r *ᵥ (B r - C.pot Bobs r)))) C.box ∧
      IntegrableOn (fun r => ρ r * (v r ⬝ᵥ (strain ψ r *ᵥ v r))) C.box ∧
      C.shear Bobs ψ = -(∫ r in C.box,
        (1 / (2 * π) * ((B r - C.pot Bobs r) ⬝ᵥ (strain ψ r *ᵥ C.pot Bobs r)) +
          1 / (4 * π) * ((B r - C.pot Bobs r) ⬝ᵥ (strain ψ r *ᵥ (B r - C.pot Bobs r))))) +
        ∫ r in C.box, ρ r * (v r ⬝ᵥ (strain ψ r *ᵥ v r)) := by
  have hobs := memLp_obs h
  have hz := memLp_apply hobs 2
  have hB := memLp_field h
  have hP := memLp_pot hz
  have hb : MemLp (fun r => B r - C.pot Bobs r) 2 (volume.restrict C.box) := hB.sub hP
  have hS (i j : Fin 3) : ContinuousOn (fun r => strain ψ r i j) C.closedBox :=
    (strain_entry_continuous hψ.contDiff i j).continuousOn
  have hsrc : IntegrableOn (fun r => 1 / (2 * π) * ((B r - C.pot Bobs r) ⬝ᵥ (strain ψ r *ᵥ C.pot Bobs r)) +
      1 / (4 * π) * ((B r - C.pot Bobs r) ⬝ᵥ (strain ψ r *ᵥ (B r - C.pot Bobs r)))) C.box :=
    ((integrableOn_quad hS (integrable_apply_mul hb hP)).const_mul _).add
      ((integrableOn_quad hS (integrable_apply_mul hb hb)).const_mul _)
  have hflow : IntegrableOn (fun r => ρ r * (v r ⬝ᵥ (strain ψ r *ᵥ v r))) C.box := by
    have h1 := integrableOn_quad (x := fun r => ρ r • v r) (y := v) hS fun i j => by
      simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using integrable_momentum h i j
    simpa only [smul_dotProduct, smul_eq_mul] using h1
  have hM (i j : Fin 3) : IntegrableOn (fun r => (maxwellStress (B r) - ρ r • vecMulVec (v r) (v r)) i j) C.box := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    exact (integrable_maxwell hB i j).sub (integrable_momentum h i j)
  have h1 := box_identity C (M := fun r => maxwellStress (B r) - ρ r • vecMulVec (v r) (v r))
    (M₀ := fun s => maxwellStress (Bobs s)) (fun r => stress_symm _ _ _) hM h.pressure h.balanced.balance
    (fun i hi => stress_trace h hi) hψ
  have h2 := pot_identity C hz hψ
  have hvol : ∫ r in C.box, frob (maxwellStress (B r) - ρ r • vecMulVec (v r) (v r)) (strain ψ r) -
      frob (maxwellStress (C.pot Bobs r)) (strain ψ r) =
      ∫ r in C.box, (1 / (2 * π) * ((B r - C.pot Bobs r) ⬝ᵥ (strain ψ r *ᵥ C.pot Bobs r)) +
          1 / (4 * π) * ((B r - C.pot Bobs r) ⬝ᵥ (strain ψ r *ᵥ (B r - C.pot Bobs r)))) -
        ρ r * (v r ⬝ᵥ (strain ψ r *ᵥ v r)) := by
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    have h3 := flowFrob (C.pot Bobs r) (B r - C.pot Bobs r) (v r) (ρ r) 0 (strain ψ r) (strain_symm ψ r)
      (strain_trace hψ.contDiff r)
    rw [add_sub_cancel, zero_smul, sub_zero, frob_sub] at h3
    exact h3
  rw [integral_sub (integrableOn_frob hS hM) (integrableOn_frob hS (integrable_maxwell hP)),
    integral_sub hsrc hflow, h1, h2] at hvol
  have hbdry : ∫ s in C.base, testField ψ (photo s) ⬝ᵥ (maxwellStress (Bobs s) *ᵥ zhat) -
      testField ψ (photo s) ⬝ᵥ (maxwellStress (C.potTrace Bobs s) *ᵥ zhat) = C.shear Bobs ψ := by
    rw [Cutout.shear, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [(cutout_trace C hz).2.1] with s hs
    have h3 := flowBoundary (C.potTrace Bobs s) (Bobs s - C.potTrace Bobs s) 0 (testField ψ (photo s)) 0 0
      (by simp [hs]) rfl rfl
    rw [add_sub_cancel, zero_smul, zero_smul, sub_zero, sub_zero, sub_mulVec, dotProduct_sub] at h3
    rw [h3]
    have hw : testField ψ (photo s) 2 = 0 := rfl
    simp only [dotProduct, Fin.sum_univ_three, hw, Pi.sub_apply, hs]
    ring
  rw [integral_sub (integrable_boundary hψ.contDiff hobs) (integrable_boundary hψ.contDiff (memLp_potTrace hz))] at hbdry
  exact ⟨hsrc, hflow, by linarith⟩

/-! ## The density of the Schur complement -/

theorem continuousOn_sandwich {S N : Vec3 → Mat3} {K : Set Vec3} (hS : ContinuousOn S K) (hN : ContinuousOn N K) :
    ContinuousOn (fun r => S r * N r * S r) K := by
  rw [continuousOn_iff_continuous_domRestrict] at hS hN ⊢
  exact (hS.matrix_mul hN).matrix_mul hS

theorem continuousOn_inv {A : Vec3 → Mat3} {K : Set Vec3} (hA : Continuous A) (h : ∀ r ∈ K, (A r).PosDef) :
    ContinuousOn (fun r => (A r)⁻¹) K := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (hA.matrix_det.continuousOn.inv₀ fun r hr => (h r hr).det_pos.ne').smul hA.matrix_adjugate.continuousOn

theorem sandwich_quad {S : Mat3} (hS : S.IsSymm) (N : Mat3) (x : Vec3) :
    x ⬝ᵥ ((S * N * S) *ᵥ x) = (S *ᵥ x) ⬝ᵥ (N *ᵥ (S *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hS.eq]

/-- The integrand of equation (10) is integrable for every square-integrable vertical field. -/
theorem schurDensity_integrable (h : MemLp (fun s => Bobs s 2) 2 (volume.restrict C.base)) (hψ : C.IsSchur ψ) :
    IntegrableOn (C.schurDensity Bobs ψ) C.box := by
  have hc := strain_continuous hψ.1.contDiff
  have hA : Continuous fun r => 1 + (2 : ℝ) • strain ψ r := continuous_const.add (hc.const_smul (2 : ℝ))
  have hN := continuousOn_sandwich hc.continuousOn (continuousOn_inv hA hψ.2)
  have hP := memLp_pot h
  have hNe (i j : Fin 3) := (continuous_apply_apply i j).comp_continuousOn hN
  have h2 := integrableOn_quad hNe (integrable_apply_mul hP hP)
  refine h2.congr (Eventually.of_forall fun r => ?_)
  exact sandwich_quad (strain_symm ψ r) _ _

theorem kineticEnergy_nonneg (h : C.IsFlow g B v p ρ Bobs) : 0 ≤ C.kineticEnergy v ρ :=
  mul_nonneg (by norm_num) (setIntegral_nonneg (box_measurable C) fun r hr =>
    mul_nonneg (h.density_nonneg r hr) (dot_self_nonneg _))

end Flow

/-- **Theorem 2C.** For every steady flow in the cutout with `ρ ≥ 0`, finite magnetic and kinetic energy, a locally integrable
mass flux, an integrable pressure and no horizontal momentum flux through `Σ₀`, and for every `w` in `𝒞_Schur`:
`Ẽ_free(Ω_B) + 2 ‖S_w‖ E_kin(Ω_B) ≥ 𝒥(w)`. Here `‖S_w‖ < 1`, so `Ẽ_free(Ω_B) + 2 E_kin(Ω_B) ≥ 𝒥(w)`. -/
theorem flow_bound (h : C.IsFlow g B v p ρ Bobs) (hψ : C.IsSchur ψ) :
    C.schurBound Bobs ψ ≤ C.freeEnergy B Bobs + 2 * C.strainNorm ψ * C.kineticEnergy v ρ ∧
      C.strainNorm ψ < 1 ∧ C.schurBound Bobs ψ ≤ C.freeEnergy B Bobs + 2 * C.kineticEnergy v ρ := by
  obtain ⟨hs1, hs⟩ := Flow.strainNorm_spec hψ
  have hE := Flow.kineticEnergy_nonneg h
  have hm := Flow.box_measurable C
  have hz := Flow.memLp_apply (Flow.memLp_obs h) 2
  have hb : MemLp (fun r => B r - C.pot Bobs r) 2 (volume.restrict C.box) :=
    (Flow.memLp_field h).sub (Flow.memLp_pot hz)
  have hbb := integrable_dot_self hb
  have hD := Flow.schurDensity_integrable hz hψ
  obtain ⟨hsrc, hflow, hid⟩ := Flow.flow_identity h hψ.1
  have h1 := setIntegral_mono_on (hD.const_mul (-(1 / (2 * π)))) ((hbb.const_mul (1 / (8 * π))).add hsrc) hm
    fun r hr => (thm2B_pointwise_proof (strain ψ r) (Flow.strain_symm ψ r) (hψ.2 r (Flow.box_subset C hr))
      (B r - C.pot Bobs r) (C.pot Bobs r)).trans_eq (add_assoc _ _ _)
  have h2 := setIntegral_mono_on hflow (h.finite_kinetic.const_mul (C.strainNorm ψ)) hm fun r hr => calc
    _ ≤ ρ r * (C.strainNorm ψ * (v r ⬝ᵥ v r)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hs r hr (v r))) (h.density_nonneg r hr)
    _ = _ := mul_left_comm _ _ _
  rw [integral_add' (hbb.const_mul _) hsrc, integral_const_mul, integral_const_mul] at h1
  rw [integral_const_mul] at h2
  have hmain : C.schurBound Bobs ψ ≤ C.freeEnergy B Bobs + 2 * C.strainNorm ψ * C.kineticEnergy v ρ := by
    unfold Cutout.schurBound Cutout.freeEnergy energy Cutout.kineticEnergy
    linarith
  refine ⟨hmain, hs1, hmain.trans ?_⟩
  linarith [mul_le_mul_of_nonneg_right hs1.le hE]

end SolarMHSVirial

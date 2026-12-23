-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs
public import SolarMHSVirial.Main.Trace
public import SolarMHSVirial.Main.BoxIdentity
public import SolarMHSVirial.Proofs.Harmonic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
# Theorem 2A (1): the identity without pressure and gravity
-/

namespace SolarMHSVirial

open Matrix Real MeasureTheory Set Filter Topology

variable {C : Cutout} {g : ℝ → ℝ} {B : Vec3 → Vec3} {p ρ : Vec3 → ℝ} {Bobs : (Fin 2 → ℝ) → Vec3} {ψ : Vec3 → ℝ}

namespace WeakIdentity

open PotentialField

/-! ## Square-integrable fields -/

/-- A measurable field with integrable square is in `L²`. -/
theorem memLp_of_dot {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → Vec3}
    (hF : AEStronglyMeasurable F μ) (hi : Integrable (fun x => F x ⬝ᵥ F x) μ) : MemLp F 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm hF]
  refine hi.mono' (hF.norm.pow 2) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← sqEucl]
  exact pow_le_pow_left₀ (norm_nonneg _) (normBound _) 2

theorem memLp_coord {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → Vec3} (hF : MemLp F 2 μ) (i : Fin 3) :
    MemLp (fun x => F x i) 2 μ :=
  hF.continuousLinearMap_comp (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)

theorem integrable_coord_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {F G : α → Vec3} (hF : MemLp F 2 μ)
    (hG : MemLp G 2 μ) (i j : Fin 3) : Integrable (fun x => F x i * G x j) μ :=
  (memLp_coord hF i).integrable_mul (memLp_coord hG j)

/-- The Maxwell stress of a square-integrable field is integrable. -/
theorem integrable_maxwellStress {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → Vec3} (hF : MemLp F 2 μ)
    (i j : Fin 3) : Integrable (fun x => maxwellStress (F x) i j) μ := by
  simp only [maxwellStress, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, vecMulVec_apply]
  exact ((integrable_coord_mul hF hF i j).sub (((memLpDot hF hF).const_mul _).mul_const _)).const_mul _

theorem maxwellStress_isSymm (b : Vec3) : (maxwellStress b).IsSymm := by
  ext i j
  simp only [maxwellStress, Matrix.transpose_apply, Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply,
    Matrix.one_apply, mul_comm (b i) (b j), eq_comm (a := i)]

theorem maxwellStress_off (b : Vec3) {i : Fin 3} (hi : i ≠ 2) : maxwellStress b i 2 = 1 / (4 * π) * vecMulVec b b i 2 := by
  simp [maxwellStress, hi]

/-- The traction of a horizontal field on a horizontal plane. -/
theorem traction (w b : Vec3) (hw : w 2 = 0) :
    w ⬝ᵥ (maxwellStress b *ᵥ zhat) = 1 / (4 * π) * ((w ⬝ᵥ b) * b 2) := by
  simp [maxwellStress, dotProduct, mulVec, zhat, Fin.sum_univ_three, vecMulVec_apply, Matrix.one_apply, hw]
  ring

/-! ## Horizontal slices of the box -/

/-- The box is the product of the heights and the base. -/
theorem slice_measurePreserving (C : Cutout) : MeasurePreserving (fun q : ℝ × (Fin 2 → ℝ) => lift q.2 q.1)
    ((volume.restrict (Ioo 0 C.H)).prod (volume.restrict C.base)) (volume.restrict C.box) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have hfun : (fun q : ℝ × (Fin 2 → ℝ) => lift q.2 q.1) = e.symm := by
    funext q
    ext i
    fin_cases i <;> rfl
  have hbm : MeasurableSet C.box := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hbase : volume.restrict C.base = volume.restrict (Set.pi univ fun i => Ioo (C.lo i) (C.hi i)) := by
    refine Measure.restrict_congr_set ?_
    rw [volume_pi]
    exact Measure.univ_pi_Ioo_ae_eq_Icc.symm
  have hpre : (fun q : ℝ × (Fin 2 → ℝ) => lift q.2 q.1) ⁻¹' C.box =
      Ioo 0 C.H ×ˢ Set.pi univ fun i => Ioo (C.lo i) (C.hi i) := by
    ext q
    simp [Cutout.box, openBox, lift, Fin.forall_fin_succ, Set.mem_pi]
    tauto
  rw [hbase, Measure.prod_restrict, ← hpre, ← Measure.volume_eq_prod]
  rw [hfun]
  exact he.symm.restrict_preimage hbm

/-- A property of almost every height in the box holds eventually on the way to the photosphere. -/
theorem eventually_of_ae {H : ℝ} (hH : 0 < H) {P : ℝ → Prop} (h : ∀ᵐ z ∂volume.restrict (Ioo 0 H), P z) :
    ∀ᶠ z in toPhotosphere, P z := by
  have h1 : ∀ᶠ z in toPhotosphere, z ∈ Ioo 0 H := mem_inf_of_left (Ioo_mem_nhdsGT hH)
  have h2 : ∀ᶠ z in toPhotosphere, z ∈ Ioo 0 H → P z := mem_inf_of_right ((ae_restrict_iff' measurableSet_Ioo).mp h)
  filter_upwards [h1, h2] with z hz hP using hP hz

/-- Almost every slice of a measurable field is measurable. -/
theorem slice_measurable {F : Vec3 → Vec3} (hF : AEStronglyMeasurable F (volume.restrict C.box)) :
    ∀ᶠ z in toPhotosphere, AEStronglyMeasurable (fun s => F (lift s z)) (volume.restrict C.base) :=
  eventually_of_ae C.H_pos (hF.comp_measurePreserving (slice_measurePreserving C)).prodMk_left

/-- Almost every slice of a square-integrable field is square-integrable. -/
theorem slice_memLp {F : Vec3 → Vec3} (hF : AEStronglyMeasurable F (volume.restrict C.box))
    (hi : IntegrableOn (fun r => F r ⬝ᵥ F r) C.box) :
    ∀ᶠ z in toPhotosphere, MemLp (fun s => F (lift s z)) 2 (volume.restrict C.base) := by
  have h := eventually_of_ae C.H_pos
    ((slice_measurePreserving C).integrable_comp_of_integrable hi).prod_right_ae
  filter_upwards [slice_measurable hF, h] with z hz hz2 using memLp_of_dot hz hz2

/-- The boundary values of a field with finite energy in the box are square-integrable. -/
theorem memLp_trace {F : Vec3 → Vec3} {F₀ : (Fin 2 → ℝ) → Vec3} (hF : AEStronglyMeasurable F (volume.restrict C.box))
    (hi : IntegrableOn (fun r => F r ⬝ᵥ F r) C.box) (h : HasTrace C.base F F₀) :
    MemLp F₀ 2 (volume.restrict C.base) := by
  have h1 := (Trace.eLpNorm_of_hasTrace h (slice_measurable hF)).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨z, hz, hzL⟩ := (h1.and (slice_memLp hF hi)).exists
  have hd : MemLp (fun s => F (lift s z) - F₀ s) 2 (volume.restrict C.base) := by
    exact hz.trans ENNReal.one_lt_top
  have := hzL.sub hd
  refine this.congr_norm h.1 (Eventually.of_forall fun s => ?_)
  simp

end WeakIdentity

/-- The observed field is square-integrable. -/
theorem Cutout.IsEquilibrium.memLp_obs (h : C.IsEquilibrium g B p ρ Bobs) : MemLp Bobs 2 (volume.restrict C.base) :=
  WeakIdentity.memLp_trace h.mhs.measurable h.finite_energy h.trace

namespace WeakIdentity

open PotentialField

/-- The product estimate `|a b - a₀ b₀| ≤ (1 + 1/ε) |d|² + ε |v₀|²` for two components of `v = v₀ + d`. -/
theorem product_diff_le (v v₀ : Vec3) {ε : ℝ} (hε : 0 < ε) (i j : Fin 3) :
    |v i * v j - v₀ i * v₀ j| ≤ ε * eucl v₀ ^ 2 + (1 + 1 / ε) * eucl (v - v₀) ^ 2 := by
  have h1 := coordBound (v - v₀) i
  have h2 := coordBound (v - v₀) j
  have h3 := coordBound v₀ i
  have h4 := coordBound v₀ j
  have hd : 0 ≤ eucl (v - v₀) := Real.sqrt_nonneg _
  have h0 : 0 ≤ eucl v₀ := Real.sqrt_nonneg _
  have he : v i * v j - v₀ i * v₀ j = (v - v₀) i * (v - v₀) j + (v - v₀) i * v₀ j + v₀ i * (v - v₀) j := by
    simp only [Pi.sub_apply]
    ring
  have hy : 2 * (eucl v₀ * eucl (v - v₀)) ≤ ε * eucl v₀ ^ 2 + 1 / ε * eucl (v - v₀) ^ 2 := by
    have := sq_nonneg (ε * eucl v₀ - eucl (v - v₀))
    have h5 : 0 ≤ (ε * eucl v₀ - eucl (v - v₀)) ^ 2 / ε := by positivity
    have h6 : (ε * eucl v₀ - eucl (v - v₀)) ^ 2 / ε =
        ε * eucl v₀ ^ 2 - 2 * (eucl v₀ * eucl (v - v₀)) + 1 / ε * eucl (v - v₀) ^ 2 := by
      field_simp
      ring
    linarith
  calc
    _ ≤ |(v - v₀) i * (v - v₀) j| + |(v - v₀) i * v₀ j| + |v₀ i * (v - v₀) j| := by
      rw [he]
      exact abs_add_three _ _ _
    _ ≤ eucl (v - v₀) * eucl (v - v₀) + eucl (v - v₀) * eucl v₀ + eucl v₀ * eucl (v - v₀) := by
      simp only [abs_mul]
      gcongr
    _ ≤ _ := by linarith

end WeakIdentity

/-- The product `F Fᵀ` has the boundary values `F₀ F₀ᵀ` in `L¹`. -/
theorem HasTrace.vecMulVec {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S) {F : Vec3 → Vec3} {F₀ : (Fin 2 → ℝ) → Vec3}
    (h : HasTrace S F F₀) (h₀ : MemLp F₀ 2 (volume.restrict S)) :
    HasStressTrace S (fun r => vecMulVec (F r) (F r)) fun s => vecMulVec (F₀ s) (F₀ s) := by
  have _ := hS
  intro i j
  simp only [vecMulVec_apply]
  refine ⟨(WeakIdentity.integrable_coord_mul h₀ h₀ i j).aestronglyMeasurable, ?_⟩
  have hfin : ∫⁻ s in S, ENNReal.ofReal (eucl (F₀ s) ^ 2) ≠ ⊤ :=
    ((Trace.lintegral_eucl_le F₀).trans_lt
      (ENNReal.mul_lt_top (by norm_num) (ENNReal.pow_lt_top h₀.eLpNorm_lt_top))).ne
  have hm : AEMeasurable (fun s => ENNReal.ofReal (eucl (F₀ s) ^ 2)) (volume.restrict S) :=
    ((PotentialField.euclContinuous.comp_aestronglyMeasurable h.1).pow 2).aemeasurable.ennreal_ofReal
  have hle (ε : ℝ) (hε : 0 < ε) (z : ℝ) :
      ∫⁻ s in S, ENNReal.ofReal |F (lift s z) i * F (lift s z) j - F₀ s i * F₀ s j| ≤
        ENNReal.ofReal ε * (∫⁻ s in S, ENNReal.ofReal (eucl (F₀ s) ^ 2)) +
          ENNReal.ofReal (1 + 1 / ε) * ∫⁻ s in S, ENNReal.ofReal (eucl (F (lift s z) - F₀ s) ^ 2) := by
    calc
      _ ≤ ∫⁻ s in S, (ENNReal.ofReal ε * ENNReal.ofReal (eucl (F₀ s) ^ 2) +
          ENNReal.ofReal (1 + 1 / ε) * ENNReal.ofReal (eucl (F (lift s z) - F₀ s) ^ 2)) := by
        refine lintegral_mono fun s => ?_
        rw [← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (WeakIdentity.product_diff_le _ _ hε i j)
      _ = _ := by
        rw [lintegral_add_left' (hm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  set A := ∫⁻ s in S, ENNReal.ofReal (eucl (F₀ s) ^ 2) with hA
  refine ENNReal.tendsto_nhds_zero.mpr fun δ hδ => ?_
  obtain ⟨ε, hε, hεA⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε * A < δ := by
    have ht : Tendsto (fun ε : ℝ => ENNReal.ofReal ε * A) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
        have := (ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hfin)
    obtain ⟨ε, h1, h2⟩ := ((ht.eventually (gt_mem_nhds hδ)).and self_mem_nhdsWithin).exists
    exact ⟨ε, h2, h1⟩
  have ht : Tendsto (fun z => ENNReal.ofReal ε * A +
      ENNReal.ofReal (1 + 1 / ε) * ∫⁻ s in S, ENNReal.ofReal (eucl (F (lift s z) - F₀ s) ^ 2)) toPhotosphere
      (𝓝 (ENNReal.ofReal ε * A)) := by
    have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 + 1 / ε)) h.2 (Or.inr ENNReal.ofReal_ne_top)
    simpa using tendsto_const_nhds.add h1
  filter_upwards [ht.eventually (gt_mem_nhds hεA)] with z hz
  exact (hle ε hε z).trans hz.le

namespace WeakIdentity

/-- The traction of the Maxwell stress has its boundary values in `L¹`. -/
theorem stress_trace {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S) {F : Vec3 → Vec3} {F₀ : (Fin 2 → ℝ) → Vec3}
    (h : HasTrace S F F₀) (h₀ : MemLp F₀ 2 (volume.restrict S)) (i : Fin 3) (hi : i ≠ 2) :
    AEStronglyMeasurable (fun s => maxwellStress (F₀ s) i 2) (volume.restrict S) ∧
      Tendsto (fun z => ∫⁻ s in S, ENNReal.ofReal |maxwellStress (F (lift s z)) i 2 - maxwellStress (F₀ s) i 2|)
        toPhotosphere (𝓝 0) := by
  obtain ⟨h1, h2⟩ := h.vecMulVec hS h₀ i 2
  simp only [maxwellStress_off _ hi]
  refine ⟨h1.const_mul _, ?_⟩
  have hc : (0 : ℝ) ≤ 1 / (4 * π) := by positivity
  simp only [← mul_sub, abs_mul, abs_of_nonneg hc, ENNReal.ofReal_mul hc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 / (4 * π))) h2 (Or.inr ENNReal.ofReal_ne_top)

/-! ## The box and the test field -/

theorem isOpen_box (C : Cutout) : IsOpen C.box := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

theorem measurableSet_box (C : Cutout) : MeasurableSet C.box := (isOpen_box C).measurableSet

theorem isCompact_closedBox (C : Cutout) : IsCompact C.closedBox := isCompact_Icc

theorem isCompact_base (C : Cutout) : IsCompact C.base := isCompact_Icc

theorem box_subset (C : Cutout) : C.box ⊆ C.closedBox := fun _ hr =>
  ⟨fun i => (hr i (mem_univ i)).1.le, fun i => (hr i (mem_univ i)).2.le⟩

/-- The faces of the box are null sets. -/
theorem restrict_box (C : Cutout) : volume.restrict C.box = volume.restrict C.closedBox := by
  refine Measure.restrict_congr_set ?_
  rw [volume_pi]
  exact Measure.univ_pi_Ioo_ae_eq_Icc

theorem contDiff_testField (hψ : ContDiff ℝ 2 ψ) : ContDiff ℝ 1 (testField ψ) := by
  have h (v : Vec3) : ContDiff ℝ 1 fun x => fderiv ℝ ψ x v :=
    (hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact (h _).neg
  · exact h _
  · exact contDiff_const

theorem continuous_pd {F : Vec3 → Vec3} (hF : ContDiff ℝ 1 F) (i j : Fin 3) : Continuous fun x => pd F x i j :=
  (continuous_apply i).comp ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)

theorem continuous_symJac {F : Vec3 → Vec3} (hF : ContDiff ℝ 1 F) (i j : Fin 3) :
    Continuous fun x => symJac F x i j :=
  ((continuous_pd hF i j).add (continuous_pd hF j i)).div_const 2

/-- The strain is continuous. -/
theorem continuous_strain (hψ : ContDiff ℝ 2 ψ) : Continuous (strain ψ) :=
  continuous_pi fun i => continuous_pi fun j => continuous_symJac (contDiff_testField hψ) i j

theorem symJac_isSymm (F : Vec3 → Vec3) (x : Vec3) : (symJac F x).IsSymm := by
  ext i j
  simp only [symJac, Matrix.transpose_apply, add_comm]

theorem strain_trace (hψ : ContDiff ℝ 2 ψ) (x : Vec3) : (strain ψ x).trace = 0 := (sec32_strain_proof ψ hψ x).2.1

theorem continuous_photo : Continuous photo := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [photo] <;> fun_prop

/-- The contraction of integrable stresses with the strain is integrable over the box. -/
theorem integrable_frob {M : Vec3 → Mat3} (hM : ∀ i j, IntegrableOn (fun r => M r i j) C.box) (hψ : ContDiff ℝ 2 ψ) :
    IntegrableOn (fun r => frob (M r) (strain ψ r)) C.box := by
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have h := hM i j
  unfold IntegrableOn at h
  rw [restrict_box] at h ⊢
  exact IntegrableOn.mul_continuousOn h (continuous_symJac (contDiff_testField hψ) i j).continuousOn (isCompact_closedBox C)

/-- The boundary products are integrable. -/
theorem integrable_boundary {F G : (Fin 2 → ℝ) → Vec3} (hF : MemLp F 2 (volume.restrict C.base))
    (hG : MemLp G 2 (volume.restrict C.base)) (hψ : ContDiff ℝ 2 ψ) :
    IntegrableOn (fun s => (testField ψ (photo s) ⬝ᵥ F s) * G s 2) C.base := by
  simp only [dotProduct, Finset.sum_mul, mul_assoc]
  refine integrable_finsetSum _ fun i _ => ?_
  have hc : Continuous fun s => testField ψ (photo s) i :=
    (continuous_apply i).comp ((contDiff_testField hψ).continuous.comp continuous_photo)
  exact IntegrableOn.continuousOn_mul hc.continuousOn (integrable_coord_mul hF hG i 2) (isCompact_base C)

/-! ## Integration by parts in the box -/

/-- A function that is continuous on an open set and vanishes off a closed subset is continuous. -/
theorem continuous_of_vanish {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Zero Y] {f : X → Y} {K U : Set X}
    (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContinuousOn f U) (h0 : ∀ x, x ∉ K → f x = 0) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ K
  · exact hf.continuousAt (hU.mem_nhds (hKU hx))
  · have h : f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy using h0 y hy
    exact continuousAt_const.congr h.symm

theorem frob_pd {A : Mat3} (hA : A.IsSymm) (F : Vec3 → Vec3) (x : Vec3) :
    frob A (fun i j => pd F x i j) = frob A (symJac F x) := by
  have h1 : A 1 0 = A 0 1 := hA.apply 0 1
  have h2 : A 2 0 = A 0 2 := hA.apply 0 2
  have h3 : A 2 1 = A 1 2 := hA.apply 1 2
  simp only [frob, symJac, Fin.sum_univ_three, h1, h2, h3]
  ring

/-- A symmetric, differentiable stress without divergence satisfies the weak equation in the box. -/
theorem weakDiv_zero (C : Cutout) {M : Vec3 → Mat3} (hs : ∀ r, (M r).IsSymm)
    (hd : ∀ r ∈ C.box, ∀ i j, DifferentiableAt ℝ (fun y => M y i j) r) (h0 : ∀ r ∈ C.box, divMat M r = 0)
    {φ : Vec3 → Vec3} (hφ : ContDiff ℝ 1 φ) (hsub : tsupport φ ⊆ C.box) :
    ∫ r in C.box, frob (M r) (fun i j => pd φ r i j) = 0 := by
  have hK : IsClosed (tsupport φ) := isClosed_tsupport φ
  have hφ0 : ∀ x, x ∉ tsupport φ → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hφb : ∀ x, x ∉ C.box → φ x = 0 := fun x hx => hφ0 x fun h => hx (hsub h)
  have hS0 : ∀ x, x ∉ tsupport φ → symJac φ x = 0 := fun x hx => by
    ext i j
    simp [symJac, pd, fderiv_of_notMem_tsupport (𝕜 := ℝ) hx]
  have hcM (i j : Fin 3) : ContinuousOn (fun r => M r i j) C.box := fun r hr =>
    (hd r hr i j).continuousAt.continuousWithinAt
  have c1 : Continuous fun x => M x *ᵥ φ x := by
    refine continuous_of_vanish hK (isOpen_box C) hsub ?_ fun x hx => by rw [hφ0 x hx, mulVec_zero]
    refine continuousOn_pi.mpr fun i => ?_
    change ContinuousOn (fun y => ∑ j, M y i j * φ y j) C.box
    exact continuousOn_finsetSum _ fun j _ => (hcM i j).mul ((continuous_apply j).comp hφ.continuous).continuousOn
  have c2 : Continuous fun x => frob (M x) (symJac φ x) := by
    refine continuous_of_vanish hK (isOpen_box C) hsub ?_ fun x hx => by simp [hS0 x hx, frob]
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (hcM i j).mul (continuous_symJac hφ i j).continuousOn
  have hab : (![C.lo 0, C.lo 1, 0] : Vec3) ≤ ![C.hi 0, C.hi 1, C.H] := by
    intro i
    fin_cases i
    · exact (C.lo_lt_hi 0).le
    · exact (C.lo_lt_hi 1).le
    · exact C.H_pos.le
  have hG := boxGreen hab M φ (fun x => frob (M x) (symJac φ x)) (fun _ => 0) (fun x hx => hd x hx)
    (fun x => hφ.differentiable one_ne_zero x) hs (fun x _ hw => hφb x fun hx => ?_) c1.continuousOn
    (c2.continuousOn.integrableOn_compact isCompact_Icc) (fun x hx => by rw [h0 x hx]; simp) (fun x _ hb => ?_)
  · have hz : ∫ x in C.closedBox, frob (M x) (symJac φ x) = 0 := by
      simp only [boxBottomIntegral, integral_zero] at hG
      exact neg_eq_zero.mp hG.symm
    rw [restrict_box, ← hz]
    exact integral_congr_ae (Eventually.of_forall fun x => frob_pd (hs x) φ x)
  · have k0 := hx 0 (mem_univ _)
    have k1 := hx 1 (mem_univ _)
    have k2 := hx 2 (mem_univ _)
    rcases hw with h | h | h | h | h
    · exact absurd h k0.1.ne'
    · exact absurd h k0.2.ne
    · exact absurd h k1.1.ne'
    · exact absurd h k1.2.ne
    · exact absurd h k2.2.ne
  · rw [hφb x fun hx => absurd hb (hx 2 (mem_univ _)).1.ne', zero_dotProduct]

theorem differentiableAt_maxwellStress {F : Vec3 → Vec3} {x : Vec3} (hF : DifferentiableAt ℝ F x) (i j : Fin 3) :
    DifferentiableAt ℝ (fun y => maxwellStress (F y) i j) x := by
  have hc (k : Fin 3) : DifferentiableAt ℝ (fun y => F y k) x := differentiableAt_pi.mp hF k
  have hsq : DifferentiableAt ℝ (fun y => F y ⬝ᵥ F y) x := DifferentiableAt.fun_sum fun k _ => (hc k).mul (hc k)
  simp only [maxwellStress, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, vecMulVec_apply]
  exact (((hc i).mul (hc j)).sub ((hsq.const_mul _).mul_const _)).const_mul _

/-! ## The potential field in the box -/

/-- The potential field of the cutout is square-integrable in the box. -/
theorem memLp_pot (C : Cutout) (h : MemLp (fun s => Bobs s 2) 2 (volume.restrict C.base)) :
    MemLp (C.pot Bobs) 2 (volume.restrict C.box) := by
  have hBz : IntegrableOn (fun s => Bobs s 2) C.base := by
    have : IsFiniteMeasure (volume.restrict C.base) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (isCompact_base C).measure_lt_top⟩
    exact h.integrable one_le_two
  refine memLp_of_dot (ContinuousOn.aestronglyMeasurable (fun r hr => ?_) (measurableSet_box C)) (cutout_trace C h).2.2
  exact (lem0_1_cutout_potential_proof C.base (isCompact_base C).measurableSet _ hBz r
    (hr 2 (mem_univ _)).1).1.continuousAt.continuousWithinAt

/-- The boundary values of the potential field are square-integrable. -/
theorem memLp_potTrace (C : Cutout) (h : MemLp (fun s => Bobs s 2) 2 (volume.restrict C.base)) :
    MemLp (C.potTrace Bobs) 2 (volume.restrict C.base) :=
  memLp_trace (memLp_pot C h).aestronglyMeasurable (cutout_trace C h).2.2 (cutout_trace C h).1

end WeakIdentity

/-- The stress of the potential field of the cutout, tested with a horizontal field. -/
theorem pot_identity (C : Cutout) (h : MemLp (fun s => Bobs s 2) 2 (volume.restrict C.base)) (hψ : C.IsTest ψ) :
    ∫ r in C.box, frob (maxwellStress (C.pot Bobs r)) (strain ψ r) =
      -∫ s in C.base, testField ψ (photo s) ⬝ᵥ (maxwellStress (C.potTrace Bobs s) *ᵥ zhat) := by
  have hm := (WeakIdentity.isCompact_base C).measurableSet
  have hBz : IntegrableOn (fun s => Bobs s 2) C.base := by
    have : IsFiniteMeasure (volume.restrict C.base) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (WeakIdentity.isCompact_base C).measure_lt_top⟩
    exact h.integrable one_le_two
  have hpot (r : Vec3) (hr : r ∈ C.box) := lem0_1_cutout_potential_proof C.base hm _ hBz r (hr 2 (mem_univ _)).1
  refine box_identity C (g := fun _ => 0) (M := fun r => maxwellStress (C.pot Bobs r)) (p := fun _ => 0) (ρ := fun _ => 0)
    (M₀ := fun s => maxwellStress (C.potTrace Bobs s)) (fun _ => WeakIdentity.maxwellStress_isSymm _)
    (WeakIdentity.integrable_maxwellStress (WeakIdentity.memLp_pot C h)) integrableOn_zero ?_
    (WeakIdentity.stress_trace hm (cutout_trace C h).1 (WeakIdentity.memLp_potTrace C h)) hψ
  intro φ hφ _ hsub
  simp only [zero_smul, sub_zero, mul_zero, zero_dotProduct, integral_zero, neg_zero]
  exact WeakIdentity.weakDiv_zero C (fun _ => WeakIdentity.maxwellStress_isSymm _)
    (fun r hr => WeakIdentity.differentiableAt_maxwellStress (hpot r hr).1) (fun r hr => (hpot r hr).2.2.2) hφ hsub

namespace WeakIdentity

/-- The vertical component of the observed field is square-integrable. -/
theorem memLp_vertical (h : C.IsEquilibrium g B p ρ Bobs) : MemLp (fun s => Bobs s 2) 2 (volume.restrict C.base) :=
  memLp_coord h.memLp_obs 2

/-- The field of an equilibrium is square-integrable in the box. -/
theorem memLp_field (h : C.IsEquilibrium g B p ρ Bobs) : MemLp B 2 (volume.restrict C.box) :=
  memLp_of_dot h.mhs.measurable h.finite_energy

/-- The stress of the field itself, tested with a horizontal field. -/
theorem field_identity (h : C.IsEquilibrium g B p ρ Bobs) (hψ : C.IsTest ψ) :
    ∫ r in C.box, frob (maxwellStress (B r)) (strain ψ r) =
      -∫ s in C.base, testField ψ (photo s) ⬝ᵥ (maxwellStress (Bobs s) *ᵥ zhat) :=
  box_identity C (M := fun r => maxwellStress (B r)) (M₀ := fun s => maxwellStress (Bobs s))
    (fun _ => maxwellStress_isSymm _) (integrable_maxwellStress (memLp_field h)) h.pressure h.mhs.balanced.balance
    (stress_trace (isCompact_base C).measurableSet h.trace h.memLp_obs) hψ

/-- The boundary functional is the difference of the two tractions. -/
theorem shear_eq (h : C.IsEquilibrium g B p ρ Bobs) (hψ : C.IsTest ψ) :
    C.shear Bobs ψ = (∫ s in C.base, testField ψ (photo s) ⬝ᵥ (maxwellStress (Bobs s) *ᵥ zhat)) -
      ∫ s in C.base, testField ψ (photo s) ⬝ᵥ (maxwellStress (C.potTrace Bobs s) *ᵥ zhat) := by
  have h2 := (cutout_trace C (memLp_vertical h)).2.1
  have e1 : ∫ s in C.base, testField ψ (photo s) ⬝ᵥ (maxwellStress (C.potTrace Bobs s) *ᵥ zhat) =
      ∫ s in C.base, 1 / (4 * π) * ((testField ψ (photo s) ⬝ᵥ C.potTrace Bobs s) * Bobs s 2) := by
    refine integral_congr_ae ?_
    filter_upwards [h2] with s hs
    rw [traction _ _ rfl, hs]
  have e2 : ∫ s in C.base, testField ψ (photo s) ⬝ᵥ (maxwellStress (Bobs s) *ᵥ zhat) =
      ∫ s in C.base, 1 / (4 * π) * ((testField ψ (photo s) ⬝ᵥ Bobs s) * Bobs s 2) :=
    integral_congr_ae (Eventually.of_forall fun s => traction _ _ rfl)
  have i1 := integrable_boundary h.memLp_obs h.memLp_obs hψ.contDiff
  have i2 := integrable_boundary (memLp_potTrace C (memLp_vertical h)) h.memLp_obs hψ.contDiff
  rw [e1, e2, integral_const_mul, integral_const_mul, ← mul_sub, ← integral_sub i1 i2]
  simp only [Cutout.shear, dotProduct_sub, sub_mul]

/-- The difference of the stresses, contracted with a symmetric matrix without trace. -/
theorem frob_sub (b q : Vec3) {S : Mat3} (hS : S.IsSymm) (ht : S.trace = 0) :
    frob (maxwellStress b) S - frob (maxwellStress q) S =
      1 / (2 * π) * ((b - q) ⬝ᵥ (S *ᵥ q)) + 1 / (4 * π) * ((b - q) ⬝ᵥ (S *ᵥ (b - q))) := by
  obtain ⟨h1, h2, _⟩ := thm2A_contractions_proof q (b - q) S hS ht 0
  have h3 := thm2A_stress_split_proof q (b - q)
  rw [add_sub_cancel] at h3
  rw [← h1, ← h2, h3]
  simp only [frob, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  ring

end WeakIdentity

/-- **Theorem 2A (1).** For every equilibrium with finite energy in the cutout and the observed values on `Σ₀`, with any integrable
pressure and any locally integrable weight `ρ g`, and for every test field: `𝓘(w) = -∫ (b̃ᵀ S_w B_pot/(2π) + b̃ᵀ S_w b̃/(4π))`. Pressure and gravity do not occur. -/
theorem weak_identity (h : C.IsEquilibrium g B p ρ Bobs) (hψ : C.IsTest ψ) :
    C.shear Bobs ψ = -∫ r in C.box,
      (1 / (2 * π) * ((B r - C.pot Bobs r) ⬝ᵥ (strain ψ r *ᵥ C.pot Bobs r)) +
        1 / (4 * π) * ((B r - C.pot Bobs r) ⬝ᵥ (strain ψ r *ᵥ (B r - C.pot Bobs r)))) := by
  have hB := WeakIdentity.field_identity h hψ
  have hP := pot_identity C (WeakIdentity.memLp_vertical h) hψ
  have iB := WeakIdentity.integrable_frob (WeakIdentity.integrable_maxwellStress (WeakIdentity.memLp_field h)) hψ.contDiff
  have iP := WeakIdentity.integrable_frob
    (WeakIdentity.integrable_maxwellStress (WeakIdentity.memLp_pot C (WeakIdentity.memLp_vertical h))) hψ.contDiff
  have hsub : ∫ r in C.box, (1 / (2 * π) * ((B r - C.pot Bobs r) ⬝ᵥ (strain ψ r *ᵥ C.pot Bobs r)) +
        1 / (4 * π) * ((B r - C.pot Bobs r) ⬝ᵥ (strain ψ r *ᵥ (B r - C.pot Bobs r)))) =
      (∫ r in C.box, frob (maxwellStress (B r)) (strain ψ r)) -
        ∫ r in C.box, frob (maxwellStress (C.pot Bobs r)) (strain ψ r) := by
    rw [← integral_sub iB iP]
    exact integral_congr_ae (Eventually.of_forall fun r =>
      (WeakIdentity.frob_sub _ _ (WeakIdentity.symJac_isSymm _ r) (WeakIdentity.strain_trace hψ.contDiff r)).symm)
  rw [hsub, hB, hP, WeakIdentity.shear_eq h hψ]
  ring

end SolarMHSVirial

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Main.Schur
public import SolarMHSVirial.Main.QuadraticBound
public import SolarMHSVirial.Proofs.ShearWitness

public section

/-!
# Theorem 3: the relaxation with pinned boundary stress
-/

namespace SolarMHSVirial

open Matrix Real MeasureTheory Set Filter Topology

variable {C : Cutout} {g : ℝ → ℝ} {B : Vec3 → Vec3} {p ρ : Vec3 → ℝ} {Bobs : (Fin 2 → ℝ) → Vec3}
  {Cov : (Fin 2 → ℝ) → Mat3}

namespace Hierarchy

/-! ## The physical point -/

theorem measurableSet_box (C : Cutout) : MeasurableSet C.box :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem measurableSet_base (C : Cutout) : MeasurableSet C.base := measurableSet_Icc

theorem liftedStress_vecMulVec (b : Vec3) : liftedStress (vecMulVec b b) = maxwellStress b := by
  rw [liftedStress, maxwellStress, trace_vecMulVec]

theorem abs_mul_le_dot (v : Vec3) (i j : Fin 3) : |v i * v j| ≤ v ⬝ᵥ v := by
  have hi (k : Fin 3) : v k * v k ≤ v ⬝ᵥ v :=
    Finset.single_le_sum (f := fun k => v k * v k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ k)
  rw [abs_le]
  constructor <;> nlinarith [hi i, hi j, sq_nonneg (v i - v j), sq_nonneg (v i + v j)]

theorem aesm_apply {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → Vec3} (h : AEStronglyMeasurable F μ)
    (i : Fin 3) : AEStronglyMeasurable (fun x => F x i) μ :=
  (continuous_apply i).comp_aestronglyMeasurable h

theorem integrable_mul_apply {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → Vec3}
    (hm : AEStronglyMeasurable F μ) (h : Integrable (fun x => F x ⬝ᵥ F x) μ) (i j : Fin 3) :
    Integrable (fun x => F x i * F x j) μ :=
  h.mono' ((aesm_apply hm i).mul (aesm_apply hm j)) (Eventually.of_forall fun x => abs_mul_le_dot (F x) i j)

/-- Every objective value of a feasible point is nonnegative. -/
theorem objective_nonneg {Ω : Set Vec3} {S : Set (Fin 2 → ℝ)} {U : (Fin 2 → ℝ) → Vec3 → Mat3 → Prop} {x : ShorPoint}
    (h : x.IsFeasible Ω Ω S g U) (P : Vec3 → Vec3) : 0 ≤ x.objective Ω P := by
  refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
  filter_upwards [h.moment] with r hr
  exact (thm3_objective_nonneg_proof _ _ (P r) hr).2

/-- An equilibrium is a feasible point of the relaxation. -/
theorem physicalPoint_feasible {B₀ : (Fin 2 → ℝ) → Vec3} (h : C.IsEquilibrium g B p ρ B₀)
    {U : (Fin 2 → ℝ) → Vec3 → Mat3 → Prop}
    (hU : ∀ᵐ s ∂volume.restrict C.base, U s (B₀ s) (vecMulVec (B₀ s) (B₀ s))) :
    (physicalPoint B p ρ).IsFeasible C.box C.box C.base g U where
  measurable := h.mhs.measurable
  integrable i j := integrable_mul_apply h.mhs.measurable h.finite_energy i j
  pressure := h.pressure
  moment := Eventually.of_forall fun r => (thm3_physical_proof (B r) 0).1
  divFree := h.mhs.divFree
  balanced := by
    have := h.mhs.balanced
    simpa only [physicalPoint, liftedStress_vecMulVec] using this
  boundary := ⟨B₀, fun s => vecMulVec (B₀ s) (B₀ s), h.trace,
    h.trace.vecMulVec (measurableSet_base C) h.memLp_obs, hU⟩

theorem physicalPoint_objective (D : Set Vec3) (B P : Vec3 → Vec3) (p ρ : Vec3 → ℝ) :
    (physicalPoint B p ρ).objective D P = energy (volume.restrict D) fun r => B r - P r := by
  unfold ShorPoint.objective energy physicalPoint
  simp only [(thm3_physical_proof _ _).2]

end Hierarchy

set_option linter.unusedVariables false in
/-- **Theorem 3 (1)**, the bound, for square-integrable observed values, every noise level `τ ≥ 0` and positive definite
covariances: the objective is not negative on the feasible points. For every equilibrium of the class `K` whose boundary values `B₀` are within the noise of the observed ones,
`E_LB^Shor(Ω_B)` is at most the energy of `B - B_pot^{Σ₀}` in the box, where the reference field belongs to the observed boundary
values. For `τ = 0` this energy is `Ẽ_free(Ω_B)`. -/
theorem shorBound_le (h : MemLp Bobs 2 (volume.restrict C.base)) (hC : ∀ s ∈ C.base, (Cov s).PosDef) (K : Set ShorPoint)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ C.shorBound g Bobs Cov τ K ∧
      ∀ B₀ : (Fin 2 → ℝ) → Vec3, C.IsEquilibrium g B p ρ B₀ → physicalPoint B p ρ ∈ K →
        (∀ᵐ s ∂volume.restrict C.base, (B₀ s - Bobs s) ⬝ᵥ ((Cov s)⁻¹ *ᵥ (B₀ s - Bobs s)) ≤ τ ^ 2) →
        C.shorBound g Bobs Cov τ K ≤ ((C.freeEnergy B Bobs : ℝ) : EReal) := by
  refine ⟨le_sInf ?_, fun B₀ hB hK hs => sInf_le ?_⟩
  · rintro e ⟨x, hx, -, rfl⟩
    exact EReal.coe_nonneg.mpr (Hierarchy.objective_nonneg hx _)
  · refine ⟨physicalPoint B p ρ, Hierarchy.physicalPoint_feasible hB ?_, hK, ?_⟩
    · filter_upwards [hs] with s hs
      exact subset_convexHull ℝ _ ⟨B₀ s, hs, rfl⟩
    · rw [Hierarchy.physicalPoint_objective]
      rfl

/-- **Theorem 3 (1)**, the slack: `Q = B Bᵀ` holds almost everywhere if and only if the `4 × 4` moment matrix has rank `1` almost
everywhere. Rank `1` of `Q` alone is not enough: `Q = diag(1, 0, 0)` and `B = (1/2, 0, 0)`. -/
theorem slack_zero_iff (Ω : Set Vec3) (Q : Vec3 → Mat3) (B : Vec3 → Vec3) :
    ((∀ᵐ r ∂volume.restrict Ω, Q r - vecMulVec (B r) (B r) = 0) ↔
        ∀ᵐ r ∂volume.restrict Ω, (momentMatrix (Q r) (B r)).rank = 1) ∧
      (!![1, 0, 0; 0, 0, 0; 0, 0, 0] : Mat3).rank = 1 ∧ (momentMatrix !![1, 0, 0; 0, 0, 0; 0, 0, 0] ![1 / 2, 0, 0]).PosSemidef ∧
      (!![1, 0, 0; 0, 0, 0; 0, 0, 0] : Mat3) - vecMulVec ![1 / 2, 0, 0] ![1 / 2, 0, 0] ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := thm3_counterexample_proof
  exact ⟨eventually_congr (Eventually.of_forall fun r => sub_eq_zero.trans (thm3_rank_one_proof _ _).symm), h1, h2,
    sub_ne_zero.mpr h3⟩

namespace Hierarchy

/-! ## The test field and its strain -/

theorem strain_isSymm (ψ : Vec3 → ℝ) (r : Vec3) : (strain ψ r).IsSymm := by
  ext i j
  simp only [transpose_apply, strain, symJac, add_comm]

theorem contDiff_testField {ψ : Vec3 → ℝ} (h : ContDiff ℝ 2 ψ) : ContDiff ℝ 1 (testField ψ) := by
  have hd (j : Fin 3) : ContDiff ℝ 1 fun x => fderiv ℝ ψ x (Pi.single j 1) :=
    (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (hd 1).neg
  · exact hd 0
  · exact contDiff_const

theorem continuous_strain_apply {ψ : Vec3 → ℝ} (h : ContDiff ℝ 2 ψ) (i j : Fin 3) : Continuous fun r => strain ψ r i j := by
  have hc := (contDiff_testField h).continuous_fderiv one_ne_zero
  have hp (a b : Fin 3) : Continuous fun r => pd (testField ψ) r a b :=
    (continuous_apply a).comp (hc.clm_apply continuous_const)
  exact ((hp i j).add (hp j i)).div_const 2

theorem continuous_strain {ψ : Vec3 → ℝ} (h : ContDiff ℝ 2 ψ) : Continuous (strain ψ) :=
  continuous_matrix (continuous_strain_apply h)

theorem strain_trace {ψ : Vec3 → ℝ} (h : ContDiff ℝ 2 ψ) (r : Vec3) : (strain ψ r).trace = 0 :=
  (sec32_strain_proof ψ h r).2.1

theorem continuous_photo : Continuous photo := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [photo] <;> fun_prop

/-! ## The box -/

theorem box_subset (C : Cutout) : C.box ⊆ C.closedBox :=
  fun _ hr => ⟨fun i => (hr i (mem_univ i)).1.le, fun i => (hr i (mem_univ i)).2.le⟩

theorem isCompact_closedBox (C : Cutout) : IsCompact C.closedBox := isCompact_Icc

theorem closedBox_nonempty (C : Cutout) : C.closedBox.Nonempty := by
  refine ⟨![C.lo 0, C.lo 1, 0], le_rfl, fun i => ?_⟩
  fin_cases i
  · exact (C.lo_lt_hi 0).le
  · exact (C.lo_lt_hi 1).le
  · exact C.H_pos.le

theorem integrableOn_mul_continuous {f u : Vec3 → ℝ} (hf : IntegrableOn f C.box) (hu : Continuous u) :
    IntegrableOn (fun r => f r * u r) C.box :=
  hf.mul_continuousOn_of_subset hu.continuousOn (measurableSet_box C) (isCompact_closedBox C) (box_subset C)

theorem integrableOn_frob {M : Vec3 → Mat3} (hM : ∀ i j, IntegrableOn (fun r => M r i j) C.box) {ψ : Vec3 → ℝ}
    (h : ContDiff ℝ 2 ψ) : IntegrableOn (fun r => frob (M r) (strain ψ r)) C.box :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrableOn_mul_continuous (hM i j) (continuous_strain_apply h i j)

/-! ## Square-integrable fields -/

theorem norm_sq_le_dot (v : Vec3) : ‖v‖ ^ 2 ≤ v ⬝ᵥ v := by
  have h := abs_mul_le_dot v
  have h1 : ‖v‖ ≤ √(v ⬝ᵥ v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => Real.le_sqrt_of_sq_le ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
    exact (le_abs_self _).trans (h i i)
  calc
    _ ≤ √(v ⬝ᵥ v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = _ := Real.sq_sqrt (dotSelfNN v)

theorem dot_le_norm_sq (v : Vec3) : v ⬝ᵥ v ≤ 3 * ‖v‖ ^ 2 := by
  have h (i : Fin 3) : v i * v i ≤ ‖v‖ ^ 2 := by
    rw [← sq, ← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
  rw [dotProduct, Fin.sum_univ_three]
  linarith [h 0, h 1, h 2]

theorem memLp_of_dot {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → Vec3} (hm : AEStronglyMeasurable F μ)
    (h : Integrable (fun x => F x ⬝ᵥ F x) μ) : MemLp F 2 μ := by
  refine (memLp_two_iff_integrable_sq_norm hm).mpr (h.mono' (hm.norm.pow 2) (Eventually.of_forall fun x => ?_))
  rw [Real.norm_of_nonneg (by positivity)]
  exact norm_sq_le_dot _

theorem memLp_apply {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → Vec3} (h : MemLp F 2 μ) (i : Fin 3) :
    MemLp (fun x => F x i) 2 μ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp_memLp' h

/-! ## The potential field of the cutout -/

section Potential

variable (h : MemLp (fun s => Bobs s 2) 2 (volume.restrict C.base))
include h

theorem integrableOn_source : IntegrableOn (fun s => Bobs s 2) C.base := by
  have : IsFiniteMeasure (volume.restrict C.base) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_Icc : IsCompact C.base).measure_lt_top⟩
  exact h.integrable one_le_two

theorem aesm_pot : AEStronglyMeasurable (C.pot Bobs) (volume.restrict C.box) := by
  refine ContinuousOn.aestronglyMeasurable (fun r hr => ?_) (measurableSet_box C)
  exact (Trace.potFieldOn_continuousAt (integrableOn_source h) (hr 2 (mem_univ _)).1).continuousWithinAt

theorem memLp_pot : MemLp (C.pot Bobs) 2 (volume.restrict C.box) :=
  memLp_of_dot (aesm_pot h) (cutout_trace C h).2.2

/-- The boundary values of the potential field are square-integrable. -/
theorem memLp_potTrace : MemLp (C.potTrace Bobs) 2 (volume.restrict C.base) := by
  obtain ⟨htr, -, -⟩ := cutout_trace C h
  have hpos : ∀ᶠ z in toPhotosphere, 0 < z :=
    Eventually.filter_mono (inf_le_left : toPhotosphere ≤ 𝓝[>] 0) self_mem_nhdsWithin
  have hlim := Trace.eLpNorm_of_hasTrace htr (hpos.mono fun z hz =>
    (Trace.potFieldOn_lift_continuous (integrableOn_source h) hz).aestronglyMeasurable)
  obtain ⟨z, hz1, hz⟩ := ((hlim.eventually_lt_const zero_lt_one).and hpos).exists
  have hbase : IsCompact C.base := isCompact_Icc
  have hm : MeasurableSet C.base := hbase.measurableSet
  have hf0 : ∀ s, s ∉ C.base → C.base.indicator (fun s => Bobs s 2) s = 0 := fun s hs => Set.indicator_of_notMem hs _
  have hf : MemLp (C.base.indicator fun s => Bobs s 2) 2 volume := (memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr h
  have hpot : C.pot Bobs = potFieldOn univ (C.base.indicator fun s => Bobs s 2) := by
    rw [← Trace.potFieldOn_eq_univ hf0]
    funext r
    unfold Cutout.pot potFieldOn
    congr 1
    refine setIntegral_congr_fun hm fun s hs => ?_
    simp only [Set.indicator_of_mem hs]
  have h1 := Trace.memLp_potFieldOn hbase.isBounded hf hf0 C.base hz
  rw [← hpot] at h1
  have h2 : MemLp (fun s => C.pot Bobs (lift s z) - C.potTrace Bobs s) 2 (volume.restrict C.base) :=
    hz1.trans ENNReal.one_lt_top
  have h3 := h1.sub h2
  refine h3.ae_eq (Eventually.of_forall fun s => ?_)
  simp

end Potential

/-! ## Convex combinations of feasible points -/

theorem momentMatrix_combo (Q₁ Q₂ : Mat3) (b₁ b₂ : Vec3) {a b : ℝ} (hab : a + b = 1) :
    momentMatrix (a • Q₁ + b • Q₂) (a • b₁ + b • b₂) = a • momentMatrix Q₁ b₁ + b • momentMatrix Q₂ b₂ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [momentMatrix]
  obtain rfl := Subsingleton.elim i j
  simp [hab]

theorem liftedStress_combo (Q₁ Q₂ : Mat3) (a b : ℝ) :
    liftedStress (a • Q₁ + b • Q₂) = a • liftedStress Q₁ + b • liftedStress Q₂ := by
  ext i j
  simp only [liftedStress, trace_add, trace_smul, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem dot_le_trace {Q : Mat3} {b : Vec3} (h : (momentMatrix Q b).PosSemidef) : b ⬝ᵥ b ≤ Q.trace := by
  have h1 := (thm3_objective_nonneg_proof _ _ 0 h).1.trace_nonneg
  rw [trace_sub, trace_vecMulVec] at h1
  linarith

/-- The trace of the second moment is a multiple of the trace of the stress. -/
theorem trace_liftedStress (Q : Mat3) : Q.trace = -(8 * π) * (liftedStress Q).trace := by
  simp only [liftedStress, trace_smul, trace_sub, trace_one, smul_eq_mul, Fintype.card_fin]
  have := Real.pi_pos
  push_cast
  field_simp
  ring

/-- The first moment of a feasible point is integrable over compact subsets of the domain. -/
theorem integrableOn_field {x : ShorPoint} {Ω D : Set Vec3} {S : Set (Fin 2 → ℝ)}
    {U : (Fin 2 → ℝ) → Vec3 → Mat3 → Prop} (hx : x.IsFeasible Ω D S g U) {K : Set Vec3} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (j : Fin 3) : IntegrableOn (fun r => x.B r j) K := by
  have hstress : IntegrableOn (fun r => (liftedStress (x.Q r)).trace) K :=
    integrable_finsetSum _ fun i _ => (hx.balanced.stress i i).integrableOn_compact_subset hKΩ hK
  have hone : IntegrableOn (fun _ : Vec3 => (1 : ℝ)) K := integrableOn_const hK.measure_lt_top.ne
  refine (hone.add (hstress.const_mul (-(8 * π)))).mono'
    (aesm_apply (hx.measurable.mono_measure (Measure.restrict_mono hKΩ le_rfl)) j) ?_
  filter_upwards [ae_mono (Measure.restrict_mono hKΩ le_rfl) hx.moment] with r hr
  have h1 := dot_le_trace hr
  have h2 := (le_abs_self _).trans (abs_mul_le_dot (x.B r) j j)
  rw [Pi.add_apply, ← trace_liftedStress, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (x.B r j - 1), sq_nonneg (x.B r j + 1)]

theorem integrableOn_test {Ω K : Set Vec3} (hK : IsCompact K) {f u : Vec3 → ℝ} (hf : IntegrableOn f K)
    (hu : Continuous u) (h0 : ∀ r, r ∉ K → u r = 0) : IntegrableOn (fun r => f r * u r) Ω := by
  have h := hf.mul_continuousOn hu.continuousOn hK
  refine ((integrableOn_iff_integrable_of_support_subset fun r hr => ?_).mp h).integrableOn
  by_contra hrK
  exact hr (by simp only [h0 r hrK, mul_zero])

/-- The two weak equations are linear. -/
theorem weakDivFree_combo {Ω : Set Vec3} {F₁ F₂ : Vec3 → Vec3}
    (h₁ : ∀ K, IsCompact K → K ⊆ Ω → ∀ j, IntegrableOn (fun r => F₁ r j) K)
    (h₂ : ∀ K, IsCompact K → K ⊆ Ω → ∀ j, IntegrableOn (fun r => F₂ r j) K) (hd₁ : WeakDivFree Ω F₁)
    (hd₂ : WeakDivFree Ω F₂) (a b : ℝ) : WeakDivFree Ω (a • F₁ + b • F₂) := by
  intro φ hφ hφc hφs
  have hc (j : Fin 3) : Continuous fun r => fderiv ℝ φ r (Pi.single j 1) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h0 (j : Fin 3) (r : Vec3) (hr : r ∉ tsupport φ) : fderiv ℝ φ r (Pi.single j 1) = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ hr]; rfl
  have hi₁ : IntegrableOn (fun r => ∑ j, F₁ r j * fderiv ℝ φ r (Pi.single j 1)) Ω :=
    integrable_finsetSum _ fun j _ => integrableOn_test hφc (h₁ _ hφc hφs j) (hc j) (h0 j)
  have hi₂ : IntegrableOn (fun r => ∑ j, F₂ r j * fderiv ℝ φ r (Pi.single j 1)) Ω :=
    integrable_finsetSum _ fun j _ => integrableOn_test hφc (h₂ _ hφc hφs j) (hc j) (h0 j)
  calc
    _ = ∫ r in Ω, (a * (∑ j, F₁ r j * fderiv ℝ φ r (Pi.single j 1)) +
        b * ∑ j, F₂ r j * fderiv ℝ φ r (Pi.single j 1)) := by
      congr 1
      funext r
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = 0 := by
      rw [integral_add (hi₁.const_mul a) (hi₂.const_mul b), integral_const_mul, integral_const_mul, hd₁ φ hφ hφc hφs,
        hd₂ φ hφ hφc hφs, mul_zero, mul_zero, add_zero]

theorem weakDiv_combo {Ω : Set Vec3} {M₁ M₂ : Vec3 → Mat3} {f₁ f₂ : Vec3 → Vec3}
    (h₁ : ∀ K, IsCompact K → K ⊆ Ω → ∀ i j, IntegrableOn (fun r => M₁ r i j) K)
    (h₂ : ∀ K, IsCompact K → K ⊆ Ω → ∀ i j, IntegrableOn (fun r => M₂ r i j) K)
    (hf₁ : ∀ K, IsCompact K → K ⊆ Ω → ∀ j, IntegrableOn (fun r => f₁ r j) K)
    (hf₂ : ∀ K, IsCompact K → K ⊆ Ω → ∀ j, IntegrableOn (fun r => f₂ r j) K) (hd₁ : WeakDiv Ω M₁ f₁)
    (hd₂ : WeakDiv Ω M₂ f₂) (a b : ℝ) : WeakDiv Ω (a • M₁ + b • M₂) (a • f₁ + b • f₂) := by
  intro φ hφ hφc hφs
  have hc (i j : Fin 3) : Continuous fun r => pd φ r i j :=
    (continuous_apply i).comp ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have h0 (i j : Fin 3) (r : Vec3) (hr : r ∉ tsupport φ) : pd φ r i j = 0 := by
    rw [pd, fderiv_of_notMem_tsupport ℝ hr]; rfl
  have hφ0 (j : Fin 3) (r : Vec3) (hr : r ∉ tsupport φ) : φ r j = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hr]; rfl
  have hI {M : Vec3 → Mat3} (h : ∀ K, IsCompact K → K ⊆ Ω → ∀ i j, IntegrableOn (fun r => M r i j) K) :
      IntegrableOn (fun r => frob (M r) fun i j => pd φ r i j) Ω :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrableOn_test hφc (h _ hφc hφs i j) (hc i j) (h0 i j)
  have hJ {f : Vec3 → Vec3} (h : ∀ K, IsCompact K → K ⊆ Ω → ∀ j, IntegrableOn (fun r => f r j) K) :
      IntegrableOn (fun r => f r ⬝ᵥ φ r) Ω :=
    integrable_finsetSum _ fun j _ =>
      integrableOn_test hφc (h _ hφc hφs j) ((continuous_apply j).comp hφ.continuous) (hφ0 j)
  have e1 (r : Vec3) : frob ((a • M₁ + b • M₂) r) (fun i j => pd φ r i j) =
      a * frob (M₁ r) (fun i j => pd φ r i j) + b * frob (M₂ r) (fun i j => pd φ r i j) := by
    simp only [frob, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 (r : Vec3) : (a • f₁ + b • f₂) r ⬝ᵥ φ r = a * (f₁ r ⬝ᵥ φ r) + b * (f₂ r ⬝ᵥ φ r) := by
    simp only [Pi.add_apply, Pi.smul_apply, add_dotProduct, smul_dotProduct, smul_eq_mul]
  simp only [e1, e2]
  rw [integral_add ((hI h₁).const_mul a) ((hI h₂).const_mul b), integral_add ((hJ hf₁).const_mul a) ((hJ hf₂).const_mul b)]
  simp only [integral_const_mul]
  rw [hd₁ φ hφ hφc hφs, hd₂ φ hφ hφc hφs]
  ring

theorem isBalanced_combo {Ω : Set Vec3} {T₁ T₂ : Vec3 → Mat3} {p₁ p₂ ρ₁ ρ₂ : Vec3 → ℝ} (h₁ : IsBalanced Ω g T₁ p₁ ρ₁)
    (h₂ : IsBalanced Ω g T₂ p₂ ρ₂) (a b : ℝ) :
    IsBalanced Ω g (a • T₁ + b • T₂) (a • p₁ + b • p₂) (a • ρ₁ + b • ρ₂) := by
  have hstress {T : Vec3 → Mat3} {q ρ : Vec3 → ℝ} (h : IsBalanced Ω g T q ρ) (K : Set Vec3) (hK : IsCompact K)
      (hKΩ : K ⊆ Ω) (i j : Fin 3) : IntegrableOn (fun r => (T r - q r • (1 : Mat3)) i j) K := by
    refine (((h.stress i j).integrableOn_compact_subset hKΩ hK).sub
      ((h.pressure.integrableOn_compact_subset hKΩ hK).mul_const ((1 : Mat3) i j))).congr (Eventually.of_forall fun r => ?_)
    simp
  have hweight {T : Vec3 → Mat3} {q ρ : Vec3 → ℝ} (h : IsBalanced Ω g T q ρ) (K : Set Vec3) (hK : IsCompact K)
      (hKΩ : K ⊆ Ω) (j : Fin 3) : IntegrableOn (fun r => ((ρ r * g (r 2)) • zhat) j) K :=
    (h.weight.integrableOn_compact_subset hKΩ hK).mul_const (zhat j)
  refine ⟨fun i j => ?_, ?_, ?_, ?_⟩
  · exact ((h₁.stress i j).smul a).add ((h₂.stress i j).smul b)
  · exact (h₁.pressure.smul a).add (h₂.pressure.smul b)
  · have h := (h₁.weight.smul a).add (h₂.weight.smul b)
    have he : (fun r => (a • ρ₁ + b • ρ₂) r * g (r 2)) =
        (a • fun r => ρ₁ r * g (r 2)) + b • fun r => ρ₂ r * g (r 2) := by
      funext r
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he]
    exact h
  · have h := weakDiv_combo (hstress h₁) (hstress h₂) (hweight h₁) (hweight h₂) h₁.balance h₂.balance a b
    have e1 : (fun r => (a • T₁ + b • T₂) r - (a • p₁ + b • p₂) r • (1 : Mat3)) =
        (a • fun r => T₁ r - p₁ r • (1 : Mat3)) + b • fun r => T₂ r - p₂ r • (1 : Mat3) := by
      funext r
      ext i j
      simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have e2 : (fun r => ((a • ρ₁ + b • ρ₂) r * g (r 2)) • zhat) =
        (a • fun r => (ρ₁ r * g (r 2)) • zhat) + b • fun r => (ρ₂ r * g (r 2)) • zhat := by
      funext r
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e1, e2]
    exact h

/-! ## Slices at a fixed height -/

/-- If almost every point of `S` lies below the domain, then almost all slices of a measurable field are measurable. -/
theorem aesm_slice {E : Type*} [TopologicalSpace E] {Ω : Set Vec3} {S : Set (Fin 2 → ℝ)}
    (hS : ∀ᶠ z in toPhotosphere, ∀ᵐ s ∂volume.restrict S, lift s z ∈ Ω) {F : Vec3 → E}
    (hF : AEStronglyMeasurable F (volume.restrict Ω)) :
    ∀ᶠ z in toPhotosphere, AEStronglyMeasurable (fun s => F (lift s z)) (volume.restrict S) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have he : MeasurePreserving e.symm := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm e
  have hlift (q : ℝ × (Fin 2 → ℝ)) : e.symm q = lift q.2 q.1 := by
    rw [MeasurableEquiv.symm_apply_eq]
    ext i
    · rfl
    · fin_cases i <;> rfl
  obtain ⟨F', hF', hae⟩ := hF
  have h1 := he.quasiMeasurePreserving.ae (ae_imp_of_ae_restrict hae)
  simp only [hlift] at h1
  have h2 : ∀ᵐ z : ℝ, ∀ᵐ s : Fin 2 → ℝ, lift s z ∈ Ω → F (lift s z) = F' (lift s z) := Measure.ae_ae_of_ae_prod h1
  have h3 : ∀ᶠ z in toPhotosphere, ∀ᵐ s : Fin 2 → ℝ, lift s z ∈ Ω → F (lift s z) = F' (lift s z) :=
    Eventually.filter_mono inf_le_right h2
  filter_upwards [hS, h3] with z hz hz'
  refine ⟨fun s => F' (lift s z), hF'.comp_measurable (Trace.continuous_lift z).measurable, ?_⟩
  filter_upwards [hz, ae_restrict_of_ae hz'] with s hs hs' using hs' hs

theorem eucl_sq_combo_le (u v : Vec3) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    eucl (a • u + b • v) ^ 2 ≤ eucl u ^ 2 + eucl v ^ 2 := by
  have h (x y : ℝ) : (a * x + b * y) ^ 2 ≤ x ^ 2 + y ^ 2 := by
    have hb' : b = 1 - a := by linarith
    have h1 : (a * x + b * y) ^ 2 = a * x ^ 2 + b * y ^ 2 - a * b * (x - y) ^ 2 := by rw [hb']; ring
    have h2 : a * x ^ 2 ≤ x ^ 2 := mul_le_of_le_one_left (sq_nonneg x) (by linarith)
    have h3 : b * y ^ 2 ≤ y ^ 2 := mul_le_of_le_one_left (sq_nonneg y) (by linarith)
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  simp only [PlaneBound.eucl_sq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [h (u 0) (v 0), h (u 1) (v 1), h (u 2) (v 2)]

theorem hasTrace_combo {S : Set (Fin 2 → ℝ)} {F₁ F₂ : Vec3 → Vec3} {f₁ f₂ : (Fin 2 → ℝ) → Vec3} (h₁ : HasTrace S F₁ f₁)
    (h₂ : HasTrace S F₂ f₂)
    (hm : ∀ᶠ z in toPhotosphere, AEStronglyMeasurable (fun s => F₁ (lift s z)) (volume.restrict S)) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : HasTrace S (a • F₁ + b • F₂) (a • f₁ + b • f₂) := by
  refine ⟨(h₁.1.const_smul a).add (h₂.1.const_smul b), ?_⟩
  have hlim := h₁.2.add h₂.2
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hm] with z hz
  have hme : AEMeasurable (fun s => ENNReal.ofReal (eucl (F₁ (lift s z) - f₁ s) ^ 2)) (volume.restrict S) :=
    ((PotentialField.euclContinuous.comp_aestronglyMeasurable (hz.sub h₁.1)).aemeasurable.pow_const 2).ennreal_ofReal
  rw [← lintegral_add_left' hme]
  refine lintegral_mono fun s => ?_
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (eucl_sq_combo_le _ _ ha hb hab))
  congr 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_sub]
  abel

theorem hasStressTrace_combo {S : Set (Fin 2 → ℝ)} {Q₁ Q₂ : Vec3 → Mat3} {q₁ q₂ : (Fin 2 → ℝ) → Mat3}
    (h₁ : HasStressTrace S Q₁ q₁) (h₂ : HasStressTrace S Q₂ q₂)
    (hm : ∀ i j, ∀ᶠ z in toPhotosphere, AEStronglyMeasurable (fun s => Q₁ (lift s z) i j) (volume.restrict S)) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : HasStressTrace S (a • Q₁ + b • Q₂) (a • q₁ + b • q₂) := by
  intro i j
  refine ⟨((h₁ i j).1.const_mul a).add ((h₂ i j).1.const_mul b), ?_⟩
  have hlim := (h₁ i j).2.add (h₂ i j).2
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hm i j] with z hz
  have hme : AEMeasurable (fun s => ENNReal.ofReal |Q₁ (lift s z) i j - q₁ s i j|) (volume.restrict S) :=
    (continuous_abs.comp_aestronglyMeasurable (hz.sub (h₁ i j).1)).aemeasurable.ennreal_ofReal
  rw [← lintegral_add_left' hme]
  refine lintegral_mono fun s => ?_
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    _ = |a * (Q₁ (lift s z) i j - q₁ s i j) + b * (Q₂ (lift s z) i j - q₂ s i j)| := by congr 1; ring
    _ ≤ a * |Q₁ (lift s z) i j - q₁ s i j| + b * |Q₂ (lift s z) i j - q₂ s i j| := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ _ := add_le_add (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
      (mul_le_of_le_one_left (abs_nonneg _) (by linarith))

/-- The second moment of a feasible point is measurable. -/
theorem aesm_moment {x : ShorPoint} {Ω D : Set Vec3} {S : Set (Fin 2 → ℝ)} {U : (Fin 2 → ℝ) → Vec3 → Mat3 → Prop}
    (hx : x.IsFeasible Ω D S g U) (i j : Fin 3) : AEStronglyMeasurable (fun r => x.Q r i j) (volume.restrict Ω) := by
  have h (i j : Fin 3) := (hx.balanced.stress i j).aestronglyMeasurable
  have htr : AEStronglyMeasurable (fun r => (liftedStress (x.Q r)).trace) (volume.restrict Ω) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ => h i i
  refine (((h i j).const_mul (4 * π)).add ((htr.const_mul (-(4 * π))).mul_const ((1 : Mat3) i j))).congr
    (Eventually.of_forall fun r => ?_)
  have h1 := trace_liftedStress (x.Q r)
  have h2 : liftedStress (x.Q r) i j = 1 / (4 * π) * (x.Q r i j - 1 / 2 * (x.Q r).trace * (1 : Mat3) i j) := by
    simp [liftedStress]
  have := Real.pi_pos
  simp only [Pi.add_apply]
  rw [h2, h1]
  field_simp
  ring

/-- The first moment of a feasible point is square-integrable over the cell, and the integrand of the objective is integrable. -/
theorem feasible_integrable {x : ShorPoint} {Ω D : Set Vec3} (hD : D ⊆ Ω) {S : Set (Fin 2 → ℝ)}
    {U : (Fin 2 → ℝ) → Vec3 → Mat3 → Prop} (hx : x.IsFeasible Ω D S g U) {P : Vec3 → Vec3}
    (hP : MemLp P 2 (volume.restrict D)) :
    MemLp x.B 2 (volume.restrict D) ∧
      IntegrableOn (fun r => (x.Q r).trace - 2 * (P r ⬝ᵥ x.B r) + P r ⬝ᵥ P r) D := by
  have hle := Measure.restrict_mono (μ := (volume : Measure Vec3)) hD le_rfl
  have hBm := hx.measurable.mono_measure hle
  have htr : IntegrableOn (fun r => (x.Q r).trace) D := integrable_finsetSum _ fun i _ => hx.integrable i i
  have hdot : Continuous fun v : Vec3 => v ⬝ᵥ v := continuous_id.dotProduct continuous_id
  have hB : MemLp x.B 2 (volume.restrict D) := by
    refine memLp_of_dot hBm (htr.mono' (hdot.comp_aestronglyMeasurable hBm) ?_)
    filter_upwards [ae_mono hle hx.moment] with r hr
    rw [Real.norm_of_nonneg (dotSelfNN _)]
    exact dot_le_trace hr
  exact ⟨hB, (htr.sub ((memLpDot hP hB).const_mul 2)).add (memLpDot hP hP)⟩

/-- A convex combination of feasible points is feasible, for every convex boundary condition, if almost every point of the
photospheric part `S` lies below the domain. -/
theorem feasible_combo {Ω D : Set Vec3} {S : Set (Fin 2 → ℝ)}
    (hS : ∀ᶠ z in toPhotosphere, ∀ᵐ s ∂volume.restrict S, lift s z ∈ Ω) {U : (Fin 2 → ℝ) → Vec3 → Mat3 → Prop}
    (hU : ∀ s, Convex ℝ {y : Vec3 × Mat3 | U s y.1 y.2}) {x y : ShorPoint} (hx : x.IsFeasible Ω D S g U)
    (hy : y.IsFeasible Ω D S g U) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ShorPoint.IsFeasible ⟨a • x.B + b • y.B, a • x.Q + b • y.Q, a • x.p + b • y.p, a • x.ρ + b • y.ρ⟩ Ω D S g U where
  measurable := (hx.measurable.const_smul a).add (hy.measurable.const_smul b)
  integrable i j := ((hx.integrable i j).const_mul a).add ((hy.integrable i j).const_mul b)
  pressure := (hx.pressure.const_mul a).add (hy.pressure.const_mul b)
  moment := by
    filter_upwards [hx.moment, hy.moment] with r hr hr'
    have h := (hr.smul ha).add (hr'.smul hb)
    rw [← momentMatrix_combo _ _ _ _ hab] at h
    exact h
  divFree := weakDivFree_combo (fun K hK hKΩ j => integrableOn_field hx hK hKΩ j)
    (fun K hK hKΩ j => integrableOn_field hy hK hKΩ j) hx.divFree hy.divFree a b
  balanced := by
    have h := isBalanced_combo hx.balanced hy.balanced a b
    have he : (fun r => liftedStress ((a • x.Q + b • y.Q) r)) =
        (a • fun r => liftedStress (x.Q r)) + b • fun r => liftedStress (y.Q r) := by
      funext r
      exact liftedStress_combo _ _ a b
    rw [← he] at h
    exact h
  boundary := by
    obtain ⟨b₁, q₁, h1, h2, h3⟩ := hx.boundary
    obtain ⟨b₂, q₂, h1', h2', h3'⟩ := hy.boundary
    refine ⟨a • b₁ + b • b₂, a • q₁ + b • q₂, hasTrace_combo h1 h1' (aesm_slice hS hx.measurable) ha hb hab,
      hasStressTrace_combo h2 h2' (fun i j => aesm_slice hS (aesm_moment hx i j)) ha hb hab, ?_⟩
    filter_upwards [h3, h3'] with s hs hs'
    exact hU s (x := (b₁ s, q₁ s)) hs (y := (b₂ s, q₂ s)) hs' ha hb hab

/-- The objective is affine on the feasible points. -/
theorem objective_combo {Ω D : Set Vec3} (hD : D ⊆ Ω) {S : Set (Fin 2 → ℝ)} {U : (Fin 2 → ℝ) → Vec3 → Mat3 → Prop}
    {x y : ShorPoint} (hx : x.IsFeasible Ω D S g U) (hy : y.IsFeasible Ω D S g U) {P : Vec3 → Vec3}
    (hP : MemLp P 2 (volume.restrict D)) {a b : ℝ} (hab : a + b = 1) :
    ShorPoint.objective ⟨a • x.B + b • y.B, a • x.Q + b • y.Q, a • x.p + b • y.p, a • x.ρ + b • y.ρ⟩ D P =
      a * x.objective D P + b * y.objective D P := by
  have hix := (feasible_integrable hD hx hP).2
  have hiy := (feasible_integrable hD hy hP).2
  have e : ∫ r in D, (((a • x.Q + b • y.Q) r).trace - 2 * (P r ⬝ᵥ (a • x.B + b • y.B) r) + P r ⬝ᵥ P r) =
      a * (∫ r in D, ((x.Q r).trace - 2 * (P r ⬝ᵥ x.B r) + P r ⬝ᵥ P r)) +
        b * ∫ r in D, ((y.Q r).trace - 2 * (P r ⬝ᵥ y.B r) + P r ⬝ᵥ P r) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hix.const_mul a) (hiy.const_mul b)]
    congr 1
    funext r
    simp only [Pi.add_apply, Pi.smul_apply, trace_add, trace_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
    linear_combination (-(P r ⬝ᵥ P r)) * hab
  simp only [ShorPoint.objective, e]
  ring

theorem noisyBoundary_convex (Bobs : (Fin 2 → ℝ) → Vec3) (Cov : (Fin 2 → ℝ) → Mat3) (τ : ℝ) (s : Fin 2 → ℝ) :
    Convex ℝ {y : Vec3 × Mat3 | noisyBoundary Bobs Cov τ s y.1 y.2} := convex_convexHull ℝ _

/-- Almost every point of the base lies below the box. -/
theorem base_below_box (C : Cutout) : ∀ᶠ z in toPhotosphere, ∀ᵐ s ∂volume.restrict C.base, lift s z ∈ C.box := by
  have hz : ∀ᶠ z in toPhotosphere, z ∈ Ioo 0 C.H := Eventually.filter_mono inf_le_left (Ioo_mem_nhdsGT C.H_pos)
  have hs : ∀ᵐ s ∂volume.restrict C.base, s ∈ pi univ fun i => Ioo (C.lo i) (C.hi i) := by
    have he : (pi univ fun i => Ioo (C.lo i) (C.hi i)) =ᵐ[volume] C.base := by
      rw [volume_pi]
      exact Measure.univ_pi_Ioo_ae_eq_Icc
    rw [ae_restrict_iff' (measurableSet_base C)]
    filter_upwards [he] with s hs using (iff_of_eq hs).mpr
  filter_upwards [hz] with z hz
  filter_upwards [hs] with s hs i _
  fin_cases i
  · exact hs 0 (mem_univ _)
  · exact hs 1 (mem_univ _)
  · exact hz

end Hierarchy

/-- The program (13) is convex for every part `S` of the photosphere such that almost all points above it at small heights belong to
the domain `Ω`, for example for a cutout or for a cell of a periodic arcade. Without a relation between `S` and `Ω` this fails: for
`Ω = ∅` nothing makes the fields measurable at small heights. -/
theorem shor_convex_of_slices (Ω D : Set Vec3) (S : Set (Fin 2 → ℝ)) (g : ℝ → ℝ) (Bobs : (Fin 2 → ℝ) → Vec3)
    (Cov : (Fin 2 → ℝ) → Mat3) (τ : ℝ) (P : Vec3 → Vec3) (hD : D ⊆ Ω)
    (hS : ∀ᶠ z in toPhotosphere, ∀ᵐ s ∂volume.restrict S, lift s z ∈ Ω) (hP : IntegrableOn (fun r => P r ⬝ᵥ P r) D)
    (hm : AEStronglyMeasurable P (volume.restrict D)) (x y : ShorPoint)
    (hx : x.IsFeasible Ω D S g (noisyBoundary Bobs Cov τ)) (hy : y.IsFeasible Ω D S g (noisyBoundary Bobs Cov τ)) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let z : ShorPoint := ⟨a • x.B + b • y.B, a • x.Q + b • y.Q, a • x.p + b • y.p, a • x.ρ + b • y.ρ⟩
    z.IsFeasible Ω D S g (noisyBoundary Bobs Cov τ) ∧ z.objective D P = a * x.objective D P + b * y.objective D P :=
  ⟨Hierarchy.feasible_combo hS (Hierarchy.noisyBoundary_convex Bobs Cov τ) hx hy ha hb hab,
    Hierarchy.objective_combo hD hx hy (Hierarchy.memLp_of_dot hm hP) hab⟩

set_option linter.unusedVariables false in
/-- **Theorem 3**, the program (13) is convex, for positive definite covariances and a square-integrable observed vertical
component: convex combinations of feasible points are feasible, and the objective is affine on them. Two feasible points of `𝒦_FF`, or of `𝒦_MHS⁺`, have their convex
combinations in the same class. -/
theorem shor_convex (C : Cutout) (g : ℝ → ℝ) {Bobs : (Fin 2 → ℝ) → Vec3} (Cov : (Fin 2 → ℝ) → Mat3)
    (hC : ∀ s ∈ C.base, (Cov s).PosDef) (τ : ℝ) (h : MemLp (fun s => Bobs s 2) 2 (volume.restrict C.base)) (x y : ShorPoint)
    (hx : x.IsFeasible C.box C.box C.base g (noisyBoundary Bobs Cov τ))
    (hy : y.IsFeasible C.box C.box C.base g (noisyBoundary Bobs Cov τ)) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    let z : ShorPoint := ⟨a • x.B + b • y.B, a • x.Q + b • y.Q, a • x.p + b • y.p, a • x.ρ + b • y.ρ⟩
    z.IsFeasible C.box C.box C.base g (noisyBoundary Bobs Cov τ) ∧
      z.objective C.box (C.pot Bobs) = a * x.objective C.box (C.pot Bobs) + b * y.objective C.box (C.pot Bobs) ∧
      (x ∈ forceFreeClass C.box → y ∈ forceFreeClass C.box → z ∈ forceFreeClass C.box) ∧
      ∀ pmax ρmax : ℝ → ℝ, x ∈ boundedClass C.box pmax ρmax → y ∈ boundedClass C.box pmax ρmax →
        z ∈ boundedClass C.box pmax ρmax := by
  intro z
  obtain ⟨h1, h2⟩ := shor_convex_of_slices C.box C.box C.base g Bobs Cov τ (C.pot Bobs) Subset.rfl (Hierarchy.base_below_box C)
    (cutout_trace C h).2.2 (Hierarchy.aesm_pot h) x y hx hy a b ha hb hab
  refine ⟨h1, h2, fun hx' hy' r hr => ?_, fun pmax ρmax hx' hy' => ?_⟩
  · have e1 := hx' r hr
    have e2 := hy' r hr
    simp [z, e1.1, e1.2, e2.1, e2.2]
  · have mean : ∀ {u v m : ℝ}, 0 ≤ u → u ≤ m → 0 ≤ v → v ≤ m → 0 ≤ a * u + b * v ∧ a * u + b * v ≤ m := by
      intro u v m hu hum hv hvm
      refine ⟨by positivity, ?_⟩
      calc a * u + b * v ≤ a * m + b * m := by gcongr
        _ = m := by rw [← add_mul, hab, one_mul]
    change ∀ᵐ r ∂volume.restrict C.box, _
    filter_upwards [hx', hy'] with r e1 e2
    have m1 := mean e1.1 e1.2.1 e2.1 e2.2.1
    have m2 := mean e1.2.2.1 e1.2.2.2 e2.2.2.1 e2.2.2.2
    exact ⟨m1.1, m1.2, m2.1, m2.2⟩

/-- For `τ = 0` the boundary condition is `b = B_obs`, `q = B_obs B_obsᵀ`. -/
theorem noisyBoundary_zero {s : Fin 2 → ℝ} (h : (Cov s).PosDef) {b : Vec3} {q : Mat3} :
    noisyBoundary Bobs Cov 0 s b q ↔ b = Bobs s ∧ q = vecMulVec (Bobs s) (Bobs s) := by
  have hset : {x : Vec3 × Mat3 | ∃ b' : Vec3,
      (b' - Bobs s) ⬝ᵥ ((Cov s)⁻¹ *ᵥ (b' - Bobs s)) ≤ (0 : ℝ) ^ 2 ∧ x = (b', vecMulVec b' b')} =
      {(Bobs s, vecMulVec (Bobs s) (Bobs s))} := by
    ext x
    constructor
    · rintro ⟨b', hb, rfl⟩
      have hz : b' - Bobs s = 0 := by
        by_contra hne
        have := h.inv.dotProduct_mulVec_pos hne
        rw [star_trivial] at this
        linarith
      rw [sub_eq_zero.mp hz]
      rfl
    · rintro rfl
      exact ⟨Bobs s, by simp, rfl⟩
  rw [noisyBoundary, hset, convexHull_singleton]
  exact Prod.mk_inj

namespace Hierarchy

/-! ## The Schur density is integrable -/

/-- On the compact closed box `I₃ + 2 S_w` has a uniform positive lower bound. -/
theorem exists_margin {ψ : Vec3 → ℝ} (hψ : C.IsSchur ψ) :
    ∃ d : ℝ, 0 < d ∧ ∀ r ∈ C.closedBox, ∀ y : Vec3, d * (y ⬝ᵥ y) ≤ y ⬝ᵥ ((1 + (2 : ℝ) • strain ψ r) *ᵥ y) := by
  let f : Vec3 × Vec3 → ℝ := fun q => q.2 ⬝ᵥ ((1 + (2 : ℝ) • strain ψ q.1) *ᵥ q.2)
  have hA : Continuous fun q : Vec3 × Vec3 => (1 : Mat3) + (2 : ℝ) • strain ψ q.1 :=
    continuous_const.add (((continuous_strain hψ.1.contDiff).comp continuous_fst).const_smul (2 : ℝ))
  have hf : Continuous f := continuous_snd.dotProduct (hA.matrix_mulVec continuous_snd)
  have hK : IsCompact (C.closedBox ×ˢ Metric.sphere (0 : Vec3) 1) := (isCompact_closedBox C).prod (isCompact_sphere _ _)
  have hne : (C.closedBox ×ˢ Metric.sphere (0 : Vec3) 1).Nonempty :=
    (closedBox_nonempty C).prod (NormedSpace.sphere_nonempty.mpr zero_le_one)
  obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
  have hpos {r : Vec3} (hr : r ∈ C.closedBox) {y : Vec3} (hy : y ≠ 0) : 0 < y ⬝ᵥ ((1 + (2 : ℝ) • strain ψ r) *ᵥ y) := by
    simpa only [star_trivial] using (hψ.2 r hr).dotProduct_mulVec_pos hy
  have hq0 : q.2 ≠ 0 := by
    intro h0
    have := mem_sphere_zero_iff_norm.mp hq.2
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hm : 0 < f q := hpos hq.1 hq0
  refine ⟨f q / 3, by positivity, fun r hr y => ?_⟩
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have h1 : f q ≤ f (r, ‖y‖⁻¹ • y) := hmin ⟨hr, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])⟩
  have h2 : f (r, ‖y‖⁻¹ • y) = ‖y‖⁻¹ * (‖y‖⁻¹ * (y ⬝ᵥ ((1 + (2 : ℝ) • strain ψ r) *ᵥ y))) := by
    simp only [f, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have h3 : f q * ‖y‖ ^ 2 ≤ y ⬝ᵥ ((1 + (2 : ℝ) • strain ψ r) *ᵥ y) := by
    calc
      _ ≤ (‖y‖⁻¹ * (‖y‖⁻¹ * (y ⬝ᵥ ((1 + (2 : ℝ) • strain ψ r) *ᵥ y)))) * ‖y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (h1.trans_eq h2) (by positivity)
      _ = _ := by field_simp
  calc
    f q / 3 * (y ⬝ᵥ y) ≤ f q / 3 * (3 * ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left (dot_le_norm_sq y) (by positivity)
    _ = f q * ‖y‖ ^ 2 := by ring
    _ ≤ _ := h3

theorem aesm_strain {ψ : Vec3 → ℝ} (hψ : ContDiff ℝ 2 ψ) (μ : Measure Vec3) : AEStronglyMeasurable (strain ψ) μ := by
  have : TopologicalSpace.PseudoMetrizableSpace Mat3 :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin 3 → Fin 3 → ℝ))
  exact (continuous_strain hψ).aestronglyMeasurable

theorem aesm_strain_pot (h : MemLp (fun s => Bobs s 2) 2 (volume.restrict C.base)) {ψ : Vec3 → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    AEStronglyMeasurable (fun r => strain ψ r *ᵥ C.pot Bobs r) (volume.restrict C.box) := by
  have hc : Continuous fun q : Mat3 × Vec3 => q.1 *ᵥ q.2 := continuous_fst.matrix_mulVec continuous_snd
  exact hc.comp_aestronglyMeasurable ((aesm_strain hψ _).prodMk (aesm_pot h))

/-- `S_w B_pot` is square-integrable in the box. -/
theorem memLp_strain_pot (h : MemLp (fun s => Bobs s 2) 2 (volume.restrict C.base)) {ψ : Vec3 → ℝ}
    (hψ : ContDiff ℝ 2 ψ) : MemLp (fun r => strain ψ r *ᵥ C.pot Bobs r) 2 (volume.restrict C.box) := by
  refine memLp_of_dot (aesm_strain_pot h hψ) ?_
  have hi : IntegrableOn (fun r => ∑ i, ∑ j, ∑ k, C.pot Bobs r j * C.pot Bobs r k * (strain ψ r i j * strain ψ r i k)) C.box :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      integrableOn_mul_continuous (integrable_mul_apply (aesm_pot h) (cutout_trace C h).2.2 j k)
        ((continuous_strain_apply hψ i j).mul (continuous_strain_apply hψ i k))
  refine hi.congr (Eventually.of_forall fun r => ?_)
  simp only [dotProduct, mulVec, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- The integrand of equation (10) is integrable. -/
theorem integrableOn_schurDensity (h : MemLp (fun s => Bobs s 2) 2 (volume.restrict C.base)) {ψ : Vec3 → ℝ}
    (hψ : C.IsSchur ψ) : IntegrableOn (C.schurDensity Bobs ψ) C.box := by
  obtain ⟨d, hd, hmargin⟩ := exists_margin hψ
  have hm := penaltyMeasurable (P := C.pot Bobs) (aesm_strain hψ.1.contDiff _)
    (aesm_strain_pot h hψ.1.contDiff) 1
  simp only [one_smul] at hm
  have hs := memLp_strain_pot h hψ.1.contDiff
  refine ((memLpDot hs hs).div_const d).mono' hm ?_
  filter_upwards [ae_restrict_mem (measurableSet_box C)] with r hr
  have hA := hψ.2 r (box_subset C hr)
  have hnn : 0 ≤ C.schurDensity Bobs ψ r := by
    unfold Cutout.schurDensity
    simpa only [star_trivial] using hA.inv.posSemidef.dotProduct_mulVec_nonneg (strain ψ r *ᵥ C.pot Bobs r)
  exact (Real.norm_of_nonneg hnn).trans_le (Shear.schurPenalty hA _ hd (hmargin r (box_subset C hr)))

/-! ## The identity for a lifted stress -/

theorem boundary_term (w b : Vec3) (hw : w 2 = 0) :
    w ⬝ᵥ (maxwellStress b *ᵥ zhat) = 1 / (4 * π) * ((w ⬝ᵥ b) * b 2) := by
  simp [dotProduct, mulVec, zhat, Fin.sum_univ_three, maxwellStress, vecMulVec_apply, Matrix.one_apply, hw]
  ring

theorem integrableOn_boundary_term {F : (Fin 2 → ℝ) → Vec3} (h : MemLp F 2 (volume.restrict C.base)) {ψ : Vec3 → ℝ}
    (hψ : ContDiff ℝ 2 ψ) :
    IntegrableOn (fun s => testField ψ (photo s) ⬝ᵥ (maxwellStress (F s) *ᵥ zhat)) C.base := by
  simp only [boundary_term _ _ (show testField ψ _ 2 = 0 from rfl)]
  simp only [dotProduct, Finset.sum_mul]
  refine Integrable.const_mul (integrable_finsetSum _ fun i _ => ?_) _
  have hc : Continuous fun s => testField ψ (photo s) i :=
    (continuous_apply i).comp ((contDiff_testField hψ).continuous.comp continuous_photo)
  have hi : IntegrableOn (fun s => F s i * F s 2) C.base := (memLp_apply h i).integrable_mul (memLp_apply h 2)
  have := hi.continuousOn_mul hc.continuousOn isCompact_Icc
  exact this.congr (Eventually.of_forall fun s => (mul_assoc _ _ _).symm)

/-- The boundary functional is the difference of the tractions of the observed field and of the potential field. -/
theorem shear_eq (h : MemLp Bobs 2 (volume.restrict C.base)) {ψ : Vec3 → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    C.shear Bobs ψ = (∫ s in C.base, testField ψ (photo s) ⬝ᵥ (maxwellStress (Bobs s) *ᵥ zhat)) -
      ∫ s in C.base, testField ψ (photo s) ⬝ᵥ (maxwellStress (C.potTrace Bobs s) *ᵥ zhat) := by
  have h2 := memLp_apply h 2
  rw [← integral_sub (integrableOn_boundary_term h hψ) (integrableOn_boundary_term (memLp_potTrace h2) hψ),
    Cutout.shear, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(cutout_trace C h2).2.1] with s hs
  simp only [boundary_term _ _ (show testField ψ _ 2 = 0 from rfl), hs, dotProduct_sub]
  ring

theorem liftedStress_apply_two (Q : Mat3) {i : Fin 3} (hi : i ≠ 2) : liftedStress Q i 2 = 1 / (4 * π) * Q i 2 := by
  simp [liftedStress, hi]

theorem frob_liftedStress (Q S : Mat3) (hs : S.IsSymm) (ht : S.trace = 0) :
    frob (liftedStress Q) S = 1 / (4 * π) * frob Q S := by
  simp only [frobTrace _ _ hs, liftedStress, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, trace_smul, trace_sub, ht,
    smul_eq_mul, mul_zero, sub_zero]

/-- The symmetric matrix with the entries of `M` on and above the diagonal. -/
def upper (M : Mat3) : Mat3 := fun i j => if i ≤ j then M i j else M j i

theorem upper_isSymm (M : Mat3) : (upper M).IsSymm := by
  ext i j
  simp only [transpose_apply, upper]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [ite_eq_right (not_le.mpr h), ite_eq_left h.le]
  · rfl
  · rw [ite_eq_left h.le, ite_eq_right (not_le.mpr h)]

theorem upper_eq {M : Mat3} (h : M.IsSymm) : upper M = M := by
  ext i j
  unfold upper
  split_ifs
  · rfl
  · exact congrFun (congrFun h.eq i) j

theorem upper_apply_two (M : Mat3) (i : Fin 3) : upper M i 2 = M i 2 := ite_eq_left (Fin.le_last i)

theorem frob_sub (M N S : Mat3) : frob (M - N) S = frob M S - frob N S := by
  simp only [frob, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- The identity `𝓘(w) = -(1/4π) ∫ (Q - B_pot B_potᵀ) : S_w` for a second moment `Q` that is symmetric almost everywhere, whose
lifted stress is balanced by any integrable pressure and any vertical force, and whose entries `Q_xz`, `Q_yz` have the boundary
values `B_x B_z`, `B_y B_z` of the observed field. -/
theorem lifted_identity (h : MemLp Bobs 2 (volume.restrict C.base)) {Q : Vec3 → Mat3}
    (hsym : ∀ᵐ r ∂volume.restrict C.box, (Q r).IsSymm) (hQ : ∀ i j, IntegrableOn (fun r => Q r i j) C.box)
    (hp : IntegrableOn p C.box) (hbal : IsBalanced C.box g (fun r => liftedStress (Q r)) p ρ)
    {Q₀ : (Fin 2 → ℝ) → Mat3} (htr : HasStressTrace C.base Q Q₀)
    (hQ₀ : ∀ i : Fin 3, i ≠ 2 → ∀ᵐ s ∂volume.restrict C.base, Q₀ s i 2 = Bobs s i * Bobs s 2) {ψ : Vec3 → ℝ}
    (hψ : C.IsTest ψ) :
    IntegrableOn (fun r => frob (Q r - vecMulVec (C.pot Bobs r) (C.pot Bobs r)) (strain ψ r)) C.box ∧
      C.shear Bobs ψ = -(1 / (4 * π)) *
        ∫ r in C.box, frob (Q r - vecMulVec (C.pot Bobs r) (C.pot Bobs r)) (strain ψ r) := by
  have h2 := memLp_apply h 2
  have hc := hψ.contDiff
  let M : Vec3 → Mat3 := fun r => upper (liftedStress (Q r))
  have hLsymm {q : Mat3} (hq : q.IsSymm) : (liftedStress q).IsSymm := by
    simp only [IsSymm, liftedStress, transpose_smul, transpose_sub, hq.eq, transpose_one]
  have hMae : ∀ᵐ r ∂volume.restrict C.box, M r = liftedStress (Q r) := by
    filter_upwards [hsym] with r hr using upper_eq (hLsymm hr)
  have hL (i j : Fin 3) : IntegrableOn (fun r => liftedStress (Q r) i j) C.box := by
    have htrace : IntegrableOn (fun r => (Q r).trace) C.box := integrable_finsetSum _ fun i _ => hQ i i
    refine (((hQ i j).sub ((htrace.const_mul (1 / 2)).mul_const ((1 : Mat3) i j))).const_mul (1 / (4 * π))).congr
      (Eventually.of_forall fun r => ?_)
    simp [liftedStress]
  have hM (i j : Fin 3) : IntegrableOn (fun r => M r i j) C.box :=
    (hL i j).congr (hMae.mono fun r hr => (congrFun (congrFun hr i) j).symm)
  have hbal' : WeakDiv C.box (fun r => M r - p r • (1 : Mat3)) fun r => (ρ r * g (r 2)) • zhat := by
    intro φ hφ hφc hφs
    rw [← hbal.balance φ hφ hφc hφs]
    refine integral_congr_ae ?_
    filter_upwards [hMae] with r hr
    rw [hr]
  have htrM : ∀ i : Fin 3, i ≠ 2 → AEStronglyMeasurable (fun s => maxwellStress (Bobs s) i 2) (volume.restrict C.base) ∧
      Tendsto (fun z => ∫⁻ s in C.base, ENNReal.ofReal |M (lift s z) i 2 - maxwellStress (Bobs s) i 2|) toPhotosphere
        (𝓝 0) := by
    intro i hi
    have he (b : Vec3) : maxwellStress b i 2 = 1 / (4 * π) * (b i * b 2) := by
      rw [← liftedStress_vecMulVec, liftedStress_apply_two _ hi, vecMulVec_apply]
    simp only [he, M, upper_apply_two, liftedStress_apply_two _ hi]
    refine ⟨((aesm_apply h.aestronglyMeasurable i).mul (aesm_apply h.aestronglyMeasurable 2)).const_mul _, ?_⟩
    have hpi : (0 : ℝ) ≤ 1 / (4 * π) := by positivity
    have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 / (4 * π))) (htr i 2).2 (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hlim
    refine hlim.congr fun z => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hQ₀ i hi] with s hs
    rw [hs, ← ENNReal.ofReal_mul hpi, ← mul_sub, abs_mul, abs_of_nonneg hpi]
  have h1 := box_identity C (fun r => upper_isSymm _) hM hp hbal' htrM hψ
  have h3 := pot_identity C h2 hψ
  have hPP (i j : Fin 3) := integrable_mul_apply (aesm_pot h2) (cutout_trace C h2).2.2 i j
  have hI1 : IntegrableOn (fun r => frob (Q r) (strain ψ r)) C.box := integrableOn_frob hQ hc
  have hI2 : IntegrableOn (fun r => frob (vecMulVec (C.pot Bobs r) (C.pot Bobs r)) (strain ψ r)) C.box :=
    integrableOn_frob hPP hc
  have e1 : ∫ r in C.box, frob (M r) (strain ψ r) = 1 / (4 * π) * ∫ r in C.box, frob (Q r) (strain ψ r) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hMae] with r hr
    rw [hr, frob_liftedStress _ _ (strain_isSymm ψ r) (strain_trace hc r)]
  have e2 : ∫ r in C.box, frob (maxwellStress (C.pot Bobs r)) (strain ψ r) =
      1 / (4 * π) * ∫ r in C.box, frob (vecMulVec (C.pot Bobs r) (C.pot Bobs r)) (strain ψ r) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only [← liftedStress_vecMulVec, frob_liftedStress _ _ (strain_isSymm ψ r) (strain_trace hc r)]
  simp only [frob_sub]
  refine ⟨hI1.sub hI2, ?_⟩
  rw [integral_sub hI1 hI2, shear_eq h hc]
  rw [e1] at h1
  rw [e2] at h3
  linarith

/-! ## Weak duality -/

/-- Weak duality at a feasible point with exact boundary values. -/
theorem schurBound_le_objective (h : MemLp Bobs 2 (volume.restrict C.base)) {ψ : Vec3 → ℝ} (hψ : C.IsSchur ψ)
    {x : ShorPoint} {U : (Fin 2 → ℝ) → Vec3 → Mat3 → Prop} (hx : x.IsFeasible C.box C.box C.base g U)
    (hU : ∀ᵐ s ∂volume.restrict C.base, ∀ b q, U s b q → q = vecMulVec (Bobs s) (Bobs s)) :
    C.schurBound Bobs ψ ≤ x.objective C.box (C.pot Bobs) := by
  have h2 := memLp_apply h 2
  obtain ⟨B₀, Q₀, -, hQ₀, hb⟩ := hx.boundary
  have hsym : ∀ᵐ r ∂volume.restrict C.box, (x.Q r).IsSymm := by
    filter_upwards [hx.moment] with r hr
    have h1 := (thm3_objective_nonneg_proof _ _ 0 hr).1.isHermitian.add
      ((posSemidef_vecMulVec_self_star (x.B r)).isHermitian)
    rw [star_trivial, sub_add_cancel] at h1
    exact isHermitian_iff_isSymm.mp h1
  obtain ⟨hfrob, hI⟩ := lifted_identity h hsym hx.integrable hx.pressure hx.balanced hQ₀ (fun i _ => by
    filter_upwards [hb, hU] with s hs hs'
    rw [hs' _ _ hs, vecMulVec_apply]) hψ.1
  obtain ⟨-, hobj⟩ := feasible_integrable Subset.rfl hx (memLp_pot h2)
  have hpen := integrableOn_schurDensity h2 hψ
  have hle := integral_mono_ae (hpen.const_mul (-(1 / (2 * π))))
    ((hobj.const_mul (1 / (8 * π))).add (hfrob.const_mul (1 / (4 * π)))) (by
      filter_upwards [hx.moment, ae_restrict_mem (measurableSet_box C)] with r hr hrb
      exact thm3_dual_pointwise_proof _ _ _ _ hr (strain_isSymm ψ r) (hψ.2 r (box_subset C hrb)))
  rw [integral_add' (hobj.const_mul _) (hfrob.const_mul _)] at hle
  simp only [integral_const_mul] at hle
  rw [Cutout.schurBound, hI, ShorPoint.objective]
  linarith

end Hierarchy

/-- **Theorem 2B**, the uniform margin: for `w` in `𝒞_Schur` the matrix `I₃ + 2 S_w` is at least `δ I₃` on the closed box, with one
`δ > 0`. -/
theorem schur_margin {ψ : Vec3 → ℝ} (hψ : C.IsSchur ψ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ C.closedBox, (1 + (2 : ℝ) • strain ψ r - δ • (1 : Mat3)).PosSemidef := by
  obtain ⟨d, hd, h⟩ := Hierarchy.exists_margin hψ
  refine ⟨d, hd, fun r hr => PosSemidef.of_dotProduct_mulVec_nonneg ((hψ.2 r hr).isHermitian.sub ?_) fun y => ?_⟩
  · ext i j
    simp [conjTranspose_apply, one_apply, eq_comm]
  · have := h r hr y
    rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    linarith

/-- **Theorem 3 (2)**, weak duality, without any equilibrium: `𝒥(w) ≤ E_LB^Shor(𝒦_MHS^free)` for every `w` in `𝒞_Schur`, if the
observed values are square-integrable and the boundary values are exact (`τ = 0`, with positive definite covariances). -/
theorem schurBound_le_shorBound (h : MemLp Bobs 2 (volume.restrict C.base)) (hC : ∀ s ∈ C.base, (Cov s).PosDef)
    {ψ : Vec3 → ℝ} (hψ : C.IsSchur ψ) :
    ((C.schurBound Bobs ψ : ℝ) : EReal) ≤ C.shorBound g Bobs Cov 0 univ := by
  refine le_sInf ?_
  rintro e ⟨x, hx, -, rfl⟩
  refine EReal.coe_le_coe_iff.mpr (Hierarchy.schurBound_le_objective h hψ hx ?_)
  filter_upwards [ae_restrict_mem (Hierarchy.measurableSet_base C)] with s hs b q hq
  exact ((noisyBoundary_zero (hC s hs)).mp hq).2

namespace Hierarchy

/-! ## The operator norm of the strain -/

theorem eucl_nonneg (v : Vec3) : 0 ≤ eucl v := Real.sqrt_nonneg _

theorem dot_self_eq (v : Vec3) : v ⬝ᵥ v = eucl v ^ 2 := (Real.sq_sqrt (dotSelfNN v)).symm

theorem eucl_smul (c : ℝ) (v : Vec3) : eucl (c • v) = |c| * eucl v := by
  rw [eucl, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, eucl]

theorem abs_dot_le (u v : Vec3) : |u ⬝ᵥ v| ≤ eucl u * eucl v := by
  rw [eucl, eucl, ← Real.sqrt_mul (dotSelfNN u)]
  refine Real.abs_le_sqrt ?_
  simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

theorem eucl_mulVec_le {S : Mat3} {K : ℝ} (h : ∀ i j, |S i j| ≤ K) (v : Vec3) : eucl (S *ᵥ v) ≤ 3 * K * eucl v := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (h 0 0)
  have h1 (i : Fin 3) : (S *ᵥ v) i * (S *ᵥ v) i ≤ 3 * K ^ 2 * (v ⬝ᵥ v) := by
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (S i) v
    have h3 : ∑ j, S i j ^ 2 ≤ 3 * K ^ 2 := by
      calc
        _ ≤ ∑ _j : Fin 3, K ^ 2 := Finset.sum_le_sum fun j _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
        _ = _ := by simp
    have h4 : ∑ j, v j ^ 2 = v ⬝ᵥ v := by simp only [dotProduct, sq]
    rw [h4] at h2
    rw [← sq]
    exact h2.trans (mul_le_mul_of_nonneg_right h3 (dotSelfNN v))
  have h5 : (S *ᵥ v) ⬝ᵥ (S *ᵥ v) ≤ (3 * K) ^ 2 * (v ⬝ᵥ v) := by
    rw [dotProduct, Fin.sum_univ_three]
    linarith [h1 0, h1 1, h1 2]
  calc
    _ ≤ √((3 * K) ^ 2 * (v ⬝ᵥ v)) := Real.sqrt_le_sqrt h5
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), eucl]

theorem opNorm_bddAbove (S : Mat3) : BddAbove {x | ∃ v, eucl v ≤ 1 ∧ x = eucl (S *ᵥ v)} := by
  have h (i j : Fin 3) : |S i j| ≤ ∑ i, ∑ j, |S i j| :=
    (Finset.single_le_sum (f := fun j => |S i j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |S i j|) (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
        (Finset.mem_univ i))
  refine ⟨3 * ∑ i, ∑ j, |S i j|, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact (eucl_mulVec_le h v).trans (mul_le_of_le_one_right (by positivity) hv)

theorem opNorm_nonneg (S : Mat3) : 0 ≤ opNorm S := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨v, -, rfl⟩
  exact eucl_nonneg _

theorem opNorm_le {S : Mat3} {K : ℝ} (h : ∀ i j, |S i j| ≤ K) : opNorm S ≤ 3 * K := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (h 0 0)
  refine csSup_le ⟨_, 0, by simp [eucl], rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact (eucl_mulVec_le h v).trans (mul_le_of_le_one_right (by positivity) hv)

theorem eucl_mulVec_le_opNorm (S : Mat3) (v : Vec3) : eucl (S *ᵥ v) ≤ opNorm S * eucl v := by
  rcases (eucl_nonneg v).eq_or_lt with h0 | hpos
  · have hv : v ⬝ᵥ v = 0 := by rw [dot_self_eq, ← h0]; norm_num
    rw [dotProduct_self_eq_zero.mp hv]
    simp [eucl]
  · have h1 : eucl (S *ᵥ ((eucl v)⁻¹ • v)) ≤ opNorm S := by
      refine le_csSup (opNorm_bddAbove S) ⟨_, ?_, rfl⟩
      rw [eucl_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    rw [mulVec_smul, eucl_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos] at h1
    linarith

theorem abs_quadratic_le_opNorm (S : Mat3) (v : Vec3) : |v ⬝ᵥ (S *ᵥ v)| ≤ opNorm S * (v ⬝ᵥ v) := by
  calc
    _ ≤ eucl v * eucl (S *ᵥ v) := abs_dot_le _ _
    _ ≤ eucl v * (opNorm S * eucl v) := mul_le_mul_of_nonneg_left (eucl_mulVec_le_opNorm S v) (eucl_nonneg v)
    _ = _ := by rw [dot_self_eq]; ring

theorem strain_bound (C : Cutout) {ψ : Vec3 → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    ∃ K, ∀ r ∈ C.closedBox, ∀ i j, |strain ψ r i j| ≤ K := by
  have hc : Continuous fun r => (fun i j => strain ψ r i j : Fin 3 → Fin 3 → ℝ) :=
    continuous_pi fun i => continuous_pi fun j => continuous_strain_apply hψ i j
  obtain ⟨K, hK⟩ := (isCompact_closedBox C).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨K, fun r hr i j => ?_⟩
  have h1 := norm_le_pi_norm (fun i j => strain ψ r i j : Fin 3 → Fin 3 → ℝ) i
  have h2 := norm_le_pi_norm (fun j => strain ψ r i j) j
  exact (h2.trans h1).trans (hK r hr)

theorem strainNorm_nonneg (C : Cutout) (ψ : Vec3 → ℝ) : 0 ≤ C.strainNorm ψ := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨r, -, rfl⟩
  exact opNorm_nonneg _

theorem opNorm_le_strainNorm {ψ : Vec3 → ℝ} (hψ : ContDiff ℝ 2 ψ) {r : Vec3} (hr : r ∈ C.box) :
    opNorm (strain ψ r) ≤ C.strainNorm ψ := by
  obtain ⟨K, hK⟩ := strain_bound C hψ
  refine le_csSup ⟨3 * K, ?_⟩ (mem_image_of_mem _ hr)
  rintro _ ⟨s, hs, rfl⟩
  exact opNorm_le (hK s (box_subset C hs))

theorem closure_box (C : Cutout) : closure C.box = C.closedBox := by
  rw [Cutout.box, openBox, closure_pi_set, Cutout.closedBox, ← pi_univ_Icc]
  refine pi_congr rfl fun i _ => closure_Ioo ?_
  fin_cases i
  · exact (C.lo_lt_hi 0).ne
  · exact (C.lo_lt_hi 1).ne
  · exact C.H_pos.ne

/-- `|v · S_w v| ≤ ‖S_w‖ |v|²` on the closed box. -/
theorem abs_quadratic_le_strainNorm {ψ : Vec3 → ℝ} (hψ : ContDiff ℝ 2 ψ) {r : Vec3} (hr : r ∈ C.closedBox) (v : Vec3) :
    |v ⬝ᵥ (strain ψ r *ᵥ v)| ≤ C.strainNorm ψ * (v ⬝ᵥ v) := by
  have hc : Continuous fun r => |v ⬝ᵥ (strain ψ r *ᵥ v)| :=
    (continuous_const.dotProduct ((continuous_strain hψ).matrix_mulVec continuous_const)).abs
  have hcl : IsClosed {r | |v ⬝ᵥ (strain ψ r *ᵥ v)| ≤ C.strainNorm ψ * (v ⬝ᵥ v)} := isClosed_le hc continuous_const
  have hsub : C.box ⊆ {r | |v ⬝ᵥ (strain ψ r *ᵥ v)| ≤ C.strainNorm ψ * (v ⬝ᵥ v)} := fun s hs =>
    (abs_quadratic_le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (opNorm_le_strainNorm hψ hs) (dotSelfNN v))
  rw [← closure_box] at hr
  exact hcl.closure_subset_iff.mpr hsub hr

/-! ## Multiples of a test field -/

theorem testField_smul (t : ℝ) (ψ : Vec3 → ℝ) : testField (t • ψ) = t • testField ψ := by
  funext x
  ext i
  fin_cases i <;> simp [testField, fderiv_const_smul_field]

theorem strain_smul (t : ℝ) (ψ : Vec3 → ℝ) (r : Vec3) : strain (t • ψ) r = t • strain ψ r := by
  ext i j
  simp only [strain, symJac, pd, testField_smul, fderiv_const_smul_field, Matrix.smul_apply, _root_.smul_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

theorem isTest_smul {ψ : Vec3 → ℝ} (h : C.IsTest ψ) (t : ℝ) : C.IsTest (t • ψ) where
  contDiff := contDiff_const.smul h.contDiff
  wall r hr hr' hz := by
    obtain ⟨h1, h2⟩ := h.wall r hr hr' hz
    rw [fderiv_const_smul_field, _root_.Pi.smul_apply, h1, _root_.Pi.smul_apply, h2]
    simp

theorem isTest_zero (C : Cutout) : C.IsTest 0 where
  contDiff := contDiff_const
  wall _ _ _ _ := ⟨rfl, fderiv_const_apply 0⟩

theorem shear_smul (Bobs : (Fin 2 → ℝ) → Vec3) (t : ℝ) (ψ : Vec3 → ℝ) : C.shear Bobs (t • ψ) = t * C.shear Bobs ψ := by
  simp only [Cutout.shear, testField_smul, Pi.smul_apply, smul_dotProduct, smul_eq_mul, mul_assoc, integral_const_mul]
  ring

/-- Multiples of a test field reach the quadratic bound up to any `ε > 0`, inside `𝒞_Schur`. -/
theorem exists_schur_multiple (h : MemLp (fun s => Bobs s 2) 2 (volume.restrict C.base)) {ψ : Vec3 → ℝ} (hψ : C.IsTest ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, C.IsSchur (t • ψ) ∧ C.quadraticBound Bobs ψ - ε < C.schurBound Bobs (t • ψ) := by
  rw [QuadraticBound.quadraticBound_eq]
  have hc := hψ.contDiff
  let S : Vec3 → Mat3 := C.closedBox.indicator (strain ψ)
  have hS {r : Vec3} (hr : r ∈ C.closedBox) : S r = strain ψ r := indicator_of_mem hr _
  have hS0 {r : Vec3} (hr : r ∉ C.closedBox) : S r = 0 := indicator_of_notMem hr _
  have hae : ∀ᵐ r ∂volume.restrict C.box, S r = strain ψ r := by
    filter_upwards [ae_restrict_mem (measurableSet_box C)] with r hr using hS (box_subset C hr)
  obtain ⟨t, h1, -, h3⟩ := thm3_J_ge_closedForm_proof (volume.restrict C.box) (C.pot Bobs) S
    (fun r => by
      by_cases hr : r ∈ C.closedBox
      · rw [hS hr]; exact strain_isSymm ψ r
      · rw [hS0 hr]; exact isSymm_zero)
    ((aesm_strain hc _).congr (hae.mono fun r hr => hr.symm)) (C.strainNorm ψ) (strainNorm_nonneg C ψ)
    (fun r v => by
      by_cases hr : r ∈ C.closedBox
      · rw [hS hr]; exact abs_quadratic_le_strainNorm hc hr v
      · rw [hS0 hr, zero_mulVec, dotProduct_zero, abs_zero]
        exact mul_nonneg (strainNorm_nonneg C ψ) (dotSelfNN v))
    ((memLp_strain_pot h hc).ae_eq (hae.mono fun r hr => by simp only [hr])) (C.shear Bobs ψ) ε hε
  refine ⟨t, ⟨isTest_smul hψ t, fun r hr => ?_⟩, ?_⟩
  · rw [strain_smul, ← hS hr]
    exact h1 r
  · have e1 : ∫ r in C.box, (S r *ᵥ C.pot Bobs r) ⬝ᵥ (S r *ᵥ C.pot Bobs r) =
        ∫ r in C.box, (strain ψ r *ᵥ C.pot Bobs r) ⬝ᵥ (strain ψ r *ᵥ C.pot Bobs r) :=
      integral_congr_ae (hae.mono fun r hr => by simp only [hr])
    have e2 : ∫ r in C.box, ((t • S r) *ᵥ C.pot Bobs r) ⬝ᵥ ((1 + (2 : ℝ) • (t • S r))⁻¹ *ᵥ ((t • S r) *ᵥ C.pot Bobs r)) =
        ∫ r in C.box, C.schurDensity Bobs (t • ψ) r :=
      integral_congr_ae (hae.mono fun r hr => by simp only [hr, Cutout.schurDensity, strain_smul])
    rw [e1, e2, ← shear_smul] at h3
    exact h3

end Hierarchy

/-- **Theorem 3 (2)**, the chain (14), for exact boundary values (`τ = 0`, with positive definite covariances), any two classes
`K₁ ⊆ K₂` and every equilibrium of the class `K₁`: `Ẽ_free ≥ E^Shor(K₁) ≥ E^Shor(K₂) ≥ sup 𝒥 ≥ sup E_LB^{(C₁, C₂)} ≥ 0`. In the paper
`K₁` is `𝒦_MHS⁺` and `K₂` is `𝒦_MHS^free`, with the same condition on the regularity of `p` and `ρ` in both. -/
theorem shor_hierarchy {K₁ K₂ : Set ShorPoint} (hK : K₁ ⊆ K₂) (h : C.IsEquilibrium g B p ρ Bobs)
    (h₁ : physicalPoint B p ρ ∈ K₁) (hC : ∀ s ∈ C.base, (Cov s).PosDef) :
    C.shorBound g Bobs Cov 0 K₁ ≤ ((C.freeEnergy B Bobs : ℝ) : EReal) ∧
      C.shorBound g Bobs Cov 0 K₂ ≤ C.shorBound g Bobs Cov 0 K₁ ∧
      sSup {e : EReal | ∃ ψ, C.IsSchur ψ ∧ e = ((C.schurBound Bobs ψ : ℝ) : EReal)} ≤ C.shorBound g Bobs Cov 0 K₂ ∧
      sSup {e : EReal | ∃ ψ, C.IsTest ψ ∧ e = ((C.quadraticBound Bobs ψ : ℝ) : EReal)} ≤
        sSup {e : EReal | ∃ ψ, C.IsSchur ψ ∧ e = ((C.schurBound Bobs ψ : ℝ) : EReal)} ∧
      0 ≤ sSup {e : EReal | ∃ ψ, C.IsTest ψ ∧ e = ((C.quadraticBound Bobs ψ : ℝ) : EReal)} := by
  have hobs := h.memLp_obs
  have hmono {K K' : Set ShorPoint} (hKK : K ⊆ K') : C.shorBound g Bobs Cov 0 K' ≤ C.shorBound g Bobs Cov 0 K := by
    refine sInf_le_sInf ?_
    rintro e ⟨x, hx, hxK, he⟩
    exact ⟨x, hx, hKK hxK, he⟩
  refine ⟨(shorBound_le hobs hC K₁ le_rfl).2 Bobs h h₁ (Eventually.of_forall fun s => by simp), hmono hK, ?_, ?_, ?_⟩
  · refine sSup_le ?_
    rintro e ⟨ψ, hψ, rfl⟩
    exact (schurBound_le_shorBound hobs hC hψ).trans (hmono (subset_univ K₂))
  · refine sSup_le ?_
    rintro e ⟨ψ, hψ, rfl⟩
    refine le_of_forall_lt fun c hc => ?_
    obtain ⟨q, hcq, hq⟩ := EReal.lt_iff_exists_real_btwn.mp hc
    obtain ⟨t, ht, hlt⟩ := Hierarchy.exists_schur_multiple (Hierarchy.memLp_apply hobs 2) hψ
      (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hq))
    rw [sub_sub_cancel] at hlt
    exact (hcq.trans (EReal.coe_lt_coe_iff.mpr hlt)).trans_le (le_sSup ⟨t • ψ, ht, rfl⟩)
  · refine le_trans ?_ (le_sSup ⟨0, Hierarchy.isTest_zero C, rfl⟩)
    rw [QuadraticBound.quadraticBound_eq]
    exact EReal.coe_nonneg.mpr (sq_nonneg _)

end SolarMHSVirial

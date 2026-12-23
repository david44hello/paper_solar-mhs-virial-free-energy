-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs
public import SolarMHSVirial.Proofs.Harmonic
public import SolarMHSVirial.Proofs.Kernels
public import SolarMHSVirial.Main.Trace
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Constructions.HaarToSphere

public section

/-!
# Lemma 0 (1): the logarithmic singularity at the edge of the cutout

Over the point `s` of the rectangle the source is split into its value `f s` and the rest. The rest is at most `K |t|^α` at the
distance `|t|` from `s`, so its field is bounded by `K ∫ |t|^(α - 2)`. The field of the constant source is known in closed form,
and each of its terms `arsinh (v / √(u² + z²))` is at most logarithmic in the distance to the edge.
-/

namespace SolarMHSVirial

open Matrix Real MeasureTheory Set Filter Topology

namespace Edge

open PotentialField

/-! ## The edge -/

theorem mem_frontier {C : Cutout} {s : Plane} (hs : s ∈ C.base) {i : Fin 2} (h : s i = C.lo i ∨ s i = C.hi i) :
    s ∈ frontier C.base := by
  have hc : IsClosed C.base := isClosed_Icc
  rw [hc.frontier_eq]
  refine ⟨hs, fun hint => ?_⟩
  have h1 : s i ∈ Ioo (C.lo i) (C.hi i) := by
    rw [Cutout.base, ← pi_univ_Icc, interior_pi_set finite_univ] at hint
    have h2 : s i ∈ interior (Icc (C.lo i) (C.hi i)) := hint i (mem_univ i)
    rwa [interior_Icc] at h2
  rcases h with h | h
  · exact h1.1.ne' h
  · exact h1.2.ne h

theorem frontier_cases {C : Cutout} {s : Plane} (hs : s ∈ frontier C.base) :
    s ∈ C.base ∧ ∃ i, s i = C.lo i ∨ s i = C.hi i := by
  have hc : IsClosed C.base := isClosed_Icc
  rw [hc.frontier_eq] at hs
  refine ⟨hs.1, ?_⟩
  by_contra hne
  push Not at hne
  refine hs.2 ?_
  rw [Cutout.base, ← pi_univ_Icc, interior_pi_set finite_univ]
  intro i _
  change s i ∈ interior (Icc (C.lo i) (C.hi i))
  rw [interior_Icc]
  exact ⟨lt_of_le_of_ne (hs.1.1 i) (hne i).1.symm, lt_of_le_of_ne (hs.1.2 i) (hne i).2⟩

theorem edge_isCompact (C : Cutout) : IsCompact C.edge := by
  have hc : IsClosed C.base := isClosed_Icc
  have hb : IsCompact C.base := isCompact_Icc
  exact (hb.of_isClosed_subset isClosed_frontier hc.frontier_subset).image photoContinuous

theorem edge_nonempty (C : Cutout) : C.edge.Nonempty :=
  ⟨photo C.lo, C.lo, mem_frontier (i := 0) ⟨le_rfl, fun i => (C.lo_lt_hi i).le⟩ (Or.inl rfl), rfl⟩

/-- The point of the photosphere below `r`. -/
def foot (r : Vec3) : Plane := ![r 0, r 1]

theorem lift_foot (r : Vec3) : lift (foot r) (r 2) = r := by
  ext i
  fin_cases i <;> simp [lift, foot]

theorem box_bounds {C : Cutout} {r : Vec3} (hr : r ∈ C.box) :
    (C.lo 0 < r 0 ∧ r 0 < C.hi 0) ∧ (C.lo 1 < r 1 ∧ r 1 < C.hi 1) ∧ 0 < r 2 ∧ r 2 < C.H :=
  ⟨hr 0 (mem_univ _), hr 1 (mem_univ _), hr 2 (mem_univ _)⟩

theorem foot_mem {C : Cutout} {r : Vec3} (hr : r ∈ C.box) : foot r ∈ C.base := by
  obtain ⟨h0, h1, -⟩ := box_bounds hr
  constructor
  · intro i
    fin_cases i
    · exact h0.1.le
    · exact h1.1.le
  · intro i
    fin_cases i
    · exact h0.2.le
    · exact h1.2.le

/-- The height is at most the distance to the edge. -/
theorem height_le_infDist (C : Cutout) (r : Vec3) : r 2 ≤ Metric.infDist r C.edge := by
  rw [Metric.le_infDist (edge_nonempty C)]
  rintro _ ⟨s, -, rfl⟩
  have h := dist_le_pi_dist r (photo s) 2
  rw [Real.dist_eq] at h
  have h2 : photo s 2 = 0 := rfl
  rw [h2, sub_zero] at h
  exact (le_abs_self _).trans h

theorem infDist_le_eucl {C : Cutout} (r : Vec3) {s : Plane} (hs : s ∈ frontier C.base) :
    Metric.infDist r C.edge ≤ eucl (r - photo s) := by
  refine (Metric.infDist_le_dist_of_mem (mem_image_of_mem photo hs)).trans ?_
  rw [dist_eq_norm]
  exact normBound _

/-- The distance to the edge is at most the distance to each of the four sides. -/
theorem infDist_le_side_zero {C : Cutout} {r : Vec3} (hr : r ∈ C.box) {c : ℝ} (hc : c = C.lo 0 ∨ c = C.hi 0) :
    Metric.infDist r C.edge ≤ √((r 0 - c) ^ 2 + r 2 ^ 2) := by
  obtain ⟨h0, h1, -⟩ := box_bounds hr
  have hl := (C.lo_lt_hi 0).le
  have hs : (![c, r 1] : Plane) ∈ C.base := by
    constructor
    · intro i
      fin_cases i
      · rcases hc with rfl | rfl
        · exact le_rfl
        · exact hl
      · exact h1.1.le
    · intro i
      fin_cases i
      · rcases hc with rfl | rfl
        · exact hl
        · exact le_rfl
      · exact h1.2.le
  refine (infDist_le_eucl r (mem_frontier hs (i := 0) hc)).trans_eq ?_
  unfold eucl
  congr 1
  simp [photo, dotProduct, Fin.sum_univ_three]
  ring

theorem infDist_le_side_one {C : Cutout} {r : Vec3} (hr : r ∈ C.box) {c : ℝ} (hc : c = C.lo 1 ∨ c = C.hi 1) :
    Metric.infDist r C.edge ≤ √((r 1 - c) ^ 2 + r 2 ^ 2) := by
  obtain ⟨h0, h1, -⟩ := box_bounds hr
  have hl := (C.lo_lt_hi 1).le
  have hs : (![r 0, c] : Plane) ∈ C.base := by
    constructor
    · intro i
      fin_cases i
      · exact h0.1.le
      · rcases hc with rfl | rfl
        · exact le_rfl
        · exact hl
    · intro i
      fin_cases i
      · exact h0.2.le
      · rcases hc with rfl | rfl
        · exact hl
        · exact le_rfl
  refine (infDist_le_eucl r (mem_frontier hs (i := 1) hc)).trans_eq ?_
  unfold eucl
  congr 1
  simp [photo, dotProduct, Fin.sum_univ_three]
  ring

/-! ## The logarithm -/

theorem abs_arsinh_div_le {a L d q : ℝ} (ha : |a| ≤ L) (hd : 0 < d) (hq : d ≤ q) :
    |arsinh (a / q)| ≤ arsinh (L / d) := by
  have hq0 : 0 < q := hd.trans_le hq
  have h : |a / q| ≤ L / d := by
    rw [abs_div, abs_of_pos hq0]
    exact div_le_div₀ ((abs_nonneg _).trans ha) ha hd hq
  rw [abs_le] at h ⊢
  rw [← arsinh_neg]
  exact ⟨arsinh_le_arsinh.mpr h.1, arsinh_le_arsinh.mpr h.2⟩

/-- `arsinh (L/d)` is at most logarithmic in `d`. -/
theorem arsinh_div_le {L D d : ℝ} (hL : 0 ≤ L) (hd : 0 < d) (hD : d ≤ D) :
    arsinh (L / d) ≤ log (D + 2 * L) + |log d| := by
  have hx : 0 ≤ L / d := by positivity
  have hs : √(1 + (L / d) ^ 2) ≤ 1 + L / d := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have h1 : arsinh (L / d) ≤ log ((d + 2 * L) / d) := by
    unfold arsinh
    refine Real.log_le_log (by positivity) ?_
    have : (d + 2 * L) / d = 1 + 2 * (L / d) := by field_simp
    rw [this]
    linarith
  rw [Real.log_div (by positivity) hd.ne'] at h1
  have h2 : log (d + 2 * L) ≤ log (D + 2 * L) := Real.log_le_log (by positivity) (by linarith)
  have h3 := neg_abs_le (log d)
  linarith

/-- The horizontal kernel of a rectangle is at most logarithmic. -/
theorem abs_Gx_le {u1 u2 v1 v2 z L d : ℝ} (hd : 0 < d) (hv1 : |v1| ≤ L) (hv2 : |v2| ≤ L)
    (hu1 : d ≤ √(u1 ^ 2 + z ^ 2)) (hu2 : d ≤ √(u2 ^ 2 + z ^ 2)) :
    2 * π * |Gx u1 u2 v1 v2 z| ≤ 4 * arsinh (L / d) := by
  have hπ := Real.pi_pos
  have h1 := abs_le.mp (abs_arsinh_div_le hv1 hd hu1)
  have h2 := abs_le.mp (abs_arsinh_div_le hv1 hd hu2)
  have h3 := abs_le.mp (abs_arsinh_div_le hv2 hd hu1)
  have h4 := abs_le.mp (abs_arsinh_div_le hv2 hd hu2)
  unfold Gx
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * π)), ← mul_assoc, mul_one_div_cancel (by positivity), one_mul,
    abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

theorem abs_Gy_le {u1 u2 v1 v2 z L d : ℝ} (hd : 0 < d) (hu1 : |u1| ≤ L) (hu2 : |u2| ≤ L)
    (hv1 : d ≤ √(v1 ^ 2 + z ^ 2)) (hv2 : d ≤ √(v2 ^ 2 + z ^ 2)) :
    2 * π * |Gy u1 u2 v1 v2 z| ≤ 4 * arsinh (L / d) := by
  have hπ := Real.pi_pos
  have h1 := abs_le.mp (abs_arsinh_div_le hu1 hd hv1)
  have h2 := abs_le.mp (abs_arsinh_div_le hu1 hd hv2)
  have h3 := abs_le.mp (abs_arsinh_div_le hu2 hd hv1)
  have h4 := abs_le.mp (abs_arsinh_div_le hu2 hd hv2)
  unfold Gy
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * π)), ← mul_assoc, mul_one_div_cancel (by positivity), one_mul,
    abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-! ## The field of the constant source -/

/-- An integral over the rectangle `Σ₀` as an iterated integral. -/
theorem integral_base (C : Cutout) {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    ∫ s in C.base, g (s 0, s 1) = ∫ x in C.lo 0..C.hi 0, ∫ y in C.lo 1..C.hi 1, g (x, y) := by
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  have hset : C.base = e ⁻¹' (Icc (C.lo 0) (C.hi 0) ×ˢ Icc (C.lo 1) (C.hi 1)) := by
    ext s
    simp only [Cutout.base, mem_Icc, Pi.le_def, Fin.forall_fin_two, mem_preimage, mem_prod]
    change _ ↔ (C.lo 0 ≤ s 0 ∧ s 0 ≤ C.hi 0) ∧ C.lo 1 ≤ s 1 ∧ s 1 ≤ C.hi 1
    tauto
  have hfun : (fun s : Plane => g (s 0, s 1)) = fun s => g (e s) := rfl
  rw [hfun, hset, he.setIntegral_preimage_emb e.measurableEmbedding g, Measure.volume_eq_prod,
    setIntegral_prod g (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)),
    intervalIntegral.integral_of_le (C.lo_lt_hi 0).le, integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [intervalIntegral.integral_of_le (C.lo_lt_hi 1).le, integral_Icc_eq_integral_Ioc]

theorem kernel_eq_rpow {v : Vec3} (hv : 0 < v 2) (i : Fin 3) :
    kernel v i = v i / (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ^ (3 / 2 : ℝ) := by
  have h : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three]
    ring
  have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by positivity
  rw [kern_rpow_three_halves hpos, kernel, Pi.smul_apply, smul_eq_mul, eucl, h, pow_succ, Real.sq_sqrt hpos.le,
    div_eq_inv_mul]

theorem integral_kernel_zero (C : Cutout) {r : Vec3} (hr : 0 < r 2) :
    ∫ s in C.base, kernel (r - photo s) 0 =
      2 * π * Gy (r 1 - C.hi 1) (r 1 - C.lo 1) (r 0 - C.hi 0) (r 0 - C.lo 0) (r 2) := by
  let g : ℝ × ℝ → ℝ := fun q => (r 0 - q.1) / ((r 1 - q.2) ^ 2 + (r 0 - q.1) ^ 2 + r 2 ^ 2) ^ (3 / 2 : ℝ)
  have hg : Continuous g := by
    refine (by fun_prop : Continuous fun q : ℝ × ℝ => r 0 - q.1).div
      ((Real.continuous_rpow_const (by norm_num)).comp (by fun_prop)) fun q => ?_
    exact (Real.rpow_pos_of_pos (by positivity) _).ne'
  have h1 (s : Plane) : kernel (r - photo s) 0 = g (s 0, s 1) := by
    rw [kernel_eq_rpow (by simpa [photo] using hr)]
    simp only [g, photo, Pi.sub_apply, cons_val_zero, cons_val_one, cons_val, sub_zero]
    rw [add_comm ((r 0 - s 0) ^ 2)]
  simp only [h1]
  rw [integral_base C hg, ← lem0_3_Gy_proof _ _ _ _ _ hr, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul,
    ← intervalIntegral.integral_comp_sub_left (fun v => ∫ u in r 1 - C.hi 1..r 1 - C.lo 1,
      v / (u ^ 2 + v ^ 2 + r 2 ^ 2) ^ (3 / 2 : ℝ)) (r 0)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [← intervalIntegral.integral_comp_sub_left (fun u => (r 0 - x) / (u ^ 2 + (r 0 - x) ^ 2 + r 2 ^ 2) ^ (3 / 2 : ℝ))
    (r 1)]

theorem integral_kernel_one (C : Cutout) {r : Vec3} (hr : 0 < r 2) :
    ∫ s in C.base, kernel (r - photo s) 1 =
      2 * π * Gx (r 1 - C.hi 1) (r 1 - C.lo 1) (r 0 - C.hi 0) (r 0 - C.lo 0) (r 2) := by
  let g : ℝ × ℝ → ℝ := fun q => (r 1 - q.2) / ((r 1 - q.2) ^ 2 + (r 0 - q.1) ^ 2 + r 2 ^ 2) ^ (3 / 2 : ℝ)
  have hg : Continuous g := by
    refine (by fun_prop : Continuous fun q : ℝ × ℝ => r 1 - q.2).div
      ((Real.continuous_rpow_const (by norm_num)).comp (by fun_prop)) fun q => ?_
    exact (Real.rpow_pos_of_pos (by positivity) _).ne'
  have h1 (s : Plane) : kernel (r - photo s) 1 = g (s 0, s 1) := by
    rw [kernel_eq_rpow (by simpa [photo] using hr)]
    simp only [g, photo, Pi.sub_apply, cons_val_zero, cons_val_one, cons_val, sub_zero]
    rw [add_comm ((r 0 - s 0) ^ 2)]
  simp only [h1]
  rw [integral_base C hg, ← lem0_3_Gx_proof _ _ _ _ _ hr, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul,
    ← intervalIntegral.integral_comp_sub_left (fun v => ∫ u in r 1 - C.hi 1..r 1 - C.lo 1,
      u / (u ^ 2 + v ^ 2 + r 2 ^ 2) ^ (3 / 2 : ℝ)) (r 0)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [← intervalIntegral.integral_comp_sub_left (fun u => u / (u ^ 2 + (r 0 - x) ^ 2 + r 2 ^ 2) ^ (3 / 2 : ℝ)) (r 1)]

/-- The sum of the two sides of the rectangle. -/
noncomputable def size (C : Cutout) : ℝ := (C.hi 0 - C.lo 0) + (C.hi 1 - C.lo 1)

theorem size_pos (C : Cutout) : 0 < size C := by
  have h0 := C.lo_lt_hi 0
  have h1 := C.lo_lt_hi 1
  unfold size
  linarith

theorem infDist_le {C : Cutout} {r : Vec3} (hr : r ∈ C.box) : Metric.infDist r C.edge ≤ size C + C.H := by
  obtain ⟨h0, h1, h2⟩ := box_bounds hr
  have hl := C.lo_lt_hi 1
  refine (infDist_le_side_zero hr (Or.inl rfl)).trans ?_
  rw [Real.sqrt_le_left (by linarith [size_pos C, C.H_pos])]
  have ha : 0 ≤ r 0 - C.lo 0 := by linarith
  have hb : r 0 - C.lo 0 + r 2 ≤ size C + C.H := by unfold size; linarith
  nlinarith [mul_nonneg ha h2.1.le]

/-- The horizontal field of the constant source is at most logarithmic at the edge. -/
theorem integral_kernel_le {C : Cutout} {r : Vec3} (hr : r ∈ C.box) {i : Fin 3} (hi : i ≠ 2) :
    |∫ s in C.base, kernel (r - photo s) i| ≤
      4 * (log (size C + C.H + 2 * size C) + |log (Metric.infDist r C.edge)|) := by
  obtain ⟨h0, h1, h2⟩ := box_bounds hr
  have hπ := Real.pi_pos
  have l0 := C.lo_lt_hi 0
  have l1 := C.lo_lt_hi 1
  have hd : 0 < Metric.infDist r C.edge := h2.1.trans_le (height_le_infDist C r)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (arsinh_div_le (size_pos C).le hd (infDist_le hr)) (by norm_num))
  fin_cases i
  · change |∫ s in C.base, kernel (r - photo s) 0| ≤ _
    rw [integral_kernel_zero C h2.1, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    refine abs_Gy_le hd ?_ ?_ (infDist_le_side_zero hr (Or.inr rfl)) (infDist_le_side_zero hr (Or.inl rfl)) <;>
    · rw [abs_le]
      unfold size
      constructor <;> linarith
  · change |∫ s in C.base, kernel (r - photo s) 1| ≤ _
    rw [integral_kernel_one C h2.1, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    refine abs_Gx_le hd ?_ ?_ (infDist_le_side_one hr (Or.inr rfl)) (infDist_le_side_one hr (Or.inl rfl)) <;>
    · rw [abs_le]
      unfold size
      constructor <;> linarith
  · exact absurd rfl hi

/-! ## The rest of the source -/

/-- The profile `|t|^(α - 2)`, cut off at `|t| = L`. -/
noncomputable def profile (α L y : ℝ) : ℝ := (Iic L).indicator (fun y => y ^ (α - 2)) y

theorem profile_nonneg {α L y : ℝ} (hy : 0 ≤ y) : 0 ≤ profile α L y := by
  unfold profile
  by_cases h : y ∈ Iic L
  · rw [Set.indicator_of_mem h]
    exact Real.rpow_nonneg hy _
  · rw [Set.indicator_of_notMem h]

theorem integrable_profile {α : ℝ} (hα : 0 < α) {L : ℝ} (hL : 0 ≤ L) :
    Integrable fun v : Plane => profile α L ‖v‖ := by
  rw [integrable_fun_norm_addHaar volume (f := profile α L)]
  have hd : Module.finrank ℝ Plane - 1 = 1 := by simp [Plane]
  rw [hd, ← Ioc_union_Ioi_eq_Ioi hL]
  refine IntegrableOn.union ?_ ?_
  · have h : IntegrableOn (fun y : ℝ => y ^ (α - 1)) (Ioc 0 L) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hL]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine h.congr_fun ?_ measurableSet_Ioc
    intro y hy
    have hy0 : 0 < y := hy.1
    have hyL : y ∈ Iic L := hy.2
    simp only [profile, Set.indicator_of_mem hyL, pow_one, smul_eq_mul]
    rw [show α - 1 = 1 + (α - 2) by ring, Real.rpow_add hy0, Real.rpow_one]
  · refine integrableOn_zero.congr_fun ?_ measurableSet_Ioi
    intro y hy
    have hyL : y ∉ Iic L := not_le.mpr hy
    simp only [profile, Set.indicator_of_notMem hyL, smul_zero]

theorem kernel_le (r : Vec3) (s : Plane) (hs : s ≠ foot r) (i : Fin 3) :
    |kernel (r - photo s) i| ≤ 1 / ‖s - foot r‖ ^ 2 := by
  have hne : foot r - s ≠ 0 := sub_ne_zero.mpr hs.symm
  have hv : r - photo s = lift (foot r - s) (r 2) := by
    rw [← Trace.lift_sub_photo, lift_foot]
  have h1 : 0 < ‖foot r - s‖ := norm_pos_iff.mpr hne
  rw [norm_sub_rev s, hv]
  refine ((norm_le_pi_norm (kernel (lift (foot r - s) (r 2))) i).trans
    (kernelBound (Trace.eucl_lift_pos hne _))).trans ?_
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h1.le (Trace.norm_le_eucl_lift _ _) 2)

theorem dist_le_size {C : Cutout} {s t : Plane} (hs : s ∈ C.base) (ht : t ∈ C.base) : ‖s - t‖ ≤ size C := by
  have l0 := C.lo_lt_hi 0
  have l1 := C.lo_lt_hi 1
  apply (pi_norm_le_iff_of_nonneg (size_pos C).le).mpr
  intro i
  rw [Real.norm_eq_abs, abs_le, Pi.sub_apply]
  have a1 := hs.1 i
  have a2 := hs.2 i
  have a3 := ht.1 i
  have a4 := ht.2 i
  unfold size
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at a1 a2 a3 a4 ⊢ <;> constructor <;> linarith

theorem rest_le {C : Cutout} {f : Plane → ℝ} {K α : NNReal} (hf : HolderOnWith K α f C.base) {r : Vec3}
    (hr : r ∈ C.box) {s : Plane} (hs : s ∈ C.base) (i : Fin 3) :
    |(f s - f (foot r)) * kernel (r - photo s) i| ≤ K * profile α (size C) ‖s - foot r‖ := by
  by_cases h : s = foot r
  · rw [h, sub_self, zero_mul, abs_zero]
    exact mul_nonneg K.coe_nonneg (profile_nonneg (norm_nonneg _))
  · have hpos : 0 < ‖s - foot r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have hmem : ‖s - foot r‖ ∈ Iic (size C) := dist_le_size hs (foot_mem hr)
    have h1 := hf.dist_le hs (foot_mem hr)
    rw [Real.dist_eq, dist_eq_norm] at h1
    rw [abs_mul, profile, Set.indicator_of_mem hmem]
    refine (mul_le_mul h1 (kernel_le r s h i) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [Real.rpow_sub hpos, Real.rpow_two]
    ring

theorem integral_rest_le {C : Cutout} {f : Plane → ℝ} {K α : NNReal} (hα : 0 < α) (hf : HolderOnWith K α f C.base)
    {r : Vec3} (hr : r ∈ C.box) (i : Fin 3) :
    |∫ s in C.base, (f s - f (foot r)) * kernel (r - photo s) i| ≤ K * ∫ v : Plane, profile α (size C) ‖v‖ := by
  have hm : MeasurableSet C.base := measurableSet_Icc
  have hi : Integrable fun s : Plane => (K : ℝ) * profile α (size C) ‖s - foot r‖ :=
    ((integrable_profile (NNReal.coe_pos.mpr hα) (size_pos C).le).comp_sub_right (foot r)).const_mul _
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ s in C.base, (K : ℝ) * profile α (size C) ‖s - foot r‖ := by
      refine norm_integral_le_of_norm_le hi.integrableOn ?_
      filter_upwards [ae_restrict_mem hm] with s hs
      exact rest_le hf hr hs i
    _ ≤ ∫ s, (K : ℝ) * profile α (size C) ‖s - foot r‖ := by
      refine setIntegral_le_integral hi ?_
      filter_upwards with s
      exact mul_nonneg K.coe_nonneg (profile_nonneg (norm_nonneg _))
    _ = _ := by
      rw [integral_const_mul, integral_sub_right_eq_self (fun v : Plane => profile α (size C) ‖v‖)]

/-! ## The horizontal field -/

theorem integrable_kernel_mul {U : Set Plane} {g : Plane → ℝ} (hg : IntegrableOn g U) {r : Vec3} (hr : 0 < r 2) (i : Fin 3) :
    IntegrableOn (fun s => g s * kernel (r - photo s) i) U :=
  (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ).integrable_comp (kernelIntegrable hg hr)

theorem potFieldOn_apply {U : Set Plane} {g : Plane → ℝ} (hg : IntegrableOn g U) {r : Vec3} (hr : 0 < r 2) (i : Fin 3) :
    potFieldOn U g r i = 1 / (2 * π) * ∫ s in U, g s * kernel (r - photo s) i := by
  have h := (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ).integral_comp_comm (kernelIntegrable hg hr)
  rw [potential_eq]
  change 1 / (2 * π) * (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ) (∫ s in U, g s • kernel (r - photo s)) = _
  rw [← h]
  rfl

/-- The horizontal field of a Hölder continuous source is at most logarithmic at the edge. -/
theorem horizontal_le (C : Cutout) {f : Plane → ℝ} {K α : NNReal} (hα : 0 < α) (hf : HolderOnWith K α f C.base) :
    ∃ M, 0 ≤ M ∧ ∀ r ∈ C.box, ∀ i : Fin 3, i ≠ 2 →
      |potFieldOn C.base f r i| ≤ M * (1 + |Real.log (Metric.infDist r C.edge)|) := by
  have hbase : IsCompact C.base := isCompact_Icc
  have hcont := hf.continuousOn hα
  have hfi : IntegrableOn f C.base := hcont.integrableOn_compact hbase
  obtain ⟨F, hF⟩ := hbase.exists_bound_of_continuousOn hcont
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF C.lo ⟨le_rfl, fun i => (C.lo_lt_hi i).le⟩)
  set A : ℝ := K * ∫ v : Plane, profile α (size C) ‖v‖ with hA
  have hA0 : 0 ≤ A := mul_nonneg K.coe_nonneg (integral_nonneg fun v => profile_nonneg (norm_nonneg _))
  set B : ℝ := |log (size C + C.H + 2 * size C)| with hB
  have hπ := Real.pi_pos
  refine ⟨1 / (2 * π) * (A + F * (4 * (B + 1))), by positivity, fun r hr i hi => ?_⟩
  obtain ⟨-, -, hz, -⟩ := box_bounds hr
  set c := f (foot r) with hc
  set l := |Real.log (Metric.infDist r C.edge)| with hl
  have hl0 : 0 ≤ l := abs_nonneg _
  have hcF : |c| ≤ F := hF _ (foot_mem hr)
  have hci : IntegrableOn (fun _ : Plane => c) C.base := integrableOn_const hbase.measure_lt_top.ne
  have h1 : IntegrableOn (fun s => (f s - c) * kernel (r - photo s) i) C.base := integrable_kernel_mul (hfi.sub hci) hz i
  have h2 : IntegrableOn (fun s => c * kernel (r - photo s) i) C.base := integrable_kernel_mul hci hz i
  have hsplit : ∫ s in C.base, f s * kernel (r - photo s) i =
      (∫ s in C.base, (f s - c) * kernel (r - photo s) i) + c * ∫ s in C.base, kernel (r - photo s) i := by
    rw [← integral_const_mul, ← integral_add h1 h2]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    beta_reduce
    ring
  have h3 := integral_rest_le hα hf hr i
  have h4 := integral_kernel_le hr hi
  have h5 : |c * ∫ s in C.base, kernel (r - photo s) i| ≤ F * (4 * (B + l)) := by
    rw [abs_mul]
    refine mul_le_mul hcF (h4.trans ?_) (abs_nonneg _) hF0
    have := le_abs_self (log (size C + C.H + 2 * size C))
    linarith
  rw [potFieldOn_apply hfi hz, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * π)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hsplit]
  refine (abs_add_le _ _).trans ((add_le_add h3 h5).trans ?_)
  have hB0 : 0 ≤ B := abs_nonneg _
  have e : (A + F * (4 * (B + 1))) * (1 + l) - (A + F * (4 * (B + l))) = A * l + F * 4 * (B * l + 1) := by ring
  have e0 : 0 ≤ A * l + F * 4 * (B * l + 1) := by positivity
  linarith

/-- The field has finite energy in the box. -/
theorem energy (C : Cutout) {f : Plane → ℝ} (hf : ContinuousOn f C.base) :
    IntegrableOn (fun r => potFieldOn C.base f r ⬝ᵥ potFieldOn C.base f r) C.box := by
  have hbase : IsCompact C.base := isCompact_Icc
  have hm : MeasurableSet C.base := measurableSet_Icc
  obtain ⟨F, hF⟩ := hbase.exists_bound_of_continuousOn hf
  have : IsFiniteMeasure (volume.restrict C.base) := ⟨by simpa using hbase.measure_lt_top⟩
  have h : MemLp f 2 (volume.restrict C.base) :=
    MemLp.of_bound (hf.aestronglyMeasurable hm) F ((ae_restrict_mem hm).mono fun s hs => hF s hs)
  exact (cutout_trace C (Bobs := fun s => ![0, 0, f s]) h).2.2

/-! ## The test fields -/

theorem testField_contDiff {ψ : Vec3 → ℝ} (hψ : ContDiff ℝ 2 ψ) : ContDiff ℝ 1 (testField ψ) := by
  have h : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by norm_num)
  have h1 (v : Vec3) : ContDiff ℝ 1 fun x => fderiv ℝ ψ x v := h.clm_apply contDiff_const
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (h1 _).neg
  · exact h1 _
  · exact contDiff_const

theorem testField_edge {C : Cutout} {ψ : Vec3 → ℝ} (h : C.IsTest ψ) {e : Vec3} (he : e ∈ C.edge) : testField ψ e = 0 := by
  obtain ⟨s, hs, rfl⟩ := he
  obtain ⟨hsb, i, hi⟩ := frontier_cases hs
  have hc : Continuous fun z => testField ψ (lift s z) := by
    refine (testField_contDiff h.contDiff).continuous.comp (continuous_pi fun j => ?_)
    fin_cases j <;> simp [lift] <;> fun_prop
  have h0 : ∀ᶠ z in 𝓝[>] (0 : ℝ), testField ψ (lift s z) = 0 := by
    filter_upwards [Ioo_mem_nhdsGT C.H_pos] with z hz
    have hcl : lift s z ∈ C.closedBox := by
      constructor
      · intro j
        fin_cases j
        · exact hsb.1 0
        · exact hsb.1 1
        · exact hz.1.le
      · intro j
        fin_cases j
        · exact hsb.2 0
        · exact hsb.2 1
        · exact hz.2.le
    have hnb : lift s z ∉ C.box := by
      intro hb
      obtain ⟨b0, b1, -⟩ := box_bounds hb
      change C.lo 0 < s 0 ∧ s 0 < C.hi 0 at b0
      change C.lo 1 < s 1 ∧ s 1 < C.hi 1 at b1
      fin_cases i
      · rcases hi with hi | hi
        · exact b0.1.ne' hi
        · exact b0.2.ne hi
      · rcases hi with hi | hi
        · exact b1.1.ne' hi
        · exact b1.2.ne hi
    have hw := (h.wall _ hcl hnb hz.1.ne').2
    ext j
    fin_cases j <;> simp [testField, hw]
  have hl : Tendsto (fun z => testField ψ (lift s z)) (𝓝[>] 0) (𝓝 (testField ψ (lift s 0))) :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hl (tendsto_const_nhds.congr' (h0.mono fun z hz => hz.symm))

/-- A test field is at most proportional to the distance to the edge. -/
theorem testField_le {C : Cutout} {ψ : Vec3 → ℝ} (h : C.IsTest ψ) :
    ∃ M, 0 ≤ M ∧ ∀ r ∈ C.closedBox, ‖testField ψ r‖ ≤ M * Metric.infDist r C.edge := by
  have hK : ∃ K, LipschitzOnWith K (testField ψ) C.closedBox :=
    (testField_contDiff h.contDiff).contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  obtain ⟨K, hK⟩ := hK
  refine ⟨K, K.coe_nonneg, fun r hr => ?_⟩
  obtain ⟨e, he, hd⟩ := (edge_isCompact C).exists_infDist_eq_dist (edge_nonempty C) r
  have hec : e ∈ C.closedBox := by
    obtain ⟨s, hs, rfl⟩ := he
    obtain ⟨hsb, -⟩ := frontier_cases hs
    constructor
    · intro j
      fin_cases j
      · exact hsb.1 0
      · exact hsb.1 1
      · exact le_rfl
    · intro j
      fin_cases j
      · exact hsb.2 0
      · exact hsb.2 1
      · exact C.H_pos.le
  have h1 := hK.dist_le_mul r hr e hec
  rwa [testField_edge h he, dist_zero_right, ← hd] at h1

theorem box_subset (C : Cutout) : C.box ⊆ C.closedBox := fun _ hr =>
  ⟨fun i => (hr i (mem_univ i)).1.le, fun i => (hr i (mem_univ i)).2.le⟩

theorem eucl_le (v : Vec3) : eucl v ≤ 2 * ‖v‖ := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [← sqEucl]
  nlinarith [Trace.eucl_sq_le v, sq_nonneg ‖v‖]

end Edge

/-- **Lemma 0 (1)**, the edge: if the vertical field is Hölder continuous on the closed rectangle `Σ₀`, the horizontal potential
field is at most `M (1 + |ln d|)` at the distance `d` from the edge. It is square-integrable in the box. Every test field is at
most `M_ψ d` there, with a constant `M_ψ` of its own, so its product with the potential field tends to zero at the edge. -/
theorem edge_singularity (C : Cutout) {f : (Fin 2 → ℝ) → ℝ} {K α : NNReal} (hα : 0 < α) (hf : HolderOnWith K α f C.base) :
    (∃ M, ∀ r ∈ C.box, ∀ i : Fin 3, i ≠ 2 → |potFieldOn C.base f r i| ≤ M * (1 + |Real.log (Metric.infDist r C.edge)|)) ∧
      IntegrableOn (fun r => potFieldOn C.base f r ⬝ᵥ potFieldOn C.base f r) C.box ∧
      ∀ ψ, C.IsTest ψ → (∃ M, ∀ r ∈ C.box, eucl (testField ψ r) ≤ M * Metric.infDist r C.edge) ∧
        ∀ e ∈ C.edge, Tendsto (fun r => testField ψ r ⬝ᵥ potFieldOn C.base f r) (𝓝[C.box] e) (𝓝 0) := by
  obtain ⟨M, hM0, hM⟩ := Edge.horizontal_le C hα hf
  refine ⟨⟨M, hM⟩, Edge.energy C (hf.continuousOn hα), fun ψ hψ => ?_⟩
  obtain ⟨L, hL0, hL⟩ := Edge.testField_le hψ
  refine ⟨⟨2 * L, fun r hr => ?_⟩, fun e he => ?_⟩
  · refine (Edge.eucl_le _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hL r (Edge.box_subset C hr)) (by norm_num)
  · let d : Vec3 → ℝ := fun r => Metric.infDist r C.edge
    have hdc : Continuous d := Metric.continuous_infDist_pt _
    have hde : d e = 0 := Metric.infDist_zero_of_mem he
    have hlim : Tendsto (fun r => 2 * (L * M) * (d r + |d r * Real.log (d r)|)) (𝓝[C.box] e) (𝓝 0) := by
      have hc : Continuous fun r => 2 * (L * M) * (d r + |d r * Real.log (d r)|) :=
        continuous_const.mul (hdc.add (Real.continuous_mul_log.comp hdc).abs)
      have h := (hc.tendsto e).mono_left (nhdsWithin_le_nhds (s := C.box))
      simpa [hde] using h
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hd0 : 0 ≤ d r := Metric.infDist_nonneg
    have hw := hL r (Edge.box_subset C hr)
    have hterm (i : Fin 3) (hi : i ≠ 2) :
        |testField ψ r i * potFieldOn C.base f r i| ≤ L * d r * (M * (1 + |Real.log (d r)|)) := by
      rw [abs_mul]
      exact mul_le_mul ((norm_le_pi_norm (testField ψ r) i).trans hw) (hM r hr i hi) (abs_nonneg _) (by positivity)
    have h2 : testField ψ r 2 = 0 := rfl
    rw [Real.norm_eq_abs, dotProduct, Fin.sum_univ_three, h2, zero_mul, add_zero, abs_mul (d r), abs_of_nonneg hd0]
    refine (abs_add_le _ _).trans ((add_le_add (hterm 0 (by decide)) (hterm 1 (by decide))).trans_eq ?_)
    ring

end SolarMHSVirial

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs
public import SolarMHSVirial.Proofs.ShearBox
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

public section

/-!
# The weak balance of forces tested with a horizontal field
-/

namespace SolarMHSVirial

open Matrix Real MeasureTheory Set Filter Topology

namespace BoxIdentity

/-! ## The test field -/

theorem contDiff_testField {ψ : Vec3 → ℝ} (h : ContDiff ℝ 2 ψ) : ContDiff ℝ 1 (testField ψ) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ ψ) := h.fderiv_right (by norm_num)
  have hp (j : Fin 3) : ContDiff ℝ 1 fun y => fderiv ℝ ψ y (Pi.single j 1) :=
    hd.clm_apply contDiff_const
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (hp 1).neg
  · exact hp 0
  · exact contDiff_const

theorem continuous_pd {w : Vec3 → Vec3} (hw : ContDiff ℝ 1 w) (i j : Fin 3) :
    Continuous fun r => pd w r i j :=
  (continuous_apply i).comp ((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const)

theorem continuous_symJac {w : Vec3 → Vec3} (hw : ContDiff ℝ 1 w) (i j : Fin 3) :
    Continuous fun r => symJac w r i j :=
  ((continuous_pd hw i j).add (continuous_pd hw j i)).div_const 2

/-! ## The balance of forces tested with a cutoff times a horizontal field -/

theorem pd_smul {w : Vec3 → Vec3} {η : Vec3 → ℝ} {r : Vec3} (hη : DifferentiableAt ℝ η r)
    (hw : DifferentiableAt ℝ w r) (i j : Fin 3) :
    pd (fun x => η x • w x) r i j = η r * pd w r i j + fderiv ℝ η r (Pi.single j 1) * w r i := by
  simp [pd, fderiv_fun_smul hη hw]

/-- Pressure and gravity drop out for a horizontal field `w` without divergence. -/
theorem weak_cutoff {Ω : Set Vec3} {g : ℝ → ℝ} {M : Vec3 → Mat3} {p ρ : Vec3 → ℝ}
    (hsym : ∀ r, (M r).IsSymm)
    (hbal : WeakDiv Ω (fun r => M r - p r • (1 : Mat3)) fun r => (ρ r * g (r 2)) • zhat)
    {w : Vec3 → Vec3} (hw : ContDiff ℝ 1 w) (hw2 : ∀ r, w r 2 = 0) (hdiv : ∀ r, div w r = 0)
    {η : Vec3 → ℝ} (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ω) :
    ∫ r in Ω, (η r * frob (M r) (symJac w r) +
      ∑ j, ∑ i, (M r i j - p r * (1 : Mat3) i j) * (w r i * fderiv ℝ η r (Pi.single j 1))) = 0 := by
  have h := hbal (fun r => η r • w r) (hη.smul hw) hc.smul_right
    ((tsupport_smul_subset_left _ _).trans hs)
  have hr : ∀ r, ((ρ r * g (r 2)) • zhat) ⬝ᵥ (η r • w r) = 0 := by
    intro r
    simp [zhat, dotProduct, Fin.sum_univ_three, hw2 r]
  simp only [hr, integral_zero, neg_zero] at h
  rw [← h]
  congr 1
  funext r
  have e10 : M r 1 0 = M r 0 1 := congrFun (congrFun (hsym r).eq 0) 1
  have e20 : M r 2 0 = M r 0 2 := congrFun (congrFun (hsym r).eq 0) 2
  have e21 : M r 2 1 = M r 1 2 := congrFun (congrFun (hsym r).eq 1) 2
  have hd := hdiv r
  simp only [div, Fin.sum_univ_three] at hd
  simp only [pd_smul (hη.differentiable one_ne_zero r) (hw.differentiable one_ne_zero r), frob,
    symJac, Fin.sum_univ_three, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e10, e20, e21,
    Matrix.one_apply_eq, ne_eq, Fin.isValue, not_false_eq_true, Matrix.one_apply_ne, zero_ne_one,
    one_ne_zero, Fin.reduceEq]
  linear_combination (p r * η r) * hd

/-! ## The smooth step -/

/-- A smooth step from `0` on `(-∞, 1]` to `1` on `[2, ∞)`. -/
noncomputable def step (t : ℝ) : ℝ := Real.smoothTransition (t - 1)

theorem step_contDiff : ContDiff ℝ 1 step :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem step_of_le_one {t : ℝ} (h : t ≤ 1) : step t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem step_of_two_le {t : ℝ} (h : 2 ≤ t) : step t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem step_nonneg (t : ℝ) : 0 ≤ step t := Real.smoothTransition.nonneg _

theorem step_le_one (t : ℝ) : step t ≤ 1 := Real.smoothTransition.le_one _

theorem step_mono : Monotone step := fun _ _ h => Real.smoothTransition.monotone (by linarith)

theorem deriv_step_nonneg (t : ℝ) : 0 ≤ deriv step t := step_mono.deriv_nonneg

theorem deriv_step_of_lt_one {t : ℝ} (h : t < 1) : deriv step t = 0 := by
  have : step =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds h] with s hs using step_of_le_one (le_of_lt hs)
  rw [this.deriv_eq, deriv_const]

theorem deriv_step_of_two_lt {t : ℝ} (h : 2 < t) : deriv step t = 0 := by
  have : step =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds h] with s hs using step_of_two_le (le_of_lt hs)
  rw [this.deriv_eq, deriv_const]

theorem exists_deriv_step_le : ∃ K, 0 ≤ K ∧ ∀ t, |deriv step t| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (f := deriv step) (step_contDiff.continuous_deriv le_rfl).continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 1 ⟨le_rfl, by norm_num⟩)
  refine ⟨K, hK0, fun t => ?_⟩
  rcases lt_or_ge t 1 with h | h
  · simpa [deriv_step_of_lt_one h] using hK0
  rcases lt_or_ge 2 t with h' | h'
  · simpa [deriv_step_of_two_lt h'] using hK0
  exact hK t ⟨h, h'⟩

/-! ## The walls of the box -/

/-- The coordinate that is constant on the wall `k` (the four sides and the top). -/
def wallIdx : Fin 5 → Fin 3 := ![0, 0, 1, 1, 2]

/-- The sign of the inward normal of the wall `k`. -/
def wallSgn : Fin 5 → ℝ := ![1, -1, 1, -1, -1]

/-- The distance to the wall `k` at the origin. -/
def wallCst (C : Cutout) : Fin 5 → ℝ := ![-C.lo 0, C.hi 0, -C.lo 1, C.hi 1, C.H]

/-- The distance to the wall `k`. -/
def wallDist (C : Cutout) (k : Fin 5) (r : Vec3) : ℝ := wallCst C k + wallSgn k * r (wallIdx k)

theorem wallSgn_abs (k : Fin 5) : |wallSgn k| = 1 := by
  fin_cases k <;> simp [wallSgn]

theorem mem_box {C : Cutout} {r : Vec3} : r ∈ C.box ↔ 0 < r 2 ∧ ∀ k, 0 < wallDist C k r := by
  simp only [Cutout.box, openBox, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
    Fin.forall_fin_succ, wallDist, wallCst, wallSgn, wallIdx]
  simp
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2]
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem mem_closedBox {C : Cutout} {r : Vec3} :
    r ∈ C.closedBox ↔ 0 ≤ r 2 ∧ ∀ k, 0 ≤ wallDist C k r := by
  simp only [Cutout.closedBox, Set.mem_Icc, Pi.le_def,
    Fin.forall_fin_succ, wallDist, wallCst, wallSgn, wallIdx]
  simp
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [h.1.1, h.1.2.1, h.1.2.2, h.2.1, h.2.2.1, h.2.2.2]
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

theorem box_subset_closedBox (C : Cutout) : C.box ⊆ C.closedBox := fun _ h =>
  mem_closedBox.2 ⟨(mem_box.1 h).1.le, fun k => ((mem_box.1 h).2 k).le⟩

theorem isOpen_box (C : Cutout) : IsOpen C.box :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

theorem isCompact_closedBox (C : Cutout) : IsCompact C.closedBox := isCompact_Icc

theorem wallDist_contDiff (C : Cutout) (k : Fin 5) : ContDiff ℝ 1 (wallDist C k) :=
  contDiff_const.add (contDiff_const.mul (contDiff_pi.1 contDiff_id (wallIdx k)))

theorem fderiv_wallDist (C : Cutout) (k : Fin 5) (r : Vec3) (j : Fin 3) :
    |fderiv ℝ (wallDist C k) r (Pi.single j 1)| ≤ 1 := by
  have h : HasFDerivAt (wallDist C k)
      (wallSgn k • (ContinuousLinearMap.proj (wallIdx k) : Vec3 →L[ℝ] ℝ)) r :=
    ((hasFDerivAt_apply (wallIdx k) r).const_mul (wallSgn k)).const_add (wallCst C k)
  rw [h.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, abs_mul, wallSgn_abs, one_mul, Pi.single_apply]
  split <;> simp

/-- The projection of a point of the box to the wall `k` lies on that wall. -/
theorem wall_point {C : Cutout} {r : Vec3} (hr : r ∈ C.box) (k : Fin 5) :
    let q := Function.update r (wallIdx k) (r (wallIdx k) - wallSgn k * wallDist C k r)
    q ∈ C.closedBox ∧ q ∉ C.box ∧ q 2 ≠ 0 ∧ ‖r - q‖ ≤ wallDist C k r := by
  intro q
  have hb := mem_box.1 hr
  have hq : wallDist C k q = 0 := by
    have h1 : wallSgn k * wallSgn k = 1 := by
      rw [← abs_mul_abs_self, wallSgn_abs, one_mul]
    simp only [q, wallDist, Function.update_self]
    linear_combination (-(wallCst C k + wallSgn k * r (wallIdx k))) * h1
  have hd := C.lo_lt_hi
  have hH := C.H_pos
  have h0 := hb.2 0
  have h1 := hb.2 1
  have h2 := hb.2 2
  have h3 := hb.2 3
  have h4 := hb.2 4
  have hz := hb.1
  have d0 := hd 0
  have d1 := hd 1
  refine ⟨mem_closedBox.2 ?_, fun h => absurd ((mem_box.1 h).2 k) (by rw [hq]; exact lt_irrefl _), ?_, ?_⟩
  · clear hq
    simp only [Fin.forall_fin_succ, wallDist, wallCst, wallSgn, wallIdx] at *
    fin_cases k <;> simp [q, wallDist, wallCst, wallSgn, wallIdx] at * <;>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · clear hq
    simp only [wallDist, wallCst, wallSgn, wallIdx] at *
    fin_cases k <;> simp [q, wallDist, wallCst, wallSgn, wallIdx] at * <;>
      linarith
  · rw [pi_norm_le_iff_of_nonneg (hb.2 k).le]
    intro i
    by_cases hi : i = wallIdx k
    · subst hi
      simp [q, wallSgn_abs, abs_of_pos (hb.2 k)]
    · simp [q, Function.update_of_ne hi, (hb.2 k).le]

/-- A continuously differentiable field that vanishes on the walls is at most a constant times the distance to each wall. -/
theorem wall_bound {C : Cutout} {w : Vec3 → Vec3} (hw : ContDiff ℝ 1 w)
    (h0 : ∀ r ∈ C.closedBox, r ∉ C.box → r 2 ≠ 0 → w r = 0) :
    ∃ K, 0 ≤ K ∧ ∀ r ∈ C.box, ∀ k i, |w r i| ≤ K * wallDist C k r := by
  obtain ⟨K, hK⟩ := (isCompact_closedBox C).exists_bound_of_continuousOn
    (hw.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max K 0, le_max_right _ _, fun r hr k i => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := wall_point hr k
  have h := (convex_Icc _ _).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := w) (C := max K 0)
    (fun x _ => hw.differentiable one_ne_zero x) (fun x hx => (hK x hx).trans (le_max_left _ _))
    h1 (box_subset_closedBox C hr)
  rw [h0 _ h1 h2 h3, sub_zero] at h
  calc |w r i| = ‖w r i‖ := rfl
    _ ≤ ‖w r‖ := norm_le_pi_norm _ _
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_left h4 (le_max_right _ _))

/-! ## The cutoff at the walls -/

/-- A cutoff that vanishes at distance at most `1/n` from a wall and is `1` at distance at least `2/n` from all walls. -/
noncomputable def cut (C : Cutout) (n : ℕ) (r : Vec3) : ℝ := ∏ k, step (n * wallDist C k r)

theorem cut_contDiff (C : Cutout) (n : ℕ) : ContDiff ℝ 1 (cut C n) :=
  contDiff_prod fun k _ => step_contDiff.comp (contDiff_const.mul (wallDist_contDiff C k))

theorem cut_nonneg (C : Cutout) (n : ℕ) (r : Vec3) : 0 ≤ cut C n r :=
  Finset.prod_nonneg fun _ _ => step_nonneg _

theorem cut_le_one (C : Cutout) (n : ℕ) (r : Vec3) : cut C n r ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => step_nonneg _) fun _ _ => step_le_one _

theorem cut_eq_zero {C : Cutout} {n : ℕ} {r : Vec3} {k : Fin 5} (h : n * wallDist C k r ≤ 1) :
    cut C n r = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ k) (step_of_le_one h)

/-- The derivative of the cutoff is of order `1/distance`, so its product with a field that vanishes at the walls is bounded. -/
theorem cut_deriv_bound {C : Cutout} {K₁ : ℝ} (h1 : ∀ t, |deriv step t| ≤ K₁) (n : ℕ) {r : Vec3}
    (hr : r ∈ C.box) {a K : ℝ} (hK : 0 ≤ K) (ha : ∀ k, |a| ≤ K * wallDist C k r) (j : Fin 3) :
    |a * fderiv ℝ (cut C n) r (Pi.single j 1)| ≤ 5 * (2 * K * K₁) := by
  have hK1 : 0 ≤ K₁ := (abs_nonneg _).trans (h1 0)
  have hd (k : Fin 5) : HasFDerivAt (fun x => step (n * wallDist C k x))
      (deriv step (n * wallDist C k r) • ((n : ℝ) • fderiv ℝ (wallDist C k) r)) r :=
    ((step_contDiff.differentiable one_ne_zero _).hasDerivAt).comp_hasFDerivAt r
      ((((wallDist_contDiff C k).differentiable one_ne_zero r).hasFDerivAt).const_mul (n : ℝ))
  have hp : HasFDerivAt (cut C n) _ r :=
    HasFDerivAt.finsetProd (u := Finset.univ) fun k _ => hd k
  rw [hp.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hk (k : Fin 5) : |a * ((∏ l ∈ Finset.univ.erase k, step (n * wallDist C l r)) *
      (deriv step (n * wallDist C k r) * (n * fderiv ℝ (wallDist C k) r (Pi.single j 1))))| ≤
      2 * K * K₁ := by
    have hP0 : 0 ≤ ∏ l ∈ Finset.univ.erase k, step (n * wallDist C l r) :=
      Finset.prod_nonneg fun _ _ => step_nonneg _
    have hP1 : ∏ l ∈ Finset.univ.erase k, step (n * wallDist C l r) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => step_nonneg _) fun _ _ => step_le_one _
    have hdist := (mem_box.1 hr).2 k
    rcases lt_or_ge 2 (n * wallDist C k r) with h | h
    · rw [deriv_step_of_two_lt h]
      simp only [zero_mul, mul_zero, abs_zero]
      positivity
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hP0, abs_of_nonneg hn]
    calc |a| * ((∏ l ∈ Finset.univ.erase k, step (n * wallDist C l r)) *
          (|deriv step (n * wallDist C k r)| * (n * |fderiv ℝ (wallDist C k) r (Pi.single j 1)|)))
        ≤ (K * wallDist C k r) * (1 * (K₁ * (n * 1))) := by
          gcongr
          · exact ha k
          · exact h1 _
          · exact fderiv_wallDist C k r j
      _ = K * K₁ * (n * wallDist C k r) := by ring
      _ ≤ K * K₁ * 2 := by gcongr
      _ = 2 * K * K₁ := by ring
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  simp

/-- Near every point of the box the cutoff is `1` for all large `n`. -/
theorem cut_eventually {C : Cutout} {r : Vec3} (hr : r ∈ C.box) :
    ∀ᶠ n : ℕ in atTop, cut C n =ᶠ[𝓝 r] fun _ => 1 := by
  have h (k : Fin 5) : ∀ᶠ n : ℕ in atTop, ∀ᶠ x in 𝓝 r, step (n * wallDist C k x) = 1 := by
    have hk := (mem_box.1 hr).2 k
    have hx : ∀ᶠ x in 𝓝 r, wallDist C k r / 2 < wallDist C k x :=
      (wallDist_contDiff C k).continuous.continuousAt.eventually_const_lt (by linarith)
    obtain ⟨N, hN⟩ := exists_nat_ge (4 / wallDist C k r)
    filter_upwards [eventually_ge_atTop N] with n hn
    filter_upwards [hx] with x hx
    apply step_of_two_le
    have h4 : 4 / wallDist C k r ≤ n := hN.trans (by exact_mod_cast hn)
    rw [div_le_iff₀ hk] at h4
    have : (n : ℝ) * (wallDist C k r / 2) ≤ n * wallDist C k x :=
      mul_le_mul_of_nonneg_left hx.le n.cast_nonneg
    linarith
  filter_upwards [eventually_all.2 h] with n hn
  filter_upwards [eventually_all.2 hn] with x hx
  exact Finset.prod_eq_one fun k _ => hx k

/-- The identity with a cutoff `ζ(z)` at the photosphere: the walls do not contribute. -/
theorem slab_identity {C : Cutout} {g : ℝ → ℝ} {M : Vec3 → Mat3} {p ρ : Vec3 → ℝ}
    (hsym : ∀ r, (M r).IsSymm) (hM : ∀ i j, IntegrableOn (fun r => M r i j) C.box)
    (hp : IntegrableOn p C.box)
    (hbal : WeakDiv C.box (fun r => M r - p r • (1 : Mat3)) fun r => (ρ r * g (r 2)) • zhat)
    {w : Vec3 → Vec3} (hw : ContDiff ℝ 1 w) (hw2 : ∀ r, w r 2 = 0) (hdiv : ∀ r, div w r = 0)
    (hwall : ∀ r ∈ C.closedBox, r ∉ C.box → r 2 ≠ 0 → w r = 0)
    {ζ : ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ) {a : ℝ} (ha : 0 < a) (hζ0 : ∀ z ≤ a, ζ z = 0) :
    ∫ r in C.box, (ζ (r 2) * frob (M r) (symJac w r) +
      deriv ζ (r 2) * ∑ i, w r i * M r i 2) = 0 := by
  obtain ⟨K, hK0, hK⟩ := wall_bound hw hwall
  obtain ⟨K₁, hK10, hK1⟩ := exists_deriv_step_le
  have hζ2 : ContDiff ℝ 1 fun r : Vec3 => ζ (r 2) := hζ.comp (contDiff_pi.1 contDiff_id 2)
  -- the cutoffs
  let η : ℕ → Vec3 → ℝ := fun n r => ζ (r 2) * cut C n r
  have hη (n : ℕ) : ContDiff ℝ 1 (η n) := hζ2.mul (cut_contDiff C n)
  have hηd (n : ℕ) (r : Vec3) (j : Fin 3) : fderiv ℝ (η n) r (Pi.single j 1) =
      ζ (r 2) * fderiv ℝ (cut C n) r (Pi.single j 1) +
        cut C n r * fderiv ℝ (fun r : Vec3 => ζ (r 2)) r (Pi.single j 1) := by
    simp [η, fderiv_fun_mul (hζ2.differentiable one_ne_zero r)
      ((cut_contDiff C n).differentiable one_ne_zero r)]
  have hz (r : Vec3) (j : Fin 3) : fderiv ℝ (fun r : Vec3 => ζ (r 2)) r (Pi.single j 1) =
      deriv ζ (r 2) * (Pi.single j 1 : Vec3) 2 := by
    have : HasFDerivAt (fun r : Vec3 => ζ (r 2))
        (deriv ζ (r 2) • (ContinuousLinearMap.proj 2 : Vec3 →L[ℝ] ℝ)) r :=
      ((hζ.differentiable one_ne_zero _).hasDerivAt).comp_hasFDerivAt r (hasFDerivAt_apply 2 r)
    rw [this.fderiv]
    simp
  have hzero (n : ℕ) (hn : 1 ≤ n) : ∫ r in C.box, (η n r * frob (M r) (symJac w r) +
      ∑ j, ∑ i, (M r i j - p r * (1 : Mat3) i j) *
        (w r i * fderiv ℝ (η n) r (Pi.single j 1))) = 0 := by
    let S : Set Vec3 := {r | a ≤ r 2} ∩ ⋂ k, {r | 1 ≤ n * wallDist C k r}
    have hS : IsClosed S := (isClosed_le continuous_const (continuous_apply 2)).inter
      (isClosed_iInter fun k => isClosed_le continuous_const
        (continuous_const.mul (wallDist_contDiff C k).continuous))
    have hSb : S ⊆ C.box := by
      rintro r ⟨h1, h2⟩
      refine mem_box.2 ⟨ha.trans_le h1, fun k => ?_⟩
      have h3 : 1 ≤ n * wallDist C k r := mem_iInter.1 h2 k
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      exact pos_of_mul_pos_right (by linarith) hn'.le
    have hsupp (r : Vec3) (hr : r ∉ S) : η n r = 0 := by
      by_cases h1 : a ≤ r 2
      · have : ∃ k, n * wallDist C k r < 1 := by
          by_contra hcon
          push Not at hcon
          exact hr ⟨h1, mem_iInter.2 hcon⟩
        obtain ⟨k, hk⟩ := this
        simp [η, cut_eq_zero hk.le]
      · simp [η, hζ0 _ (le_of_not_ge h1)]
    refine weak_cutoff hsym hbal hw hw2 hdiv (hη n) ?_ ?_
    · exact HasCompactSupport.intro ((isCompact_closedBox C).of_isClosed_subset hS
        (hSb.trans (box_subset_closedBox C))) hsupp
    · exact (closure_minimal (fun r hr => by_contra fun h => (Function.mem_support.1 hr) (hsupp r h)) hS).trans hSb
  -- bounds on the box
  obtain ⟨Z, hZ⟩ := (isCompact_closedBox C).exists_bound_of_continuousOn hζ2.continuous.continuousOn
  obtain ⟨Z', hZ'⟩ := (isCompact_closedBox C).exists_bound_of_continuousOn
    ((hζ.continuous_deriv le_rfl).comp (continuous_apply (2 : Fin 3))).continuousOn
  obtain ⟨W, hW⟩ := (isCompact_closedBox C).exists_bound_of_continuousOn hw.continuous.continuousOn
  have hJ : ∃ J, ∀ r ∈ C.closedBox, ∀ i j, |symJac w r i j| ≤ J := by
    have hb (i j : Fin 3) := (isCompact_closedBox C).exists_bound_of_continuousOn
      (continuous_symJac hw i j).continuousOn
    choose b hb using hb
    refine ⟨∑ i, ∑ j, |b i j|, fun r hr i j => ?_⟩
    calc |symJac w r i j| ≤ b i j := hb i j r hr
      _ ≤ |b i j| := le_abs_self _
      _ ≤ ∑ j, |b i j| := Finset.single_le_sum (fun j _ => abs_nonneg (b i j)) (Finset.mem_univ j)
      _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ j, |b i j|)
        (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
  obtain ⟨J, hJ⟩ := hJ
  obtain ⟨c, hc⟩ : C.box.Nonempty := by
    refine ⟨fun i => (![C.lo 0, C.lo 1, 0] i + ![C.hi 0, C.hi 1, C.H] i) / 2, fun i _ => ?_⟩
    have := C.lo_lt_hi 0
    have := C.lo_lt_hi 1
    have := C.H_pos
    fin_cases i <;> constructor <;> simp <;> linarith
  have hcc := box_subset_closedBox C hc
  have hZ0 : 0 ≤ Z := (norm_nonneg _).trans (hZ c hcc)
  have hZ'0 : 0 ≤ Z' := (norm_nonneg _).trans (hZ' c hcc)
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW c hcc)
  let D := Z * (5 * (2 * K * K₁)) + W * Z'
  have hD (n : ℕ) (r : Vec3) (hr : r ∈ C.box) (i j : Fin 3) :
      |w r i * fderiv ℝ (η n) r (Pi.single j 1)| ≤ D := by
    have hrc := box_subset_closedBox C hr
    rw [hηd, hz]
    have e1 : |(Pi.single j 1 : Vec3) 2| ≤ 1 := by
      rw [Pi.single_apply]; split <;> simp
    have e2 := cut_deriv_bound hK1 n hr hK0 (fun k => hK r hr k i) j
    have e3 : |ζ (r 2)| ≤ Z := hZ r hrc
    have e4 : |deriv ζ (r 2)| ≤ Z' := hZ' r hrc
    have e5 : |w r i| ≤ W := (norm_le_pi_norm (w r) i).trans (hW r hrc)
    have e6 : |cut C n r| ≤ 1 := by
      rw [abs_of_nonneg (cut_nonneg C n r)]; exact cut_le_one C n r
    calc |w r i * (ζ (r 2) * fderiv ℝ (cut C n) r (Pi.single j 1) +
          cut C n r * (deriv ζ (r 2) * (Pi.single j 1 : Vec3) 2))|
        = |ζ (r 2) * (w r i * fderiv ℝ (cut C n) r (Pi.single j 1)) +
          w r i * (cut C n r * (deriv ζ (r 2) * (Pi.single j 1 : Vec3) 2))| := by
          congr 1; ring
      _ ≤ |ζ (r 2)| * |w r i * fderiv ℝ (cut C n) r (Pi.single j 1)| +
          |w r i| * (|cut C n r| * (|deriv ζ (r 2)| * |(Pi.single j 1 : Vec3) 2|)) := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          simp only [abs_mul]
      _ ≤ Z * (5 * (2 * K * K₁)) + W * (1 * (Z' * 1)) := by gcongr
      _ = D := by simp [D]
  -- dominated convergence
  have hlim := tendsto_integral_of_dominated_convergence (μ := volume.restrict C.box)
    (F := fun n r => η n r * frob (M r) (symJac w r) +
      ∑ j, ∑ i, (M r i j - p r * (1 : Mat3) i j) * (w r i * fderiv ℝ (η n) r (Pi.single j 1)))
    (f := fun r => ζ (r 2) * frob (M r) (symJac w r) + deriv ζ (r 2) * ∑ i, w r i * M r i 2)
    (fun r => Z * ∑ i, ∑ j, |M r i j| * J + ∑ _j : Fin 3, ∑ i, (|M r i _j| + |p r|) * D)
    ?_ ?_ ?_ ?_
  · refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn using (hzero n hn).symm
  · intro n
    refine AEStronglyMeasurable.add ((hη n).continuous.aestronglyMeasurable.mul ?_) ?_
    · unfold frob
      refine Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
      exact (hM i j).aestronglyMeasurable.mul (continuous_symJac hw i j).aestronglyMeasurable
    · refine Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
      refine ((hM i j).aestronglyMeasurable.sub
        (hp.aestronglyMeasurable.mul aestronglyMeasurable_const)).mul ?_
      exact (((continuous_apply i).comp hw.continuous).mul
        (((hη n).continuous_fderiv one_ne_zero).clm_apply continuous_const)).aestronglyMeasurable
  · refine Integrable.add (Integrable.const_mul (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hM i j).abs.mul_const _) _) ?_
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ =>
      ((hM i j).abs.add hp.abs).mul_const _
  · intro n
    refine (ae_restrict_iff' (isOpen_box C).measurableSet).2 (Eventually.of_forall fun r hr => ?_)
    have hrc := box_subset_closedBox C hr
    have e3 : |ζ (r 2)| ≤ Z := hZ r hrc
    have e6 : |cut C n r| ≤ 1 := by
      rw [abs_of_nonneg (cut_nonneg C n r)]; exact cut_le_one C n r
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      refine mul_le_mul ?_ ?_ (norm_nonneg _) hZ0
      · simp only [η, Real.norm_eq_abs, abs_mul]
        calc |ζ (r 2)| * |cut C n r| ≤ Z * 1 := by gcongr
          _ = Z := mul_one _
      · unfold frob
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hJ r hrc i j) (norm_nonneg _)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
      rw [norm_mul]
      refine mul_le_mul ?_ (hD n r hr i j) (norm_nonneg _) (by positivity)
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, Real.norm_eq_abs]
      have : ‖(1 : Mat3) i j‖ ≤ 1 := by
        rw [Matrix.one_apply]; split <;> simp
      calc |p r| * ‖(1 : Mat3) i j‖ ≤ |p r| * 1 := by gcongr
        _ = |p r| := mul_one _
  · refine (ae_restrict_iff' (isOpen_box C).measurableSet).2 (Eventually.of_forall fun r hr => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [cut_eventually hr] with n hn
    have h1 : cut C n r = 1 := hn.self_of_nhds
    have h2 : fderiv ℝ (cut C n) r = 0 := by rw [hn.fderiv_eq]; simp
    simp only [hηd, hz, h1, h2, η, Fin.sum_univ_three, hw2 r]
    simp
    ring

/-! ## Heights above the photosphere -/

theorem fubini_box (C : Cutout) {f : Vec3 → ℝ} (hf : IntegrableOn f C.box) :
    (∀ᵐ z ∂volume.restrict (Ioo 0 C.H), IntegrableOn (fun s => f (lift s z)) C.base) ∧
      IntegrableOn (fun z => ∫ s in C.base, f (lift s z)) (Ioo 0 C.H) ∧
      ∫ r in C.box, f r = ∫ z in Ioo 0 C.H, ∫ s in C.base, f (lift s z) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  let B : Set (Fin 2 → ℝ) := Set.pi univ fun i => Ioo (C.lo i) (C.hi i)
  have hB : volume.restrict B = volume.restrict C.base := by
    refine Measure.restrict_congr_set ?_
    rw [volume_pi]
    exact Measure.univ_pi_Ioo_ae_eq_Icc
  have hlift (z : ℝ) (s : Fin 2 → ℝ) : e.symm (z, s) = lift s z := by
    ext i
    fin_cases i <;> rfl
  have hbox : C.box = e ⁻¹' (Ioo 0 C.H ×ˢ B) := by
    ext r
    have h0 : (e r).1 = r 2 := rfl
    have h1 : (e r).2 0 = r 0 := rfl
    have h2 : (e r).2 1 = r 1 := rfl
    simp only [Cutout.box, openBox, Set.mem_pi, Set.mem_univ, true_implies, Fin.forall_fin_succ,
      Set.mem_preimage, Set.mem_prod, B, h0]
    simp [h1, h2]
    tauto
  have hf' : IntegrableOn (f ∘ e.symm) (Ioo 0 C.H ×ˢ B) := by
    rw [← he.integrableOn_comp_preimage e.measurableEmbedding, ← hbox]
    simpa [Function.comp_def] using hf
  have hi : Integrable (f ∘ e.symm)
      ((volume.restrict (Ioo 0 C.H)).prod (volume.restrict C.base)) := by
    rw [← hB, Measure.prod_restrict]
    exact hf'
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hi.prod_right_ae] with z hz
    simp only [Function.comp_apply, hlift] at hz
    exact hz
  · have h := hi.integral_prod_left
    simp only [Function.comp_apply, hlift] at h
    exact h
  · have h1 := integral_prod _ hi
    rw [← hB, Measure.prod_restrict] at h1
    have h2 := he.setIntegral_preimage_emb e.measurableEmbedding (f ∘ e.symm) (Ioo 0 C.H ×ˢ B)
    have h3 (r : Vec3) : (f ∘ e.symm) (e r) = f r := congrArg f (e.symm_apply_apply r)
    simp only [← hbox, h3] at h2
    refine h2.trans (h1.trans ?_)
    simp only [Function.comp_apply, hlift, hB]

theorem eventually_toPhotosphere {H : ℝ} (hH : 0 < H) {P : ℝ → Prop}
    (h : ∀ᵐ z ∂volume.restrict (Ioo 0 H), P z) : ∀ᶠ z in toPhotosphere, P z := by
  have h1 : ∀ᶠ z in toPhotosphere, z ∈ Ioo 0 H :=
    Filter.Eventually.filter_mono inf_le_left (Ioo_mem_nhdsGT hH)
  have h2 : ∀ᶠ z in toPhotosphere, z ∈ Ioo 0 H → P z :=
    Filter.Eventually.filter_mono inf_le_right ((ae_restrict_iff' measurableSet_Ioo).1 h)
  filter_upwards [h1, h2] with z hz h using h hz

theorem exists_height {P : ℝ → Prop} (h : ∀ᶠ z in toPhotosphere, P z) :
    ∃ δ, 0 < δ ∧ ∀ᵐ z, z ∈ Ioo 0 δ → P z := by
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.mem_inf_iff_superset.1 h
  obtain ⟨δ, hδ, hs'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hs
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [ht] with z hz hzδ using hst ⟨hs' hzδ, hz⟩

instance toPhotosphere_neBot : toPhotosphere.NeBot := by
  refine ⟨fun h => ?_⟩
  have h' : ∀ᶠ z in toPhotosphere, False := by rw [h]; exact eventually_bot
  obtain ⟨δ, hδ, h1⟩ := exists_height h'
  have h2 : volume (Ioo (0 : ℝ) δ) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    exact h1
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
  linarith

/-- A function with an integrable boundary value: the product with a continuous function has the product as boundary value. -/
theorem tendsto_bottom {C : Cutout} {m : Vec3 → ℝ} {m₀ : (Fin 2 → ℝ) → ℝ} {u : Vec3 → ℝ}
    (hm : IntegrableOn m C.box) (hu : Continuous u)
    (h₀ : AEStronglyMeasurable m₀ (volume.restrict C.base))
    (ht : Tendsto (fun z => ∫⁻ s in C.base, ENNReal.ofReal |m (lift s z) - m₀ s|) toPhotosphere (𝓝 0)) :
    IntegrableOn m₀ C.base ∧ Tendsto (fun z => ∫ s in C.base, u (lift s z) * m (lift s z))
      toPhotosphere (𝓝 (∫ s in C.base, u (photo s) * m₀ s)) := by
  have hsec : ∀ᶠ z in toPhotosphere, IntegrableOn (fun s => m (lift s z)) C.base :=
    eventually_toPhotosphere C.H_pos (fubini_box C hm).1
  have hint : IntegrableOn m₀ C.base := by
    obtain ⟨z, hz, hlt⟩ := (hsec.and (ht.eventually_lt_const ENNReal.zero_lt_top)).exists
    have hd : Integrable (fun s => m (lift s z) - m₀ s) (volume.restrict C.base) := by
      refine ⟨hz.aestronglyMeasurable.sub h₀, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      exact hlt
    exact (hz.sub hd).congr (Eventually.of_forall fun s => by simp)
  refine ⟨hint, ?_⟩
  have hlift : Continuous fun q : (Fin 2 → ℝ) × ℝ => lift q.1 q.2 := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_apply (0 : Fin 2)).comp continuous_fst
    · exact (continuous_apply (1 : Fin 2)).comp continuous_fst
    · exact continuous_snd
  have hphoto (s : Fin 2 → ℝ) : lift s 0 = photo s := rfl
  obtain ⟨K, hK⟩ := ((isCompact_Icc (a := C.lo) (b := C.hi)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    (hu.comp hlift).continuousOn
  have hK' (s : Fin 2 → ℝ) (hs : s ∈ C.base) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      |u (lift s z)| ≤ K := hK (s, z) ⟨hs, hz⟩
  have hz1 : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with z hz using ⟨hz.1.le, hz.2.le⟩
  have hbase : MeasurableSet C.base := measurableSet_Icc
  have hsm (z : ℝ) : Continuous fun s => u (lift s z) :=
    hu.comp (hlift.comp (continuous_id.prodMk continuous_const))
  -- the boundary value against `u` at the height `z`
  have hlim1 : Tendsto (fun z => ∫ s in C.base, u (lift s z) * m₀ s) toPhotosphere
      (𝓝 (∫ s in C.base, u (photo s) * m₀ s)) := by
    refine Tendsto.mono_left ?_ inf_le_left
    refine tendsto_integral_filter_of_dominated_convergence (fun s => K * |m₀ s|)
      (Eventually.of_forall fun z => (hsm z).aestronglyMeasurable.mul h₀) ?_
      (hint.abs.const_mul K) (Eventually.of_forall fun s => ?_)
    · filter_upwards [hz1] with z hz
      refine (ae_restrict_iff' hbase).2 (Eventually.of_forall fun s hs => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hK' s hs z hz) (norm_nonneg _)
    · have hc : Continuous fun z => u (lift s z) :=
        hu.comp (hlift.comp (continuous_const.prodMk continuous_id))
      exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const _
  -- the difference
  have hlim2 : Tendsto (fun z => ∫ s in C.base, u (lift s z) * (m (lift s z) - m₀ s))
      toPhotosphere (𝓝 0) := by
    have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    have hr' := hr.const_mul K
    simp only [ENNReal.toReal_zero, mul_zero] at hr'
    refine squeeze_zero_norm' ?_ hr'
    filter_upwards [hsec, Filter.Eventually.filter_mono inf_le_left hz1] with z hz hz1
    have hd : Integrable (fun s => |m (lift s z) - m₀ s|) (volume.restrict C.base) :=
      (Integrable.sub hz hint).abs
    have he : (∫⁻ s in C.base, ENNReal.ofReal |m (lift s z) - m₀ s|).toReal =
        ∫ s in C.base, |m (lift s z) - m₀ s| :=
      (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun s => abs_nonneg _)
        hd.aestronglyMeasurable).symm
    simp only [Function.comp_apply, he]
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hd.const_mul K) ?_
    refine (ae_restrict_iff' hbase).2 (Eventually.of_forall fun s hs => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hK' s hs z hz1) (norm_nonneg _)
  have hsum := hlim2.add hlim1
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [hsec, Filter.Eventually.filter_mono inf_le_left hz1] with z hz hz1
  have hb {f : (Fin 2 → ℝ) → ℝ} (hf : IntegrableOn f C.base) :
      Integrable (fun s => u (lift s z) * f s) (volume.restrict C.base) := by
    refine Integrable.bdd_mul (c := K) hf (hsm z).aestronglyMeasurable ?_
    exact (ae_restrict_iff' hbase).2 (Eventually.of_forall fun s hs => hK' s hs z hz1)
  have hd : IntegrableOn (fun s => m (lift s z) - m₀ s) C.base := Integrable.sub hz hint
  rw [← integral_add (hb hd) (hb hint)]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only
  ring

/-- The derivatives of `step (n z)` are an approximate identity at `z = 0⁺`. -/
theorem tendsto_step_integral {H : ℝ} (hH : 0 < H) {h : ℝ → ℝ} {h0 : ℝ}
    (hi : IntegrableOn h (Ioo 0 H)) (ht : Tendsto h toPhotosphere (𝓝 h0)) :
    Tendsto (fun n : ℕ => ∫ z in Ioo 0 H, deriv (fun z => step (n * z)) z * h z) atTop (𝓝 h0) := by
  have hderiv (n : ℕ) (z : ℝ) : HasDerivAt (fun z => step (n * z)) (deriv step (n * z) * n) z := by
    have h1 := (step_contDiff.differentiable one_ne_zero ((n : ℝ) * z)).hasDerivAt
    have h2 : HasDerivAt (fun z : ℝ => (n : ℝ) * z) n z := by
      simpa using (hasDerivAt_id z).const_mul (n : ℝ)
    exact h1.comp z h2
  have hcont (n : ℕ) : Continuous fun z : ℝ => deriv step (n * z) * n :=
    ((step_contDiff.continuous_deriv le_rfl).comp (continuous_const.mul continuous_id)).mul_const _
  have hII (n : ℕ) : IntegrableOn (fun z : ℝ => deriv step (n * z) * n) (Ioo 0 H) :=
    ((hcont n).integrableOn_Icc (a := 0) (b := H)).mono_set Ioo_subset_Icc_self
  have hnn (n : ℕ) (z : ℝ) : 0 ≤ deriv step (n * z) * n :=
    mul_nonneg (deriv_step_nonneg _) n.cast_nonneg
  simp only [(hderiv _ _).deriv]
  have hone (n : ℕ) (hn : 2 ≤ n * H) : ∫ z in Ioo 0 H, deriv step (n * z) * n = 1 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hH.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hderiv n z)
        ((hcont n).intervalIntegrable _ _), step_of_two_le hn, mul_zero,
      step_of_le_one zero_le_one, sub_zero]
  have hprod (n : ℕ) : Integrable (fun z => deriv step (n * z) * n * h z)
      (volume.restrict (Ioo 0 H)) := by
    obtain ⟨K, _, hK⟩ := exists_deriv_step_le
    refine Integrable.bdd_mul (c := K * n) hi (hcont n).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n)]
    exact mul_le_mul_of_nonneg_right (hK _) n.cast_nonneg
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hz⟩ := exists_height (ht.eventually (Metric.closedBall_mem_nhds h0 (half_pos hε)))
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / min δ H)
  refine ⟨N, fun n hn => ?_⟩
  have hnN : 2 / min δ H < n := hN.trans_le (by exact_mod_cast hn)
  rw [div_lt_iff₀ (lt_min hδ hH)] at hnN
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hnδ : 2 < n * δ := hnN.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hn0)
  have hnH : 2 < n * H := hnN.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hn0)
  have e1 : (∫ z in Ioo 0 H, deriv step (n * z) * n * h z) - h0 =
      ∫ z in Ioo 0 H, deriv step (n * z) * n * (h z - h0) := by
    simp only [mul_sub]
    rw [integral_sub (hprod n) ((hII n).mul_const h0), integral_mul_const, hone n hnH.le, one_mul]
  rw [Real.dist_eq, e1]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  have e2 : ε / 2 = ∫ z in Ioo 0 H, deriv step (n * z) * n * (ε / 2) := by
    rw [integral_mul_const, hone n hnH.le, one_mul]
  rw [e2, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hII n).mul_const _) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
  filter_upwards [hz] with z hz hzH
  rw [norm_mul, Real.norm_eq_abs (deriv step (n * z) * n), abs_of_nonneg (hnn n z)]
  rcases lt_or_ge z δ with h1 | h1
  · refine mul_le_mul_of_nonneg_left ?_ (hnn n z)
    have := hz ⟨hzH.1, h1⟩
    rwa [dist_eq_norm] at this
  · have : 2 < n * z := hnδ.trans_le (mul_le_mul_of_nonneg_left h1 hn0)
    simp [deriv_step_of_two_lt this]

end BoxIdentity

/-- A stress tensor with integrable entries, whose entries `x-z` and `y-z` have boundary values on `Σ₀`, balanced by any integrable pressure and any vertical
force, satisfies `∫ M : S_w = -∫_{Σ₀} w · M ẑ` for every test field. Pressure and gravity drop out. -/
theorem box_identity (C : Cutout) {g : ℝ → ℝ} {M : Vec3 → Mat3} {p ρ : Vec3 → ℝ} {M₀ : (Fin 2 → ℝ) → Mat3}
    (hsym : ∀ r, (M r).IsSymm) (hM : ∀ i j, IntegrableOn (fun r => M r i j) C.box) (hp : IntegrableOn p C.box)
    (hbal : WeakDiv C.box (fun r => M r - p r • (1 : Mat3)) fun r => (ρ r * g (r 2)) • zhat)
    (htr : ∀ i : Fin 3, i ≠ 2 → AEStronglyMeasurable (fun s => M₀ s i 2) (volume.restrict C.base) ∧
      Tendsto (fun z => ∫⁻ s in C.base, ENNReal.ofReal |M (lift s z) i 2 - M₀ s i 2|) toPhotosphere (𝓝 0))
    {ψ : Vec3 → ℝ} (hψ : C.IsTest ψ) :
    ∫ r in C.box, frob (M r) (strain ψ r) = -∫ s in C.base, testField ψ (photo s) ⬝ᵥ (M₀ s *ᵥ zhat) := by
  classical
  set w := testField ψ with hwdef
  have hw : ContDiff ℝ 1 w := BoxIdentity.contDiff_testField hψ.contDiff
  have hw2 (r : Vec3) : w r 2 = 0 := rfl
  have hdiv (r : Vec3) : div w r = 0 := (sec32_strain_proof ψ hψ.contDiff r).2.2
  have hwall : ∀ r ∈ C.closedBox, r ∉ C.box → r 2 ≠ 0 → w r = 0 := by
    intro r h1 h2 h3
    have := (hψ.wall r h1 h2 h3).2
    ext i
    fin_cases i <;> simp [w, testField, this]
  have hopen := (BoxIdentity.isOpen_box C).measurableSet
  -- products of integrable functions with continuous functions
  have hbdd {f u : Vec3 → ℝ} (hf : IntegrableOn f C.box) (hu : Continuous u) :
      IntegrableOn (fun r => u r * f r) C.box := by
    obtain ⟨K, hK⟩ := (BoxIdentity.isCompact_closedBox C).exists_bound_of_continuousOn
      hu.continuousOn
    exact Integrable.bdd_mul (c := K) hf hu.aestronglyMeasurable
      ((ae_restrict_iff' hopen).2 (Eventually.of_forall fun r hr =>
        hK r (BoxIdentity.box_subset_closedBox C hr)))
  have hF : IntegrableOn (fun r => frob (M r) (symJac w r)) C.box := by
    unfold frob
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    exact (hbdd (hM i j) (BoxIdentity.continuous_symJac hw i j)).congr
      (Eventually.of_forall fun r => mul_comm _ _)
  have hwi (i : Fin 3) : Continuous fun r => w r i := (continuous_apply i).comp hw.continuous
  have hG (i : Fin 3) : IntegrableOn (fun r => w r i * M r i 2) C.box := hbdd (hM i 2) (hwi i)
  -- the cutoffs at the photosphere
  let ζ : ℕ → ℝ → ℝ := fun n z => BoxIdentity.step (n * z)
  have hζ (n : ℕ) : ContDiff ℝ 1 (ζ n) :=
    BoxIdentity.step_contDiff.comp (contDiff_const.mul contDiff_id)
  have hζ' (n : ℕ) : Continuous fun r : Vec3 => deriv (ζ n) (r 2) :=
    ((hζ n).continuous_deriv le_rfl).comp (continuous_apply 2)
  have hζc (n : ℕ) : Continuous fun r : Vec3 => ζ n (r 2) :=
    (hζ n).continuous.comp (continuous_apply 2)
  have hid (n : ℕ) (hn : 1 ≤ n) : ∫ r in C.box, ζ n (r 2) * frob (M r) (symJac w r) =
      -∑ i : Fin 3, ∫ r in C.box, deriv (ζ n) (r 2) * (w r i * M r i 2) := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h := BoxIdentity.slab_identity hsym hM hp hbal hw hw2 hdiv hwall (hζ n)
      (a := 1 / n) (by positivity) fun z hz => BoxIdentity.step_of_le_one (by
        rw [le_div_iff₀ hn'] at hz; linarith)
    simp only [Finset.mul_sum] at h
    rw [integral_add (hbdd hF (hζc n))
      (integrable_finsetSum _ fun i _ => hbdd (hG i) (hζ' n)),
      integral_finsetSum _ fun i _ => hbdd (hG i) (hζ' n)] at h
    linarith
  -- the volume term
  have hvol : Tendsto (fun n => ∫ r in C.box, ζ n (r 2) * frob (M r) (symJac w r)) atTop
      (𝓝 (∫ r in C.box, frob (M r) (symJac w r))) := by
    refine tendsto_integral_of_dominated_convergence (fun r => ‖frob (M r) (symJac w r)‖)
      (fun n => (hζc n).aestronglyMeasurable.mul hF.aestronglyMeasurable) hF.norm
      (fun n => Eventually.of_forall fun r => ?_)
      ((ae_restrict_iff' hopen).2 (Eventually.of_forall fun r hr => ?_))
    · rw [norm_mul, Real.norm_eq_abs (ζ n (r 2)), abs_of_nonneg (BoxIdentity.step_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (BoxIdentity.step_le_one _)
    · refine tendsto_const_nhds.congr' ?_
      have hr2 := (BoxIdentity.mem_box.1 hr).1
      obtain ⟨N, hN⟩ := exists_nat_ge (2 / r 2)
      filter_upwards [eventually_ge_atTop N] with n hn
      have : 2 / r 2 ≤ n := hN.trans (by exact_mod_cast hn)
      rw [div_le_iff₀ hr2] at this
      simp [ζ, BoxIdentity.step_of_two_le this]
  -- the boundary term
  have hbot (i : Fin 3) (hi : i ≠ 2) :
      IntegrableOn (fun s => w (photo s) i * M₀ s i 2) C.base ∧
      Tendsto (fun n => ∫ r in C.box, deriv (ζ n) (r 2) * (w r i * M r i 2)) atTop
        (𝓝 (∫ s in C.base, w (photo s) i * M₀ s i 2)) := by
    obtain ⟨h1, h2⟩ := BoxIdentity.tendsto_bottom (hM i 2) (hwi i) (htr i hi).1 (htr i hi).2
    constructor
    · have hc : Continuous fun s : Fin 2 → ℝ => w (photo s) i := by
        refine (hwi i).comp (continuous_pi fun k => ?_)
        fin_cases k
        · exact continuous_apply 0
        · exact continuous_apply 1
        · exact continuous_const
      obtain ⟨K, hK⟩ := (isCompact_Icc (a := C.lo) (b := C.hi)).exists_bound_of_continuousOn
        hc.continuousOn
      exact Integrable.bdd_mul (c := K) h1 hc.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hK))
    · refine (BoxIdentity.tendsto_step_integral C.H_pos (BoxIdentity.fubini_box C (hG i)).2.1
        h2).congr fun n => ?_
      rw [(BoxIdentity.fubini_box C (hbdd (hG i) (hζ' n))).2.2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [← integral_const_mul]
      rfl
  have hz2 (n : ℕ) : ∫ r in C.box, deriv (ζ n) (r 2) * (w r 2 * M r 2 2) = 0 := by
    simp [hw2]
  have hlim := (((hbot 0 (by decide)).2.add (hbot 1 (by decide)).2)).neg
  have heq : ∫ r in C.box, frob (M r) (symJac w r) =
      -((∫ s in C.base, w (photo s) 0 * M₀ s 0 2) + ∫ s in C.base, w (photo s) 1 * M₀ s 1 2) := by
    refine tendsto_nhds_unique hvol (hlim.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hid n hn, Fin.sum_univ_three, hz2, add_zero]
  change ∫ r in C.box, frob (M r) (symJac w r) = _
  rw [heq, ← integral_add (hbot 0 (by decide)).1 (hbot 1 (by decide)).1]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp [dotProduct, mulVec, zhat, Fin.sum_univ_three, hw2]

end SolarMHSVirial

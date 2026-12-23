-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs
public import SolarMHSVirial.Proofs.Thm1
public import SolarMHSVirial.Proofs.Lemma0Sec2
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

public section

/-!
# The field of the cavity: regularity, energy and balance
-/

namespace SolarMHSVirial

open Matrix Real MeasureTheory Set Filter Topology

/-- **Theorem 1**, the number `u₁`: it is the first positive root of `j₂`, and `j₁` is negative there. -/
theorem firstRoot_spec : 5.763459 < firstRoot ∧ firstRoot < 5.76346 ∧ sj2 firstRoot = 0 ∧ sj1 firstRoot < 0 ∧
    ∀ u, 0 < u → u < firstRoot → 0 < sj2 u := by
  obtain ⟨u₁, ha, hb, h2, -, h1, hne⟩ := thm1_first_root_proof
  have hpl := thm1_pi_lo
  have hpu := thm1_pi_hi
  have hu₁ : 0 < u₁ := by linarith
  have hleast : IsLeast {u | 0 < u ∧ sj2 u = 0} u₁ :=
    ⟨⟨hu₁, h2⟩, fun u hu => not_lt.mp fun h => hne u hu.1 h hu.2⟩
  have hroot : firstRoot = u₁ := hleast.csInf_eq
  have hF : thm1F u₁ = 0 := by
    rw [thm1_sj2_eq u₁ hu₁.ne', div_eq_zero_iff] at h2
    exact h2.resolve_right (pow_ne_zero 3 hu₁.ne')
  rw [hroot]
  refine ⟨ha, hb, h2, by linarith, fun u hu0 huu₁ => ?_⟩
  rw [thm1_sj2_eq u hu0.ne']
  refine div_pos ?_ (pow_pos hu0 3)
  rcases le_or_gt u π with h | h
  · exact thm1_F_pos_low hu0 h
  rcases le_or_gt u (3 * π / 2) with h' | h'
  · exact thm1_F_pos_mid h.le h'
  · have := thm1_F_strictAnti ⟨h'.le, by linarith⟩ ⟨by linarith, by linarith⟩ huu₁
    rwa [hF] at this

theorem firstRoot_pos : 0 < firstRoot := by
  linarith [firstRoot_spec.1]

namespace CavityField

open scoped ContDiff

/-! ### The functions `b_k` with `b_k(t²) = j_{k-1}(t) / t^{k-1}` -/

/-- The entire function with `cosSq (t²) = cos t`. -/
noncomputable def cosSq (s : ℝ) : ℝ :=
  FormalMultilinearSeries.ofScalarsSum (E := ℝ) (fun n : ℕ => (-1 : ℝ) ^ n / ((2 * n).factorial : ℝ)) s

lemma cosSq_sq (t : ℝ) : cosSq (t ^ 2) = Real.cos t := by
  rw [cosSq, FormalMultilinearSeries.ofScalars_sum_eq, ← (Real.hasSum_cos t).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [smul_eq_mul, ← pow_mul]
  ring

lemma cosSq_radius :
    (FormalMultilinearSeries.ofScalars ℝ (fun n : ℕ => (-1 : ℝ) ^ n / ((2 * n).factorial : ℝ))).radius = ⊤ := by
  apply FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto
  · exact Eventually.of_forall fun n => by positivity
  · have h : ∀ n : ℕ, ‖(-1 : ℝ) ^ n.succ / ((2 * n.succ).factorial : ℝ)‖ / ‖(-1 : ℝ) ^ n / ((2 * n).factorial : ℝ)‖ =
        1 / (2 * (n : ℝ) + 2) * (1 / (2 * (n : ℝ) + 1)) := by
      intro n
      have h2 : 2 * n.succ = 2 * n + 1 + 1 := by omega
      rw [h2, Nat.factorial_succ, Nat.factorial_succ]
      have h0 : ((2 * n).factorial : ℝ) ≠ 0 := by positivity
      simp only [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_natCast]
      push_cast
      field_simp
      ring
    refine squeeze_zero (g := fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun n => by positivity) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [h n]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h3 : 1 / (2 * (n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by linarith) (by linarith)
    have h4 : 1 / (2 * (n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    calc 1 / (2 * (n : ℝ) + 2) * (1 / (2 * (n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) * 1 :=
          mul_le_mul h3 h4 (by positivity) (by positivity)
      _ = _ := mul_one _

lemma cosSq_contDiff : ContDiff ℝ ∞ cosSq := by
  have h := (FormalMultilinearSeries.ofScalars ℝ
    (fun n : ℕ => (-1 : ℝ) ^ n / ((2 * n).factorial : ℝ))).hasFPowerSeriesOnBall (by rw [cosSq_radius]; simp)
  rw [cosSq_radius] at h
  have h2 : AnalyticOnNhd ℝ cosSq univ := by
    have := h.analyticOnNhd
    rwa [Metric.eball_top] at this
  exact (contDiffOn_univ.mp (h2.contDiffOn (n := ∞) uniqueDiffOn_univ))

/-- `b₀(s) = cos √s` and `b_{k+1} = -2 b_k'`. -/
noncomputable def bes : ℕ → ℝ → ℝ
  | 0 => cosSq
  | k + 1 => fun s => -2 * deriv (bes k) s

lemma bes_contDiff (k : ℕ) : ContDiff ℝ ∞ (bes k) := by
  induction k with
  | zero => exact cosSq_contDiff
  | succ k ih => exact contDiff_const.mul (contDiff_infty_iff_deriv.mp ih).2

lemma bes_hasDerivAt (k : ℕ) (s : ℝ) : HasDerivAt (bes k) (-(bes (k + 1) s) / 2) s := by
  have h := ((contDiff_infty_iff_deriv.mp (bes_contDiff k)).1 s).hasDerivAt
  convert h using 1
  simp only [bes]
  ring

lemma bes_succ_sq {k : ℕ} {h : ℝ → ℝ} {h' t : ℝ} (ht : 0 < t) (hk : ∀ x, 0 < x → bes k (x ^ 2) = h x)
    (hd : HasDerivAt h h' t) : bes (k + 1) (t ^ 2) = -h' / t := by
  have h1 : HasDerivAt (fun x : ℝ => bes k (x ^ 2)) (-(bes (k + 1) (t ^ 2)) / 2 * (((2 : ℕ) : ℝ) * t ^ (2 - 1))) t :=
    (bes_hasDerivAt k (t ^ 2)).comp t (hasDerivAt_pow 2 t)
  have h2 : HasDerivAt (fun x : ℝ => bes k (x ^ 2)) h' t :=
    hd.congr_of_eventuallyEq ((eventually_gt_nhds ht).mono fun x hx => hk x hx)
  have h3 := h1.unique h2
  rw [eq_div_iff ht.ne', ← h3]
  norm_num
  ring

lemma bes_zero_sq (t : ℝ) : bes 0 (t ^ 2) = Real.cos t := cosSq_sq t

lemma bes_one_sq {t : ℝ} (ht : 0 < t) : bes 1 (t ^ 2) = Real.sin t / t := by
  rw [bes_succ_sq ht (fun x _ => bes_zero_sq x) (Real.hasDerivAt_cos t), neg_neg]

lemma bes_two_sq {t : ℝ} (ht : 0 < t) : bes 2 (t ^ 2) = sj1 t / t := by
  rw [bes_succ_sq ht (fun x hx => bes_one_sq hx) ((Real.hasDerivAt_sin t).div (hasDerivAt_id' t) ht.ne')]
  unfold sj1
  field_simp
  ring

lemma sj1_div_hasDerivAt {t : ℝ} (ht : t ≠ 0) : HasDerivAt (fun x => sj1 x / x) (-sj2 t / t) t := by
  have h := (((Real.hasDerivAt_sin t).div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht)).sub
    ((Real.hasDerivAt_cos t).div (hasDerivAt_id' t) ht)).div (hasDerivAt_id' t) ht
  refine HasDerivAt.congr_deriv (h.congr_of_eventuallyEq (Eventually.of_forall fun x => rfl)) ?_
  unfold sj2
  simp only [Pi.sub_apply, Pi.div_apply]
  field_simp
  push_cast
  ring

lemma bes_three_sq {t : ℝ} (ht : 0 < t) : bes 3 (t ^ 2) = sj2 t / t ^ 2 := by
  rw [bes_succ_sq ht (fun x hx => bes_two_sq hx) (sj1_div_hasDerivAt ht.ne')]
  field_simp

lemma bes_rec_pos (k : ℕ) : ∀ s, 0 < s → s * bes (k + 2) s - (2 * k + 1) * bes (k + 1) s + bes k s = 0 := by
  induction k with
  | zero =>
    intro s hs
    have ht : 0 < √s := Real.sqrt_pos.mpr hs
    have h2 := bes_two_sq ht
    have h1 := bes_one_sq ht
    have h0 := bes_zero_sq √s
    have hsq := Real.sq_sqrt hs.le
    rw [hsq] at h0 h1 h2
    simp only [zero_add]
    rw [h0, h1, h2]
    nth_rw 1 [← hsq]
    unfold sj1
    field_simp
    push_cast
    ring
  | succ k ih =>
    intro s hs
    have hd := (((hasDerivAt_id' s).mul (bes_hasDerivAt (k + 2) s)).sub
      ((bes_hasDerivAt (k + 1) s).const_mul (2 * (k : ℝ) + 1))).add (bes_hasDerivAt k s)
    have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 s := hasDerivAt_const s 0
    have h1 := hd.unique (h0.congr_of_eventuallyEq ((eventually_gt_nhds hs).mono fun x hx => ih x hx))
    push_cast
    simp only [show k + 1 + 2 = k + 2 + 1 by ring, show k + 1 + 1 = k + 2 by ring] at h1 ⊢
    linear_combination (-2) * h1

lemma bes_rec (k : ℕ) {s : ℝ} (hs : 0 ≤ s) : s * bes (k + 2) s - (2 * k + 1) * bes (k + 1) s + bes k s = 0 := by
  have hc : Continuous fun s => s * bes (k + 2) s - (2 * k + 1) * bes (k + 1) s + bes k s :=
    ((continuous_id.mul (bes_contDiff _).continuous).sub (continuous_const.mul (bes_contDiff _).continuous)).add
      (bes_contDiff _).continuous
  have h : EqOn (fun s => s * bes (k + 2) s - (2 * k + 1) * bes (k + 1) s + bes k s) (fun _ => 0) (closure (Ioi 0)) :=
    EqOn.closure (fun x hx => bes_rec_pos k x hx) hc continuous_const
  rw [closure_Ioi] at h
  exact h hs

lemma bes_two_zero : bes 2 0 = 1 / 3 := by
  have h0 := bes_zero_sq 0
  have h1 := bes_rec 0 (le_refl 0)
  have h2 := bes_rec 1 (le_refl 0)
  norm_num at h0 h1 h2
  linarith

/-- The value `j₁(u₁)/u₁`. -/
noncomputable def endVal : ℝ := bes 2 (firstRoot ^ 2)

lemma endVal_eq : endVal = sj1 firstRoot / firstRoot := bes_two_sq firstRoot_pos

lemma endVal_neg : endVal < 0 := by
  rw [endVal_eq]
  exact div_neg_of_neg_of_pos firstRoot_spec.2.2.2.1 firstRoot_pos

lemma bes_three_end : bes 3 (firstRoot ^ 2) = 0 := by
  rw [bes_three_sq firstRoot_pos, firstRoot_spec.2.2.1, zero_div]

lemma endVal_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ firstRoot ^ 2) : endVal ≤ bes 2 s := by
  have hanti : AntitoneOn (bes 2) (Icc 0 (firstRoot ^ 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (bes_contDiff 2).continuous.continuousOn
      (fun x _ => (bes_hasDerivAt 2 x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(bes_hasDerivAt 2 x).deriv]
    have hx0 : 0 < √x := Real.sqrt_pos.mpr hx.1
    have hx1 : √x < firstRoot := (Real.sqrt_lt' firstRoot_pos).mpr hx.2
    have h := bes_three_sq hx0
    rw [Real.sq_sqrt hx.1.le] at h
    have : 0 < sj2 √x / x := div_pos (firstRoot_spec.2.2.2.2 _ hx0 hx1) hx.1
    rw [show 2 + 1 = 3 from rfl, h]
    linarith
  exact hanti ⟨h0, h1⟩ ⟨by positivity, le_refl _⟩ h1

/-! ### The profile `f(s)` of the vector potential, `s = |y|²`, inside the ball -/

/-- The factor `4π c₀ R²/u₁²`. -/
noncomputable def amp (c₀ R : ℝ) : ℝ := 4 * π * c₀ * R ^ 2 / firstRoot ^ 2

/-- `f(s) = (4π c₀ R²/u₁²) (b₂(u₁² s/R²)/b₂(u₁²) - 1)`. -/
noncomputable def prof (c₀ R s : ℝ) : ℝ := amp c₀ R * (bes 2 (firstRoot ^ 2 / R ^ 2 * s) / endVal - 1)

/-- The derivative of `prof`. -/
noncomputable def prof1 (c₀ R s : ℝ) : ℝ :=
  amp c₀ R * (firstRoot ^ 2 / R ^ 2) / endVal * (-(bes 3 (firstRoot ^ 2 / R ^ 2 * s)) / 2)

/-- The second derivative of `prof`. -/
noncomputable def prof2 (c₀ R s : ℝ) : ℝ :=
  amp c₀ R * (firstRoot ^ 2 / R ^ 2) ^ 2 / endVal * (bes 4 (firstRoot ^ 2 / R ^ 2 * s) / 4)

lemma prof_hasDerivAt (c₀ R s : ℝ) : HasDerivAt (prof c₀ R) (prof1 c₀ R s) s := by
  have h := (((((bes_hasDerivAt 2 (firstRoot ^ 2 / R ^ 2 * s)).comp s
    (thm1_hasDerivAt_lin (firstRoot ^ 2 / R ^ 2) s)).div_const endVal).sub_const 1).const_mul (amp c₀ R))
  refine HasDerivAt.congr_deriv h ?_
  simp only [prof1]
  ring

lemma prof1_hasDerivAt (c₀ R s : ℝ) : HasDerivAt (prof1 c₀ R) (prof2 c₀ R s) s := by
  have h := (((((bes_hasDerivAt 3 (firstRoot ^ 2 / R ^ 2 * s)).comp s
    (thm1_hasDerivAt_lin (firstRoot ^ 2 / R ^ 2) s)).neg).div_const 2).const_mul
      (amp c₀ R * (firstRoot ^ 2 / R ^ 2) / endVal))
  refine HasDerivAt.congr_deriv h ?_
  simp only [prof2]
  ring

lemma prof_contDiff (c₀ R : ℝ) : ContDiff ℝ ∞ (prof c₀ R) :=
  contDiff_const.mul ((((bes_contDiff 2).comp (contDiff_const.mul contDiff_id)).div_const _).sub contDiff_const)

lemma prof1_contDiff (c₀ R : ℝ) : ContDiff ℝ ∞ (prof1 c₀ R) :=
  contDiff_const.mul ((((bes_contDiff 3).comp (contDiff_const.mul contDiff_id)).neg).div_const _)

lemma prof_end (c₀ : ℝ) {R : ℝ} (hR : 0 < R) : prof c₀ R (R ^ 2) = 0 := by
  rw [prof, div_mul_cancel₀ _ (pow_ne_zero 2 hR.ne'), ← endVal, div_self endVal_neg.ne, sub_self, mul_zero]

lemma prof1_end (c₀ : ℝ) {R : ℝ} (hR : 0 < R) : prof1 c₀ R (R ^ 2) = 0 := by
  rw [prof1, div_mul_cancel₀ _ (pow_ne_zero 2 hR.ne'), bes_three_end]
  simp

/-- The radial equation in the variable `s = |y|²`. -/
lemma prof_ode (c₀ : ℝ) {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s) :
    4 * s * prof2 c₀ R s + 10 * prof1 c₀ R s + (firstRoot / R) ^ 2 * prof c₀ R s = -4 * π * c₀ := by
  have hu := firstRoot_pos
  have h := bes_rec 2 (s := firstRoot ^ 2 / R ^ 2 * s) (by positivity)
  have he : endVal ≠ 0 := endVal_neg.ne
  have hb : bes 2 (firstRoot ^ 2 / R ^ 2 * s) =
      5 * bes 3 (firstRoot ^ 2 / R ^ 2 * s) - firstRoot ^ 2 / R ^ 2 * s * bes 4 (firstRoot ^ 2 / R ^ 2 * s) := by
    norm_num at h
    linarith
  simp only [prof, prof1, prof2, amp, hb]
  field_simp
  ring

lemma mul_prof_nonpos (c₀ : ℝ) {R s : ℝ} (hR : 0 < R) (h0 : 0 ≤ s) (h1 : s ≤ R ^ 2) : c₀ * prof c₀ R s ≤ 0 := by
  have hu := firstRoot_pos
  have h2 : firstRoot ^ 2 / R ^ 2 * s ≤ firstRoot ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 := endVal_le (s := firstRoot ^ 2 / R ^ 2 * s) (by positivity) h2
  have h4 : bes 2 (firstRoot ^ 2 / R ^ 2 * s) / endVal ≤ 1 := (div_le_one_of_neg endVal_neg).mpr h3
  have h5 : c₀ * prof c₀ R s =
      4 * π * c₀ ^ 2 * R ^ 2 / firstRoot ^ 2 * (bes 2 (firstRoot ^ 2 / R ^ 2 * s) / endVal - 1) := by
    simp only [prof, amp]
    ring
  rw [h5]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

lemma prof_zero_ne : prof 1 1 0 ≠ 0 := by
  have hu := firstRoot_pos
  have h : bes 2 0 / endVal - 1 < 0 := by
    rw [bes_two_zero]
    linarith [div_neg_of_pos_of_neg (show (0 : ℝ) < 1 / 3 by norm_num) endVal_neg]
  simp only [prof, amp, mul_zero]
  exact mul_ne_zero (by positivity) h.ne

/-- `Φ(r)/r² = f(r²)`. -/
lemma cavityProfile_eq (c₀ : ℝ) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    cavityProfile c₀ R firstRoot r = prof c₀ R (r ^ 2) * r ^ 2 := by
  have hu := firstRoot_pos
  have ht : 0 < firstRoot * r / R := by positivity
  have h2 := bes_two_sq ht
  have hj : sj1 firstRoot ≠ 0 := firstRoot_spec.2.2.2.1.ne
  rw [prof, show firstRoot ^ 2 / R ^ 2 * r ^ 2 = (firstRoot * r / R) ^ 2 by ring, h2, endVal_eq]
  simp only [cavityProfile, amp]
  generalize sj1 (firstRoot * r / R) = J
  field_simp

/-! ### Cutting off at `s = R²` -/

/-- `h(s)` for `s < a` and `0` for `s ≥ a`. -/
noncomputable def cut (a : ℝ) (h : ℝ → ℝ) (s : ℝ) : ℝ := if s < a then h s else 0

lemma cut_eq_min {a : ℝ} {h : ℝ → ℝ} (ha : h a = 0) : cut a h = fun s => h (min s a) := by
  funext s
  unfold cut
  split_ifs with hs
  · rw [min_eq_left hs.le]
  · rw [min_eq_right (not_lt.mp hs), ha]

lemma cut_continuous {a : ℝ} {h : ℝ → ℝ} (hc : Continuous h) (ha : h a = 0) : Continuous (cut a h) := by
  rw [cut_eq_min ha]
  exact hc.comp (continuous_id.min continuous_const)

lemma cut_hasDerivAt {a : ℝ} {h h' : ℝ → ℝ} (hd : ∀ s, HasDerivAt h (h' s) s) (ha : h a = 0) (ha' : h' a = 0)
    (s : ℝ) : HasDerivAt (cut a h) (cut a h' s) s := by
  rcases lt_trichotomy s a with hs | hs | hs
  · have h1 : cut a h' s = h' s := ite_eq_left hs
    rw [h1]
    exact (hd s).congr_of_eventuallyEq ((eventually_lt_nhds hs).mono fun x hx => ite_eq_left hx)
  · subst hs
    have h1 : cut s h' s = 0 := ite_eq_right (lt_irrefl s)
    have h2 : cut s h s = 0 := ite_eq_right (lt_irrefl s)
    rw [h1, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := s)]
    refine HasDerivWithinAt.union ?_ ?_
    · have h3 := (hd s).hasDerivWithinAt (s := Iic s)
      rw [ha'] at h3
      refine h3.congr (fun x hx => ?_) (by rw [h2, ha])
      rcases lt_or_eq_of_le hx with hx | hx
      · exact ite_eq_left hx
      · rw [hx, h2, ha]
    · exact (hasDerivWithinAt_const s (Ici s) (0 : ℝ)).congr (fun x hx => ite_eq_right (not_lt.mpr hx)) h2
  · have h1 : cut a h' s = 0 := ite_eq_right (not_lt.mpr hs.le)
    rw [h1]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      ((eventually_gt_nhds hs).mono fun x hx => ite_eq_right (not_lt.mpr (le_of_lt hx)))

lemma cut_contDiff {a : ℝ} {h h' : ℝ → ℝ} (hd : ∀ s, HasDerivAt h (h' s) s) (hc : Continuous h') (ha : h a = 0)
    (ha' : h' a = 0) : ContDiff ℝ 1 (cut a h) := by
  have hD := cut_hasDerivAt hd ha ha'
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (hD s).differentiableAt, ?_⟩
  rw [show deriv (cut a h) = cut a h' from funext fun s => (hD s).deriv]
  exact cut_continuous hc ha'

/-! ### The fields in terms of the profile -/

lemma eucl_lt_iff {R : ℝ} (hR : 0 < R) (y : Vec3) : eucl y < R ↔ y ⬝ᵥ y < R ^ 2 := Real.sqrt_lt' hR

lemma dot_self_contDiff : ContDiff ℝ ∞ fun y : Vec3 => y ⬝ᵥ y := by
  simp only [dotProduct, Fin.sum_univ_three]
  fun_prop

/-- The vector `(-y₁, y₀, 0)`. -/
def rot (y : Vec3) : Vec3 := ![-y 1, y 0, 0]

lemma rot_contDiff : ContDiff ℝ ∞ rot := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [rot] <;> fun_prop

lemma cavityVector_eq (c₀ : ℝ) {R : ℝ} (hR : 0 < R) :
    cavityVector c₀ R = fun y => cut (R ^ 2) (prof c₀ R) (y ⬝ᵥ y) • rot y := by
  funext y
  unfold cavityVector cut
  simp only [eucl_lt_iff hR]
  split_ifs with h
  · rcases eq_or_ne y 0 with rfl | hy
    · have h0 : rot 0 = 0 := by
        funext i
        fin_cases i <;> simp [rot]
      rw [h0, smul_zero]
      exact (congrArg _ h0).trans (smul_zero _)
    · have h0 : 0 < y ⬝ᵥ y := lt_of_le_of_ne (dot_self_nonneg y) fun h => hy (dotProduct_self_eq_zero.mp h.symm)
      have h1 : 0 < eucl y := Real.sqrt_pos.mpr h0
      rw [cavityProfile_eq c₀ hR h1, ← dot_self_eq_eucl_sq, mul_div_cancel_right₀ _ h0.ne']
      rfl
  · rw [zero_smul]

lemma cavityPressure_eq (c₀ : ℝ) {R : ℝ} (hR : 0 < R) :
    cavityPressure c₀ R = fun y => c₀ * cut (R ^ 2) (prof c₀ R) (y ⬝ᵥ y) * (y 0 ^ 2 + y 1 ^ 2) := by
  funext y
  unfold cavityPressure cut
  simp only [eucl_lt_iff hR]
  split_ifs with h
  · rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have h0 : 0 < y ⬝ᵥ y := lt_of_le_of_ne (dot_self_nonneg y) fun h => hy (dotProduct_self_eq_zero.mp h.symm)
      have h1 : 0 < eucl y := Real.sqrt_pos.mpr h0
      rw [cavityProfile_eq c₀ hR h1, ← dot_self_eq_eucl_sq]
      field_simp
  · simp

lemma cutProf_contDiff (c₀ : ℝ) {R : ℝ} (hR : 0 < R) : ContDiff ℝ 1 (cut (R ^ 2) (prof c₀ R)) :=
  cut_contDiff (prof_hasDerivAt c₀ R) (prof1_contDiff c₀ R).continuous (prof_end c₀ hR) (prof1_end c₀ hR)

/-! ### Gradients -/

/-- The linear map `v ↦ d · v`. -/
noncomputable def dotL (d : Vec3) : Vec3 →L[ℝ] ℝ := ∑ k, d k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k

lemma dotL_single (d : Vec3) (j : Fin 3) : dotL d (Pi.single j 1) = d j := by
  simp [dotL, Pi.single_apply]

/-- `f` is differentiable at `y` with the gradient `d`. -/
def HasGrad (f : Vec3 → ℝ) (d : Vec3) (y : Vec3) : Prop := HasFDerivAt f (dotL d) y

lemma HasGrad.fderiv_single {f : Vec3 → ℝ} {d y : Vec3} (h : HasGrad f d y) (j : Fin 3) :
    fderiv ℝ f y (Pi.single j 1) = d j := by
  rw [HasFDerivAt.fderiv h, dotL_single]

lemma HasGrad.congr' {f : Vec3 → ℝ} {d d' y : Vec3} (h : HasGrad f d y) (hd : d = d') : HasGrad f d' y := hd ▸ h

lemma hasGrad_coord (i : Fin 3) (y : Vec3) : HasGrad (fun y => y i) (Pi.single i 1) y := by
  have h : dotL (Pi.single i 1) = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i := by
    ext v
    simp [dotL, Pi.single_apply]
  unfold HasGrad
  rw [h]
  exact hasFDerivAt_apply i y

lemma dotL_add (d e : Vec3) : dotL (d + e) = dotL d + dotL e := by
  ext v; simp [dotL, add_smul, Finset.sum_add_distrib]

lemma dotL_smul (c : ℝ) (d : Vec3) : dotL (c • d) = c • dotL d := by
  ext v; simp [dotL, Finset.mul_sum, mul_assoc]

lemma HasGrad.add {f g : Vec3 → ℝ} {d e y : Vec3} (hf : HasGrad f d y) (hg : HasGrad g e y) :
    HasGrad (fun y => f y + g y) (d + e) y := by
  unfold HasGrad
  rw [dotL_add]
  exact HasFDerivAt.add hf hg

lemma HasGrad.mul {f g : Vec3 → ℝ} {d e y : Vec3} (hf : HasGrad f d y) (hg : HasGrad g e y) :
    HasGrad (fun y => f y * g y) (f y • e + g y • d) y := by
  unfold HasGrad
  rw [dotL_add, dotL_smul, dotL_smul]
  exact HasFDerivAt.mul hf hg

lemma HasGrad.const_mul {g : Vec3 → ℝ} {e y : Vec3} (c : ℝ) (hg : HasGrad g e y) :
    HasGrad (fun y => c * g y) (c • e) y := by
  unfold HasGrad
  rw [dotL_smul]
  exact HasFDerivAt.const_mul hg c

lemma HasGrad.comp {h : ℝ → ℝ} {h' : ℝ} {g : Vec3 → ℝ} {e y : Vec3} (hh : HasDerivAt h h' (g y)) (hg : HasGrad g e y) :
    HasGrad (fun y => h (g y)) (h' • e) y := by
  unfold HasGrad
  rw [dotL_smul]
  exact hh.comp_hasFDerivAt y hg

lemma hasGrad_dot_self (y : Vec3) : HasGrad (fun y => y ⬝ᵥ y) ((2 : ℝ) • y) y := by
  have h := (((hasGrad_coord 0 y).mul (hasGrad_coord 0 y)).add ((hasGrad_coord 1 y).mul (hasGrad_coord 1 y))).add
    ((hasGrad_coord 2 y).mul (hasGrad_coord 2 y))
  have he : (fun y : Vec3 => y ⬝ᵥ y) = fun y => y 0 * y 0 + y 1 * y 1 + y 2 * y 2 := by
    funext y; simp [dotProduct, Fin.sum_univ_three]
  rw [he]
  refine h.congr' ?_
  funext j
  fin_cases j <;> simp <;> ring

lemma hasGrad_radial {h : ℝ → ℝ} {h' : ℝ} {y : Vec3} (hh : HasDerivAt h h' (y ⬝ᵥ y)) :
    HasGrad (fun y => h (y ⬝ᵥ y)) ((2 * h') • y) y :=
  (HasGrad.comp (g := fun y => y ⬝ᵥ y) hh (hasGrad_dot_self y)).congr' (by rw [smul_smul, mul_comm])

lemma hasFDerivAt_of_grad {F : Vec3 → Vec3} {D : Fin 3 → Vec3} {y : Vec3} (h : ∀ i, HasGrad (fun y => F y i) (D i) y) :
    DifferentiableAt ℝ F y ∧ ∀ i j, pd F y i j = D i j := by
  have hd : DifferentiableAt ℝ F y := differentiableAt_pi.mpr fun i => HasFDerivAt.differentiableAt (h i)
  refine ⟨hd, fun i j => ?_⟩
  have h1 := (hasFDerivAt_pi'.mp hd.hasFDerivAt i).unique (h i)
  have h2 := congrArg (fun L : Vec3 →L[ℝ] ℝ => L (Pi.single j 1)) h1
  simpa [pd, dotL_single] using h2

/-! ### The field -/

/-- The field `∇ × (f e) + α f e` with `e = (-y₁, y₀, 0)`, `f = f(|y|²)`, `f₁ = f'(|y|²)`. -/
def fieldOf (α f f₁ : ℝ) (y : Vec3) : Vec3 :=
  ![-2 * f₁ * (y 0 * y 2) + -α * f * y 1, -2 * f₁ * (y 1 * y 2) + α * f * y 0, 2 * f + 2 * f₁ * (y 0 * y 0 + y 1 * y 1)]

lemma curl_radial {h : ℝ → ℝ} {h' : ℝ} {y : Vec3} (hh : HasDerivAt h h' (y ⬝ᵥ y)) :
    curl (fun y => h (y ⬝ᵥ y) • rot y) y = fieldOf 0 (h (y ⬝ᵥ y)) h' y := by
  have hr := hasGrad_radial hh
  have h0 : HasGrad (fun y : Vec3 => (h (y ⬝ᵥ y) • rot y) 0) _ y :=
    ((hr.mul (hasGrad_coord 1 y)).const_mul (-1)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => by simp [rot])
  have h1 : HasGrad (fun y : Vec3 => (h (y ⬝ᵥ y) • rot y) 1) _ y :=
    (hr.mul (hasGrad_coord 0 y)).congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [rot])
  have h2 : HasGrad (fun y : Vec3 => (h (y ⬝ᵥ y) • rot y) 2) _ y :=
    ((hasGrad_coord 0 y).const_mul 0).congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [rot])
  obtain ⟨-, hp⟩ := hasFDerivAt_of_grad (F := fun y => h (y ⬝ᵥ y) • rot y) (D := ![_, _, _]) (y := y)
    (fun i => by fin_cases i; exacts [h0, h1, h2])
  funext i
  simp only [curl, hp]
  fin_cases i <;> simp [fieldOf] <;> ring

/-- `δB = ∇ × (f e) + α f e` in all of space. -/
lemma cavityField_eq (c₀ : ℝ) {R : ℝ} (hR : 0 < R) (y : Vec3) :
    cavityField c₀ R y = fieldOf (firstRoot / R) (cut (R ^ 2) (prof c₀ R) (y ⬝ᵥ y))
      (cut (R ^ 2) (prof1 c₀ R) (y ⬝ᵥ y)) y := by
  unfold cavityField
  rw [cavityVector_eq c₀ hR, curl_radial (cut_hasDerivAt (prof_hasDerivAt c₀ R) (prof_end c₀ hR) (prof1_end c₀ hR) _)]
  funext i
  fin_cases i <;> simp [fieldOf, rot] <;> ring

/-- The field inside the ball, continued to all of space. -/
noncomputable def inner (c₀ R : ℝ) (y : Vec3) : Vec3 :=
  fieldOf (firstRoot / R) (prof c₀ R (y ⬝ᵥ y)) (prof1 c₀ R (y ⬝ᵥ y)) y

lemma cavityField_eq_inner (c₀ : ℝ) {R : ℝ} (hR : 0 < R) (y : Vec3) :
    cavityField c₀ R y = if eucl y < R then inner c₀ R y else 0 := by
  rw [cavityField_eq c₀ hR]
  unfold cut inner
  simp only [eucl_lt_iff hR]
  split_ifs with h
  · rfl
  · funext i
    fin_cases i <;> simp [fieldOf]

/-! ### The closed ball -/

/-- The linear bijection onto Euclidean space. -/
noncomputable def toE : Vec3 ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm

lemma eucl_eq_toE (y : Vec3) : eucl y = ‖toE y‖ := eucl_eq_norm y

lemma eucl_continuous : Continuous eucl := by
  rw [show eucl = fun y => ‖toE y‖ from funext eucl_eq_toE]
  exact toE.continuous.norm

lemma ball_eq_preimage (R : ℝ) : {y : Vec3 | eucl y ≤ R} = toE ⁻¹' Metric.closedBall 0 R := by
  ext y
  simp [eucl_eq_toE]

lemma ball_convex (R : ℝ) : Convex ℝ {y : Vec3 | eucl y ≤ R} := by
  rw [ball_eq_preimage]
  exact (convex_closedBall _ _).linear_preimage toE.toLinearEquiv.toLinearMap

lemma ball_isCompact (R : ℝ) : IsCompact {y : Vec3 | eucl y ≤ R} := by
  rw [ball_eq_preimage]
  exact toE.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)

lemma sphere_null (R : ℝ) : ∀ᵐ y : Vec3, eucl y ≠ R := by
  have hmp := PiLp.volume_preserving_toLp (Fin 3)
  have h : volume {y : Vec3 | eucl y = R} = 0 := by
    have he : {y : Vec3 | eucl y = R} = WithLp.toLp 2 ⁻¹' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
      ext y
      simp [eucl_eq_norm]
    rw [he, hmp.measure_preimage Metric.isClosed_sphere.measurableSet.nullMeasurableSet]
    exact Measure.addHaar_sphere _ _ _
  rw [ae_iff]
  simpa using h

/-- A continuously differentiable function that is zero on the sphere, continued by zero, is Lipschitz. -/
lemma glue_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Vec3 → E} {R : ℝ}
    (hP : ContDiff ℝ 1 P) (h0 : ∀ y, eucl y = R → P y = 0) :
    ∃ K, LipschitzWith K fun y => if eucl y < R then P y else 0 := by
  obtain ⟨K, hK⟩ := hP.contDiffOn.exists_lipschitzOnWith one_ne_zero (ball_convex R) (ball_isCompact R)
  have key : ∀ x y : Vec3, eucl x < R → R ≤ eucl y → ‖P x‖ ≤ K * dist x y := by
    intro x y hx hy
    have hc : ContinuousOn (fun t : ℝ => eucl (x + t • (y - x))) (Icc 0 1) :=
      (eucl_continuous.comp (by fun_prop)).continuousOn
    have hR : R ∈ Icc (eucl (x + (0 : ℝ) • (y - x))) (eucl (x + (1 : ℝ) • (y - x))) := by
      simpa using ⟨hx.le, hy⟩
    obtain ⟨t, ht, hz⟩ := intermediate_value_Icc zero_le_one hc hR
    have h1 := hK.dist_le_mul x hx.le (x + t • (y - x)) (le_of_eq hz)
    rw [h0 _ hz, dist_zero_right] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ K.2)
    rw [dist_self_add_right, norm_smul, Real.norm_of_nonneg ht.1, dist_comm, dist_eq_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  by_cases hx : eucl x < R <;> by_cases hy : eucl y < R
  · simp only [hx, hy, ↓reduceIte]
    exact hK.dist_le_mul x hx.le y hy.le
  · simp only [hx, hy, ↓reduceIte, dist_zero_right]
    exact key x y hx (not_lt.mp hy)
  · simp only [hx, hy, ↓reduceIte, dist_zero_left]
    rw [dist_comm]
    exact key y x hy (not_lt.mp hx)
  · simp only [hx, hy, ↓reduceIte, dist_self]
    exact mul_nonneg K.2 dist_nonneg

lemma compactSupport_of_outside {E : Type*} [Zero E] {f : Vec3 → E} {R : ℝ} (h : ∀ y, R ≤ eucl y → f y = 0) :
    HasCompactSupport f :=
  HasCompactSupport.intro (ball_isCompact R) fun y hy => h y (not_le.mp hy).le

/-! ### Integration by parts for a Lipschitz field that is zero outside the ball -/

/-- A continuously differentiable function with compact support that agrees with `χ` near the closed ball. -/
lemma exists_cutoff {R : ℝ} {χ : Vec3 → ℝ} {U : Set Vec3} (hU : IsOpen U) (hR' : {y | eucl y ≤ R} ⊆ U)
    (hχ : ContDiffOn ℝ 1 χ U) :
    ∃ g : Vec3 → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ ∀ y, eucl y ≤ R → g =ᶠ[𝓝 y] χ := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between (ball_isCompact R) hU hR'
  obtain ⟨η, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := 1) (modelWithCornersSelf ℝ Vec3)
    (ball_isCompact R).isClosed hKL
  have hη : ContDiff ℝ 1 η := η.contMDiff.contDiff
  have hsupp : tsupport η ⊆ L := closure_minimal (fun y hy => by_contra fun h => hy (h0 y h)) hL.isClosed
  refine ⟨fun y => η y * χ y, contDiff_iff_contDiffAt.mpr fun y => ?_, ?_, fun y hy => ?_⟩
  · by_cases hy : y ∈ U
    · exact hη.contDiffAt.mul (hχ.contDiffAt (hU.mem_nhds hy))
    · have h2 : η =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hy (hLU (hsupp h))
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (h2.mono fun z hz => ?_)
      simp [hz]
  · exact HasCompactSupport.intro hL fun y hy => by simp [h0 y hy]
  · have h2 : ∀ᶠ z in 𝓝 y, η z = 1 := (eventually_nhdsSet_iff_forall.mp h1) y hy
    exact h2.mono fun z hz => by simp [hz]

lemma integral_by_parts {R : ℝ} {N : Fin 3 → Vec3 → ℝ} (hN : ∀ j, ∃ K, LipschitzWith K (N j))
    (h0 : ∀ j y, R ≤ eucl y → N j y = 0)
    (hdiv : ∀ᵐ y, ∑ j, fderiv ℝ (N j) y (Pi.single j 1) = 0) {χ : Vec3 → ℝ} {U : Set Vec3} (hU : IsOpen U)
    (hR' : {y | eucl y ≤ R} ⊆ U) (hχ : ContDiffOn ℝ 1 χ U) :
    Integrable (fun y => ∑ j, N j y * fderiv ℝ χ y (Pi.single j 1)) ∧
      ∫ y, ∑ j, N j y * fderiv ℝ χ y (Pi.single j 1) = 0 := by
  obtain ⟨g, hg, hgc, hge⟩ := exists_cutoff hU hR' hχ
  choose K hK using hN
  obtain ⟨D, hD⟩ := hg.lipschitzWith_of_hasCompactSupport hgc one_ne_zero
  have heq : ∀ y, ∑ j, N j y * fderiv ℝ χ y (Pi.single j 1) = ∑ j, N j y * fderiv ℝ g y (Pi.single j 1) := by
    intro y
    rcases le_or_gt (eucl y) R with hy | hy
    · rw [(hge y hy).fderiv_eq]
    · simp [h0 _ y hy.le]
  simp only [heq]
  have hgd : ∀ j : Fin 3, Continuous fun y => fderiv ℝ g y (Pi.single j 1) := fun j =>
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hI : ∀ j, Integrable fun y => N j y * fderiv ℝ g y (Pi.single j 1) := fun j =>
    ((hK j).continuous.mul (hgd j)).integrable_of_hasCompactSupport (compactSupport_of_outside (h0 j)).mul_right
  refine ⟨integrable_finsetSum _ fun j _ => hI j, ?_⟩
  have hJ : ∀ j : Fin 3, Integrable fun y => lineDeriv ℝ (N j) y (Pi.single j 1) * g y := fun j =>
    Integrable.mul_of_top_right (hg.continuous.integrable_of_hasCompactSupport hgc) ((hK j).memLp_lineDeriv _)
  have hP : ∀ j : Fin 3, ∫ y, N j y * fderiv ℝ g y (Pi.single j 1) =
      -∫ y, lineDeriv ℝ (N j) y (Pi.single j 1) * g y := by
    intro j
    rw [(hK j).integral_lineDeriv_mul_eq hD hgc, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [(hg.differentiable one_ne_zero y).lineDeriv_eq_fderiv, map_neg]
    ring
  rw [integral_finsetSum _ fun j _ => hI j, Finset.sum_congr rfl fun j _ => hP j, Finset.sum_neg_distrib,
    ← integral_finsetSum _ fun j _ => hJ j, neg_eq_zero]
  refine integral_eq_zero_of_ae ?_
  have hd : ∀ᵐ y, ∀ j, DifferentiableAt ℝ (N j) y := ae_all_iff.mpr fun j => (hK j).ae_differentiableAt
  filter_upwards [hdiv, hd] with y hy hdy
  rw [← Finset.sum_mul, Finset.sum_congr rfl fun j _ => (hdy j).lineDeriv_eq_fderiv, hy]
  simp

/-! ### The equations inside the ball -/

lemma inner_contDiff (c₀ R : ℝ) : ContDiff ℝ ∞ (inner c₀ R) := by
  have h := (prof_contDiff c₀ R).comp dot_self_contDiff
  have h1 := (prof1_contDiff c₀ R).comp dot_self_contDiff
  simp only [Function.comp_def] at h h1
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp only [inner, fieldOf] <;> simp <;> fun_prop

/-- The gradients of the three components of the field inside the ball. -/
noncomputable def innerD (c₀ R : ℝ) (y : Vec3) : Fin 3 → Vec3 :=
  let f := prof c₀ R (y ⬝ᵥ y)
  let f₁ := prof1 c₀ R (y ⬝ᵥ y)
  let f₂ := prof2 c₀ R (y ⬝ᵥ y)
  let α := firstRoot / R
  ![fun j => -4 * f₂ * y j * (y 0 * y 2) - 2 * f₁ * ((if j = 0 then y 2 else 0) + if j = 2 then y 0 else 0)
      - α * (2 * f₁ * y j * y 1 + if j = 1 then f else 0),
    fun j => -4 * f₂ * y j * (y 1 * y 2) - 2 * f₁ * ((if j = 1 then y 2 else 0) + if j = 2 then y 1 else 0)
      + α * (2 * f₁ * y j * y 0 + if j = 0 then f else 0),
    fun j => 4 * f₁ * y j + 4 * f₂ * y j * (y 0 * y 0 + y 1 * y 1)
      + 4 * f₁ * ((if j = 0 then y 0 else 0) + if j = 1 then y 1 else 0)]

lemma inner_pd (c₀ R : ℝ) (y : Vec3) :
    DifferentiableAt ℝ (inner c₀ R) y ∧ ∀ i j, pd (inner c₀ R) y i j = innerD c₀ R y i j := by
  have hf := hasGrad_radial (y := y) (prof_hasDerivAt c₀ R _)
  have hf1 := hasGrad_radial (y := y) (prof1_hasDerivAt c₀ R _)
  have c0 := hasGrad_coord 0 y
  have c1 := hasGrad_coord 1 y
  have c2 := hasGrad_coord 2 y
  refine hasFDerivAt_of_grad fun i => ?_
  fin_cases i
  · refine HasGrad.congr' (((hf1.const_mul (-2)).mul (c0.mul c2)).add ((hf.const_mul (-(firstRoot / R))).mul c1)) ?_
    funext j
    fin_cases j <;> simp [innerD] <;> ring
  · refine HasGrad.congr' (((hf1.const_mul (-2)).mul (c1.mul c2)).add ((hf.const_mul (firstRoot / R)).mul c0)) ?_
    funext j
    fin_cases j <;> simp [innerD] <;> ring
  · refine HasGrad.congr' ((hf.const_mul 2).add ((hf1.const_mul 2).mul ((c0.mul c0).add (c1.mul c1)))) ?_
    funext j
    fin_cases j <;> simp [innerD] <;> ring

lemma div_inner (c₀ R : ℝ) (y : Vec3) : div (inner c₀ R) y = 0 := by
  simp only [div, (inner_pd c₀ R y).2, Fin.sum_univ_three]
  simp [innerD]
  ring

lemma curl_inner (c₀ : ℝ) {R : ℝ} (hR : 0 < R) (y : Vec3) :
    curl (inner c₀ R) y = (firstRoot / R) • inner c₀ R y + (4 * π * c₀) • rot y := by
  have h := prof_ode c₀ hR (dot_self_nonneg y)
  have hs : y ⬝ᵥ y = y 0 * y 0 + y 1 * y 1 + y 2 * y 2 := by simp [dotProduct, Fin.sum_univ_three]
  simp only [curl, (inner_pd c₀ R y).2]
  simp only [innerD, inner, fieldOf]
  generalize prof2 c₀ R (y ⬝ᵥ y) = f₂ at h ⊢
  generalize prof1 c₀ R (y ⬝ᵥ y) = f₁ at h ⊢
  generalize prof c₀ R (y ⬝ᵥ y) = f at h ⊢
  rw [hs] at h
  funext i
  fin_cases i
  · simp [rot]
    linear_combination y 1 * h
  · simp [rot]
    linear_combination (-y 0) * h
  · simp [rot]
    ring

/-- The pressure inside the ball, continued to all of space. -/
noncomputable def innerP (c₀ R : ℝ) (y : Vec3) : ℝ := c₀ * prof c₀ R (y ⬝ᵥ y) * (y 0 * y 0 + y 1 * y 1)

lemma cavityPressure_eq_inner (c₀ : ℝ) {R : ℝ} (hR : 0 < R) (y : Vec3) :
    cavityPressure c₀ R y = if eucl y < R then innerP c₀ R y else 0 := by
  rw [cavityPressure_eq c₀ hR]
  unfold cut innerP
  simp only [eucl_lt_iff hR]
  split_ifs with h
  · ring
  · ring

lemma innerP_contDiff (c₀ R : ℝ) : ContDiff ℝ ∞ (innerP c₀ R) := by
  have h := (prof_contDiff c₀ R).comp dot_self_contDiff
  simp only [Function.comp_def] at h
  unfold innerP
  fun_prop

lemma innerP_grad (c₀ R : ℝ) (y : Vec3) :
    HasGrad (innerP c₀ R) (c₀ • crossProduct (rot y) (inner c₀ R y)) y := by
  have hf := hasGrad_radial (y := y) (prof_hasDerivAt c₀ R _)
  have c0 := hasGrad_coord 0 y
  have c1 := hasGrad_coord 1 y
  refine HasGrad.congr' ((hf.const_mul c₀).mul ((c0.mul c0).add (c1.mul c1))) ?_
  funext j
  fin_cases j <;> simp [cross_apply, rot, inner, fieldOf] <;> ring

/-- The tensor `T_M(δB) - δp I₃` inside the ball. -/
noncomputable def innerN (c₀ R : ℝ) (y : Vec3) : Mat3 :=
  maxwellStress (inner c₀ R y) - innerP c₀ R y • (1 : Mat3)

lemma innerN_contDiff (c₀ R : ℝ) (i j : Fin 3) : ContDiff ℝ ∞ fun y => innerN c₀ R y i j := by
  have h := contDiff_pi.mp (inner_contDiff c₀ R)
  have hp := innerP_contDiff c₀ R
  simp only [innerN, Matrix.sub_apply, maxwellStress_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

lemma divMat_innerN (c₀ : ℝ) {R : ℝ} (hR : 0 < R) (y : Vec3) (i : Fin 3) :
    ∑ j, fderiv ℝ (fun y => innerN c₀ R y i j) y (Pi.single j 1) = 0 := by
  have hd := (inner_pd c₀ R y).1
  have hs := congrFun (sec2_divStress_proof (inner c₀ R) y hd (div_inner c₀ R y)).1 i
  have hT : ∀ j, DifferentiableAt ℝ (fun y => maxwellStress (inner c₀ R y) i j) y := by
    intro j
    have h : ∀ k, DifferentiableAt ℝ (fun y => inner c₀ R y k) y := differentiableAt_pi.mp hd
    simp only [maxwellStress_apply]
    fun_prop
  have hP := innerP_grad c₀ R y
  have hP' : DifferentiableAt ℝ (innerP c₀ R) y := HasFDerivAt.differentiableAt hP
  have h1 : ∀ j, fderiv ℝ (fun y => innerN c₀ R y i j) y (Pi.single j 1) =
      fderiv ℝ (fun y => maxwellStress (inner c₀ R y) i j) y (Pi.single j 1) -
        (c₀ • crossProduct (rot y) (inner c₀ R y)) j * (1 : Mat3) i j := by
    intro j
    have h2 : (fun y => innerN c₀ R y i j) =
        fun y => maxwellStress (inner c₀ R y) i j - innerP c₀ R y * (1 : Mat3) i j := by
      funext z
      simp [innerN]
    rw [h2, fderiv_fun_sub (hT j) (hP'.mul_const _), fderiv_mul_const hP', _root_.sub_apply, _root_.smul_apply,
      hP.fderiv_single, smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib]
  have h3 : ∑ j, fderiv ℝ (fun y => maxwellStress (inner c₀ R y) i j) y (Pi.single j 1) =
      ((1 / (4 * π)) • crossProduct (curl (inner c₀ R) y) (inner c₀ R y)) i := hs
  have h4 : ∑ j, (c₀ • crossProduct (rot y) (inner c₀ R y)) j * (1 : Mat3) i j =
      (c₀ • crossProduct (rot y) (inner c₀ R y)) i := by
    simp [Matrix.one_apply]
  rw [h3, h4, curl_inner c₀ hR]
  have h5 : (1 / (4 * π)) • crossProduct ((firstRoot / R) • inner c₀ R y + (4 * π * c₀) • rot y) (inner c₀ R y) =
      c₀ • crossProduct (rot y) (inner c₀ R y) := by
    rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, cross_self,
      smul_zero, zero_add, smul_smul]
    congr 1
    field_simp
  rw [h5, sub_self]

/-! ### The equations in all of space -/

lemma inner_sphere (c₀ : ℝ) {R : ℝ} (hR : 0 < R) {y : Vec3} (hy : eucl y = R) : inner c₀ R y = 0 := by
  unfold inner
  rw [dot_self_eq_eucl_sq, hy, prof_end c₀ hR, prof1_end c₀ hR]
  funext i
  fin_cases i <;> simp [fieldOf]

lemma innerP_sphere (c₀ : ℝ) {R : ℝ} (hR : 0 < R) {y : Vec3} (hy : eucl y = R) : innerP c₀ R y = 0 := by
  unfold innerP
  rw [dot_self_eq_eucl_sq, hy, prof_end c₀ hR]
  ring

lemma maxwellStress_zero : maxwellStress 0 = 0 := by
  ext i j
  simp [maxwellStress_apply]

/-- The derivatives of a function that is `P` in the ball and `0` outside. -/
lemma glue_fderiv {P : Vec3 → ℝ} {R : ℝ} {y : Vec3} :
    (eucl y < R → fderiv ℝ (fun y => if eucl y < R then P y else 0) y = fderiv ℝ P y) ∧
      (R < eucl y → fderiv ℝ (fun y => if eucl y < R then P y else 0) y = 0) := by
  constructor
  · intro hy
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [(isOpen_lt eucl_continuous continuous_const).mem_nhds hy] with z hz
    exact ite_eq_left hz
  · intro hy
    have h : (fun y => if eucl y < R then P y else 0) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const eucl_continuous).mem_nhds hy] with z hz
      exact ite_eq_right (not_lt.mpr (le_of_lt hz))
    rw [h.fderiv_eq]
    simp

/-- Integration by parts for a vector field that is smooth and free of divergence in the closed ball, zero on the sphere,
and continued by zero. -/
lemma glued_by_parts {R : ℝ} {P : Fin 3 → Vec3 → ℝ} (hP : ∀ j, ContDiff ℝ 1 (P j)) (h0 : ∀ j y, eucl y = R → P j y = 0)
    (hdiv : ∀ y, ∑ j, fderiv ℝ (P j) y (Pi.single j 1) = 0) {χ : Vec3 → ℝ} {U : Set Vec3} (hU : IsOpen U)
    (hR' : {y | eucl y ≤ R} ⊆ U) (hχ : ContDiffOn ℝ 1 χ U) :
    Integrable (fun y => ∑ j, (if eucl y < R then P j y else 0) * fderiv ℝ χ y (Pi.single j 1)) ∧
      ∫ y, ∑ j, (if eucl y < R then P j y else 0) * fderiv ℝ χ y (Pi.single j 1) = 0 := by
  refine integral_by_parts (N := fun j y => if eucl y < R then P j y else 0) (fun j => glue_lipschitz (hP j) (h0 j))
    (fun j y hy => ite_eq_right (not_lt.mpr hy)) ?_ hU hR' hχ
  filter_upwards [sphere_null R] with y hy
  rcases lt_or_gt_of_ne hy with h | h
  · rw [Finset.sum_congr rfl fun j _ => by rw [glue_fderiv.1 h]]
    exact hdiv y
  · simp [glue_fderiv.2 h]

lemma stress_eq_glued (c₀ : ℝ) {R : ℝ} (hR : 0 < R) (y : Vec3) (i j : Fin 3) :
    (maxwellStress (cavityField c₀ R y) - cavityPressure c₀ R y • (1 : Mat3)) i j =
      if eucl y < R then innerN c₀ R y i j else 0 := by
  rw [cavityField_eq_inner c₀ hR, cavityPressure_eq_inner c₀ hR]
  split_ifs
  · rfl
  · simp [maxwellStress_zero]

/-! ### Scaling -/

lemma cut_prof_scale (c₀ : ℝ) {R : ℝ} (hR : 0 < R) (s : ℝ) :
    cut (R ^ 2) (prof c₀ R) s = c₀ * R ^ 2 * cut (1 ^ 2) (prof 1 1) (s / R ^ 2) := by
  have h : s < R ^ 2 ↔ s / R ^ 2 < 1 ^ 2 := by rw [one_pow, div_lt_one (by positivity)]
  unfold cut
  simp only [h]
  split_ifs
  · have h1 : firstRoot ^ 2 / R ^ 2 * s = firstRoot ^ 2 / 1 ^ 2 * (s / R ^ 2) := by ring
    simp only [prof, amp, h1]
    ring
  · ring

lemma cut_prof1_scale (c₀ : ℝ) {R : ℝ} (hR : 0 < R) (s : ℝ) :
    cut (R ^ 2) (prof1 c₀ R) s = c₀ * cut (1 ^ 2) (prof1 1 1) (s / R ^ 2) := by
  have h : s < R ^ 2 ↔ s / R ^ 2 < 1 ^ 2 := by rw [one_pow, div_lt_one (by positivity)]
  unfold cut
  simp only [h]
  split_ifs
  · have h1 : firstRoot ^ 2 / R ^ 2 * s = firstRoot ^ 2 / 1 ^ 2 * (s / R ^ 2) := by ring
    simp only [prof1, amp, h1]
    field_simp
  · ring

/-- The field of the cavity with the amplitude `c₀` and the radius `R` is a scaled copy of the one with `c₀ = R = 1`. -/
lemma cavityField_scale (c₀ : ℝ) {R : ℝ} (hR : 0 < R) (y : Vec3) :
    cavityField c₀ R y = (c₀ * R ^ 2) • cavityField 1 1 (R⁻¹ • y) := by
  have hs : (R⁻¹ • y) ⬝ᵥ (R⁻¹ • y) = y ⬝ᵥ y / R ^ 2 := by
    rw [smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul]
    field_simp
  rw [cavityField_eq c₀ hR, cavityField_eq 1 one_pos, hs, cut_prof_scale c₀ hR, cut_prof1_scale c₀ hR]
  generalize cut (1 ^ 2) (prof 1 1) (y ⬝ᵥ y / R ^ 2) = f
  generalize cut (1 ^ 2) (prof1 1 1) (y ⬝ᵥ y / R ^ 2) = f₁
  funext i
  fin_cases i <;> simp [fieldOf] <;> field_simp

end CavityField

theorem cavityVector_contDiff (c₀ : ℝ) {R : ℝ} (hR : 0 < R) : ContDiff ℝ 1 (cavityVector c₀ R) := by
  rw [CavityField.cavityVector_eq c₀ hR]
  exact ((CavityField.cutProf_contDiff c₀ hR).comp (CavityField.dot_self_contDiff.of_le (by simp))).smul
    (CavityField.rot_contDiff.of_le (by simp))

/-- The field is Lipschitz, so there is no current sheet on the sphere. -/
theorem cavityField_lipschitz (c₀ : ℝ) {R : ℝ} (hR : 0 < R) : ∃ K, LipschitzWith K (cavityField c₀ R) := by
  rw [show cavityField c₀ R = _ from funext (CavityField.cavityField_eq_inner c₀ hR)]
  exact CavityField.glue_lipschitz ((CavityField.inner_contDiff c₀ R).of_le (by simp))
    fun y hy => CavityField.inner_sphere c₀ hR hy

theorem cavityPressure_contDiff (c₀ : ℝ) {R : ℝ} (hR : 0 < R) : ContDiff ℝ 1 (cavityPressure c₀ R) := by
  rw [CavityField.cavityPressure_eq c₀ hR]
  have h := (CavityField.cutProf_contDiff c₀ hR).comp (CavityField.dot_self_contDiff.of_le (by simp))
  exact (contDiff_const.mul h).mul (by fun_prop)

theorem cavityField_outside (c₀ : ℝ) {R : ℝ} (hR : 0 < R) {y : Vec3} (hy : R ≤ eucl y) : cavityField c₀ R y = 0 := by
  rw [CavityField.cavityField_eq_inner c₀ hR, ite_eq_right (not_lt.mpr hy)]

theorem cavityPressure_outside (c₀ : ℝ) {R : ℝ} {y : Vec3} (hy : R ≤ eucl y) : cavityPressure c₀ R y = 0 :=
  ite_eq_right (not_lt.mpr hy)

/-- The pressure is lowered in the cavity. -/
theorem cavityPressure_nonpos (c₀ : ℝ) {R : ℝ} (hR : 0 < R) (y : Vec3) : cavityPressure c₀ R y ≤ 0 := by
  rw [CavityField.cavityPressure_eq c₀ hR]
  refine mul_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  unfold CavityField.cut
  split_ifs with h
  · exact CavityField.mul_prof_nonpos c₀ hR (dot_self_nonneg y) h.le
  · simp

/-- The balance of forces `∇·(T_M(δB) - δp I₃) = 0` holds in all of space, also across the sphere. -/
theorem cavity_balance (c₀ : ℝ) {R : ℝ} (hR : 0 < R) (φ : Vec3 → Vec3) (hφ : ContDiff ℝ 1 φ) :
    ∫ y, frob (maxwellStress (cavityField c₀ R y) - cavityPressure c₀ R y • (1 : Mat3)) (fun i j => pd φ y i j) = 0 := by
  have h : ∀ i, _ := fun i => CavityField.glued_by_parts (R := R) (P := fun j y => CavityField.innerN c₀ R y i j)
    (fun j => (CavityField.innerN_contDiff c₀ R i j).of_le (by simp))
    (fun j y hy => by simp [CavityField.innerN, CavityField.inner_sphere c₀ hR hy, CavityField.innerP_sphere c₀ hR hy,
      CavityField.maxwellStress_zero])
    (fun y => CavityField.divMat_innerN c₀ hR y i) isOpen_univ (subset_univ _) (contDiff_pi.mp hφ i).contDiffOn
  have hpd : ∀ y i j, pd φ y i j = fderiv ℝ (fun y => φ y i) y (Pi.single j 1) := by
    intro y i j
    have h1 := hasFDerivAt_pi'.mp (hφ.differentiable one_ne_zero y).hasFDerivAt i
    rw [h1.fderiv]
    rfl
  simp only [frob, CavityField.stress_eq_glued c₀ hR, hpd]
  rw [integral_finsetSum _ fun i _ => (h i).1]
  exact Finset.sum_eq_zero fun i _ => (h i).2

/-- `∇·δB = 0` in all of space, in the weak sense, for test functions without compact support. -/
theorem cavity_divFree (c₀ : ℝ) {R : ℝ} (hR : 0 < R) (χ : Vec3 → ℝ) (U : Set Vec3) (hU : IsOpen U)
    (hR' : {y | eucl y ≤ R} ⊆ U) (hχ : ContDiffOn ℝ 1 χ U) :
    ∫ y, ∑ j, cavityField c₀ R y j * fderiv ℝ χ y (Pi.single j 1) = 0 := by
  have h := CavityField.glued_by_parts (R := R) (P := fun j y => CavityField.inner c₀ R y j)
    (fun j => (contDiff_pi.mp (CavityField.inner_contDiff c₀ R) j).of_le (by simp))
    (fun j y hy => by simp [CavityField.inner_sphere c₀ hR hy])
    (fun y => by
      have h1 := CavityField.div_inner c₀ R y
      have h2 := hasFDerivAt_pi'.mp (CavityField.inner_pd c₀ R y).1.hasFDerivAt
      simp only [div, pd] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(h2 j).fderiv]
      rfl) hU hR' hχ
  rw [← h.2]
  refine integral_congr_ae (Eventually.of_forall fun y => Finset.sum_congr rfl fun j _ => ?_)
  rw [CavityField.cavityField_eq_inner c₀ hR]
  split_ifs <;> rfl

theorem cavityField_continuous (c₀ : ℝ) {R : ℝ} (hR : 0 < R) : Continuous (cavityField c₀ R) :=
  (cavityField_lipschitz c₀ hR).choose_spec.continuous

theorem cavityField_hasCompactSupport (c₀ : ℝ) {R : ℝ} (hR : 0 < R) : HasCompactSupport (cavityField c₀ R) :=
  CavityField.compactSupport_of_outside fun _ hy => cavityField_outside c₀ hR hy

theorem cavityPressure_integrable (c₀ : ℝ) {R : ℝ} (hR : 0 < R) : Integrable (cavityPressure c₀ R) :=
  (cavityPressure_contDiff c₀ hR).continuous.integrable_of_hasCompactSupport
    (CavityField.compactSupport_of_outside fun _ hy => cavityPressure_outside c₀ hy)

namespace CavityField

lemma sq_continuous (c₀ : ℝ) {R : ℝ} (hR : 0 < R) : Continuous fun y => cavityField c₀ R y ⬝ᵥ cavityField c₀ R y :=
  dot_self_contDiff.continuous.comp (cavityField_continuous c₀ hR)

lemma sq_compactSupport (c₀ : ℝ) {R : ℝ} (hR : 0 < R) :
    HasCompactSupport fun y => cavityField c₀ R y ⬝ᵥ cavityField c₀ R y :=
  compactSupport_of_outside (R := R) fun y hy => by simp [cavityField_outside c₀ hR hy]

end CavityField

theorem cavityField_sq_integrable (c₀ : ℝ) {R : ℝ} (hR : 0 < R) :
    Integrable fun y => cavityField c₀ R y ⬝ᵥ cavityField c₀ R y :=
  (CavityField.sq_continuous c₀ hR).integrable_of_hasCompactSupport (CavityField.sq_compactSupport c₀ hR)

/-- Scaling: the energy is a fixed positive number times `c₀² R⁷`. -/
theorem cavity_energy : ∃ κ > 0, ∀ c₀ R : ℝ, 0 < R → energy volume (cavityField c₀ R) = κ * c₀ ^ 2 * R ^ 7 := by
  refine ⟨energy volume (cavityField 1 1), ?_, fun c₀ R hR => ?_⟩
  · have h0 : cavityField 1 1 0 ⬝ᵥ cavityField 1 1 0 ≠ 0 := by
      intro h
      have h1 := congrFun (dotProduct_self_eq_zero.mp h) 2
      rw [CavityField.cavityField_eq 1 one_pos] at h1
      simp [CavityField.fieldOf, CavityField.cut, CavityField.prof_zero_ne] at h1
    exact mul_pos (by positivity) ((CavityField.sq_continuous 1 one_pos).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (CavityField.sq_compactSupport 1 one_pos) (fun y => dot_self_nonneg _) h0)
  · have h : ∀ y, cavityField c₀ R y ⬝ᵥ cavityField c₀ R y =
        (c₀ * R ^ 2) ^ 2 * (fun x => cavityField 1 1 x ⬝ᵥ cavityField 1 1 x) (R⁻¹ • y) := by
      intro y
      rw [CavityField.cavityField_scale c₀ hR, smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul]
      ring
    unfold energy
    simp only [h]
    have h2 := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Vec3)
      (fun x => cavityField 1 1 x ⬝ᵥ cavityField 1 1 x) hR.le
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul] at h2
    rw [integral_const_mul, h2]
    ring

/-- The virial identity `E_cav = -3 ∫ δp`. -/
theorem cavity_virial (c₀ : ℝ) {R : ℝ} (hR : 0 < R) :
    energy volume (cavityField c₀ R) = -3 * ∫ y, cavityPressure c₀ R y := by
  have h := cavity_balance c₀ hR id contDiff_id
  have hpd : ∀ (y : Vec3) (i j : Fin 3), pd id y i j = (1 : Mat3) i j := by
    intro y i j
    simp [pd, Matrix.one_apply, Pi.single_apply]
  have htr : ∀ y, frob (maxwellStress (cavityField c₀ R y) - cavityPressure c₀ R y • (1 : Mat3)) (fun i j => pd id y i j) =
      -(1 / (8 * π)) * (cavityField c₀ R y ⬝ᵥ cavityField c₀ R y) + -3 * cavityPressure c₀ R y := by
    intro y
    simp only [frob, hpd, Matrix.sub_apply, maxwellStress_apply, Matrix.smul_apply, dotProduct, Fin.sum_univ_three]
    simp
    field_simp
    ring
  simp only [htr] at h
  rw [integral_add ((cavityField_sq_integrable c₀ hR).const_mul _) ((cavityPressure_integrable c₀ hR).const_mul _),
    integral_const_mul, integral_const_mul] at h
  unfold energy
  linarith

end SolarMHSVirial

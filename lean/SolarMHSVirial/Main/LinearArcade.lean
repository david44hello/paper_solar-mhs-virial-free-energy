-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Real.Pi.Bounds

public section

/-!
# Theorem 2A (3): the scaling for linear force-free arcades
-/

namespace SolarMHSVirial

open Matrix Real MeasureTheory Set Filter Topology

namespace LinearArcade

/-! ### The equations -/

/-- Derivative of `e^{-l z} (a cos kx + b sin kx)`. -/
theorem mode_hasFDerivAt (l k a b : ℝ) (x : Vec3) :
    HasFDerivAt (fun r : Vec3 => rexp (-(l * r 2)) * (a * cos (k * r 0) + b * sin (k * r 0)))
      ((rexp (-(l * x 2)) * (k * (b * cos (k * x 0) - a * sin (k * x 0)))) •
          (ContinuousLinearMap.proj 0 : Vec3 →L[ℝ] ℝ) +
        (-l * (rexp (-(l * x 2)) * (a * cos (k * x 0) + b * sin (k * x 0)))) •
          (ContinuousLinearMap.proj 2 : Vec3 →L[ℝ] ℝ)) x := by
  have h0 : HasFDerivAt (fun r : Vec3 => r 0) (ContinuousLinearMap.proj 0 : Vec3 →L[ℝ] ℝ) x := hasFDerivAt_apply 0 x
  have h2 : HasFDerivAt (fun r : Vec3 => r 2) (ContinuousLinearMap.proj 2 : Vec3 →L[ℝ] ℝ) x := hasFDerivAt_apply 2 x
  have h := ((h2.const_mul l).neg.exp).mul (((h0.const_mul k).cos.const_mul a).add ((h0.const_mul k).sin.const_mul b))
  refine h.congr_fderiv ?_
  ext v
  simp
  ring

/-- Partial derivatives of a field whose components are modes `e^{-l z} (a_i cos kx + b_i sin kx)`. -/
theorem pd_mode (l k : ℝ) (a b : Fin 3 → ℝ) {F : Vec3 → Vec3}
    (hF : ∀ r i, F r i = rexp (-(l * r 2)) * (a i * cos (k * r 0) + b i * sin (k * r 0))) (x : Vec3) (i j : Fin 3) :
    pd F x i j = rexp (-(l * x 2)) * (k * (b i * cos (k * x 0) - a i * sin (k * x 0))) * (Pi.single j 1 : Vec3) 0 +
      -l * (rexp (-(l * x 2)) * (a i * cos (k * x 0) + b i * sin (k * x 0))) * (Pi.single j 1 : Vec3) 2 := by
  have h : HasFDerivAt F (ContinuousLinearMap.pi fun i =>
      (rexp (-(l * x 2)) * (k * (b i * cos (k * x 0) - a i * sin (k * x 0)))) •
          (ContinuousLinearMap.proj 0 : Vec3 →L[ℝ] ℝ) +
        (-l * (rexp (-(l * x 2)) * (a i * cos (k * x 0) + b i * sin (k * x 0)))) •
          (ContinuousLinearMap.proj 2 : Vec3 →L[ℝ] ℝ)) x := by
    refine hasFDerivAt_pi.2 fun i => ?_
    have := mode_hasFDerivAt l k (a i) (b i) x
    simpa only [hF] using this
  rw [pd, h.fderiv]
  simp

theorem extrude_apply (k α : ℝ) (r : Vec3) (i : Fin 3) :
    extrude (linearArcade k α) r i = rexp (-(√(k ^ 2 - α ^ 2) * r 2)) *
      ((![-(√(k ^ 2 - α ^ 2) / k), -(α / k), 0] : Fin 3 → ℝ) i * cos (k * r 0) +
        (![0, 0, 1] : Fin 3 → ℝ) i * sin (k * r 0)) := by
  fin_cases i <;> simp [extrude, linearArcade]

/-- `∇ × B = α B` and `∇·B = 0`. -/
theorem curl_div {k α : ℝ} (hk : 0 < k) (hα : |α| < k) (r : Vec3) :
    curl (extrude (linearArcade k α)) r = α • extrude (linearArcade k α) r ∧
      div (extrude (linearArcade k α)) r = 0 := by
  have hpos : 0 ≤ k ^ 2 - α ^ 2 := by nlinarith [sq_lt_sq' (abs_lt.1 hα).1 (abs_lt.1 hα).2]
  have hs := Real.sq_sqrt hpos
  have hpd := pd_mode (√(k ^ 2 - α ^ 2)) k _ _ (extrude_apply k α) r
  constructor
  · ext i
    rw [Pi.smul_apply, extrude_apply, smul_eq_mul]
    fin_cases i
    · simp [curl, hpd]
      field_simp
    · simp [curl, hpd]
      field_simp
      rw [hs]
      ring
    · simp [curl, hpd]
      field_simp
  · simp [div, Fin.sum_univ_three, hpd]
    field_simp
    ring

/-! ### The energies -/

theorem integral_mode {k : ℝ} (hk : 0 < k) (a b : ℝ) :
    ∫ x in Icc 0 (2 * π / k), (a * cos (k * x) ^ 2 + b * sin (k * x) ^ 2) = (a + b) * (π / k) := by
  have hT : 0 ≤ 2 * π / k := by positivity
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => cos x ^ 2) hk.ne',
    intervalIntegral.integral_comp_mul_left (fun x => sin x ^ 2) hk.ne', integral_cos_sq, integral_sin_sq]
  have h : k * (2 * π / k) = 2 * π := by field_simp
  rw [h]
  simp
  field_simp

theorem integrableOn_decay {c : ℝ} (hc : 0 < c) : IntegrableOn (fun z => rexp (-(c * z))) (Ioi 0) := by
  simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.2 hc) 0

theorem integral_decay {c : ℝ} (hc : 0 < c) : ∫ z in Ioi 0, rexp (-(c * z)) = 1 / c := by
  have h := integral_exp_mul_Ioi (neg_lt_zero.2 hc) 0
  simp only [neg_mul] at h
  rw [h]
  simp

/-- The integral of `(a cos² kx + b sin² kx) e^{-cz}` over one period. -/
theorem strip {k c : ℝ} (hk : 0 < k) (hc : 0 < c) (a b : ℝ) :
    IntegrableOn (fun q : ℝ × ℝ => (a * cos (k * q.1) ^ 2 + b * sin (k * q.1) ^ 2) * rexp (-(c * q.2)))
        (Icc 0 (2 * π / k) ×ˢ Ioi 0) ∧
      ∫ q in Icc 0 (2 * π / k) ×ˢ Ioi 0, (a * cos (k * q.1) ^ 2 + b * sin (k * q.1) ^ 2) * rexp (-(c * q.2)) =
        (a + b) * (π / k) * (1 / c) := by
  constructor
  · have h1 : IntegrableOn (fun x => a * cos (k * x) ^ 2 + b * sin (k * x) ^ 2) (Icc 0 (2 * π / k)) :=
      Continuous.integrableOn_Icc (by fun_prop)
    have h := Integrable.mul_prod h1 (integrableOn_decay hc)
    rwa [Measure.prod_restrict] at h
  · rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun x => a * cos (k * x) ^ 2 + b * sin (k * x) ^ 2)
      (fun z => rexp (-(c * z))), integral_mode hk, integral_decay hc]

theorem sqrt_zero_mode {k : ℝ} (hk : 0 < k) : √(k ^ 2 - 0 ^ 2) = k := by
  rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hk.le]

/-- Energy of the potential field per period. -/
theorem energy_potential {k : ℝ} (hk : 0 < k) : periodEnergy k (linearArcade k 0) = 1 / (8 * k ^ 2) := by
  have h : ∀ q : ℝ × ℝ, linearArcade k 0 q ⬝ᵥ linearArcade k 0 q =
      (1 * cos (k * q.1) ^ 2 + 1 * sin (k * q.1) ^ 2) * rexp (-((k + k) * q.2)) := by
    intro q
    have he : rexp (-((k + k) * q.2)) = rexp (-(k * q.2)) * rexp (-(k * q.2)) := by
      rw [← Real.exp_add]; ring_nf
    simp only [linearArcade, sqrt_zero_mode hk, he, dotProduct, Fin.sum_univ_three]
    simp
    field_simp
    exact cos_sq_add_sin_sq _
  rw [periodEnergy, energy]
  simp only [h]
  rw [(strip hk (add_pos hk hk) 1 1).2]
  field_simp

/-- Energy of the difference to the potential field per period. -/
theorem energy_free {k α : ℝ} (hk : 0 < k) (hα : |α| < k) :
    periodEnergy k (fun q => linearArcade k α q - linearArcade k 0 q) =
      (k / √(k ^ 2 - α ^ 2) - 1) * (1 / (8 * k ^ 2)) := by
  have hpos : 0 < k ^ 2 - α ^ 2 := by nlinarith [sq_lt_sq' (abs_lt.1 hα).1 (abs_lt.1 hα).2]
  have hs := Real.sq_sqrt hpos.le
  have hl := Real.sqrt_pos.2 hpos
  set l := √(k ^ 2 - α ^ 2) with hldef
  have h : ∀ q : ℝ × ℝ, (linearArcade k α q - linearArcade k 0 q) ⬝ᵥ (linearArcade k α q - linearArcade k 0 q) =
      (1 * cos (k * q.1) ^ 2 + 1 * sin (k * q.1) ^ 2) * rexp (-((l + l) * q.2)) +
        (1 * cos (k * q.1) ^ 2 + 1 * sin (k * q.1) ^ 2) * rexp (-((k + k) * q.2)) +
        ((-2 * (l / k)) * cos (k * q.1) ^ 2 + (-2) * sin (k * q.1) ^ 2) * rexp (-((l + k) * q.2)) := by
    intro q
    have he : ∀ c d : ℝ, rexp (-((c + d) * q.2)) = rexp (-(c * q.2)) * rexp (-(d * q.2)) := by
      intro c d
      rw [← Real.exp_add]; ring_nf
    have hα2 : α ^ 2 = k ^ 2 - l ^ 2 := by linarith
    simp only [linearArcade, sqrt_zero_mode hk, ← hldef, he, dotProduct, Fin.sum_univ_three]
    simp
    field_simp
    ring_nf
    simp only [sin_sq, hα2]
    ring
  have h1 := strip hk (add_pos hl hl) 1 1
  have h2 := strip hk (add_pos hk hk) 1 1
  have h3 := strip hk (add_pos hl hk) (-2 * (l / k)) (-2)
  rw [periodEnergy, energy]
  simp only [h]
  have h12 : IntegrableOn (fun q : ℝ × ℝ => (1 * cos (k * q.1) ^ 2 + 1 * sin (k * q.1) ^ 2) * rexp (-((l + l) * q.2)) +
      (1 * cos (k * q.1) ^ 2 + 1 * sin (k * q.1) ^ 2) * rexp (-((k + k) * q.2))) (Icc 0 (2 * π / k) ×ˢ Ioi 0) :=
    h1.1.add h2.1
  rw [integral_add h12 h3.1, integral_add h1.1 h2.1, h1.2, h2.2, h3.2]
  field_simp
  ring

/-! ### The shear distance -/

theorem reflect {f : ℝ → ℝ} (hf : Continuous f) (c d : ℝ) :
    ∫ x in (c - d)..(c + d), f x = ∫ t in (0 : ℝ)..d, (f (c + t) + f (c - t)) := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_comp_add_left f c, intervalIntegral.integral_comp_sub_left f c, add_zero, sub_zero,
    add_comm (∫ x in c..c + d, f x),
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]

/-- The four reflections at the zeros of `sin 2kx`. -/
theorem fold {k : ℝ} (hk : 0 < k) {v : ℝ → ℝ} (hv : Continuous v) (hper : ∀ x, v (x + 2 * π / k) = v x) :
    ∫ x in (0 : ℝ)..2 * π / k, sin (2 * k * x) * v x =
      ∫ t in (0 : ℝ)..π / (4 * k), sin (2 * k * t) *
        ((v (0 + t) - v (0 - t)) - (v (π / (2 * k) + t) - v (π / (2 * k) - t)) +
          (v (π / k + t) - v (π / k - t)) - (v (3 * π / (2 * k) + t) - v (3 * π / (2 * k) - t))) := by
  set d := π / (4 * k) with hd
  let f : ℝ → ℝ := fun x => sin (2 * k * x) * v x
  have hf : Continuous f := by fun_prop
  have hp : Function.Periodic f (2 * π / k) := by
    intro x
    have h1 : 2 * k * (x + 2 * π / k) = 2 * k * x + 2 * π + 2 * π := by field_simp; ring
    simp only [f, hper, h1, sin_add_two_pi]
  have h0 : ∫ x in (0 : ℝ)..2 * π / k, f x = ∫ x in (-d)..(-d + 2 * π / k), f x := by
    have := hp.intervalIntegral_add_eq 0 (-d)
    rwa [zero_add] at this
  have hi : ∀ a b, IntervalIntegrable f volume a b := fun a b => hf.intervalIntegrable a b
  have e1 : (0 : ℝ) - d = -d := by ring
  have e2 : π / (2 * k) - d = 0 + d := by rw [hd]; field_simp; ring
  have e3 : π / k - d = π / (2 * k) + d := by rw [hd]; field_simp; ring
  have e4 : 3 * π / (2 * k) - d = π / k + d := by rw [hd]; field_simp; ring
  have e5 : -d + 2 * π / k = 3 * π / (2 * k) + d := by rw [hd]; field_simp; ring
  have r1 := reflect hf 0 d
  have r2 := reflect hf (π / (2 * k)) d
  have r3 := reflect hf (π / k) d
  have r4 := reflect hf (3 * π / (2 * k)) d
  rw [e1] at r1
  rw [e2] at r2
  rw [e3] at r3
  rw [e4] at r4
  change ∫ x in (0 : ℝ)..2 * π / k, f x = _
  rw [h0, e5, ← intervalIntegral.integral_add_adjacent_intervals (hi _ (π / k + d)) (hi _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi _ (π / (2 * k) + d)) (hi _ (π / k + d)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi _ (0 + d)) (hi _ (π / (2 * k) + d)), r1, r2, r3, r4,
    ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have a1 : sin (2 * k * (0 + t)) = sin (2 * k * t) := by rw [zero_add]
  have a2 : sin (2 * k * (0 - t)) = -sin (2 * k * t) := by rw [← sin_neg]; ring_nf
  have b1 : sin (2 * k * (π / (2 * k) + t)) = -sin (2 * k * t) := by
    rw [← sin_add_pi]; congr 1; field_simp; ring
  have b2 : sin (2 * k * (π / (2 * k) - t)) = sin (2 * k * t) := by
    rw [← sin_pi_sub]; congr 1; field_simp; ring
  have c1 : sin (2 * k * (π / k + t)) = sin (2 * k * t) := by
    rw [← sin_add_two_pi (2 * k * t)]; congr 1; field_simp; ring
  have c2 : sin (2 * k * (π / k - t)) = -sin (2 * k * t) := by
    rw [← sin_two_pi_sub]; congr 1; field_simp
  have d1 : sin (2 * k * (3 * π / (2 * k) + t)) = -sin (2 * k * t) := by
    rw [← sin_add_pi, ← sin_add_two_pi (2 * k * t + π)]; congr 1; field_simp; ring
  have d2 : sin (2 * k * (3 * π / (2 * k) - t)) = sin (2 * k * t) := by
    rw [← sin_pi_sub, ← sin_add_two_pi]; congr 1; field_simp; ring
  simp only [f, a1, a2, b1, b2, c1, c2, d1, d2]
  ring

theorem integral_quarter {k : ℝ} (hk : 0 < k) :
    ∫ t in (0 : ℝ)..π / (4 * k), sin (2 * k * t) * (8 * t) = 2 / k ^ 2 := by
  have h : ∀ t ∈ uIcc 0 (π / (4 * k)), HasDerivAt
      (fun t => 2 / k ^ 2 * sin (2 * k * t) - 4 / k * (t * cos (2 * k * t))) (sin (2 * k * t) * (8 * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => 2 * k * t) (2 * k) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * k)
    have := (h1.sin.const_mul (2 / k ^ 2)).sub (((hasDerivAt_id t).mul h1.cos).const_mul (4 / k))
    refine this.congr_deriv ?_
    simp
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have e : 2 * k * (π / (4 * k)) = π / 2 := by field_simp; ring
  rw [e]
  simp

/-- The bound for all functions with the Lipschitz constant `1`. -/
theorem abs_integral_le {k : ℝ} (hk : 0 < k) {v : ℝ → ℝ} (hv : LipschitzWith 1 v)
    (hper : ∀ x, v (x + 2 * π / k) = v x) : |∫ x in (0 : ℝ)..2 * π / k, sin (2 * k * x) * v x| ≤ 2 / k ^ 2 := by
  have hd : 0 ≤ π / (4 * k) := by positivity
  have hL : ∀ c t : ℝ, 0 ≤ t → |v (c + t) - v (c - t)| ≤ 2 * t := by
    intro c t ht
    have := hv.dist_le_mul (c + t) (c - t)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at this
    have e : c + t - (c - t) = 2 * t := by ring
    rwa [e, abs_of_nonneg (by positivity : 0 ≤ 2 * t)] at this
  rw [fold hk hv.continuous hper, ← integral_quarter hk, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hd (ae_of_all _ fun t ht => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have ht0 := ht.1.le
  have hs : 0 ≤ sin (2 * k * t) := by
    refine sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    calc 2 * k * t ≤ 2 * k * (π / (4 * k)) := by gcongr; exact ht.2
      _ = π / 2 := by field_simp; ring
      _ ≤ π := by linarith [pi_pos]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs]
  refine mul_le_mul_of_nonneg_left ?_ hs
  have h1 := abs_le.1 (hL 0 t ht0)
  have h2 := abs_le.1 (hL (π / (2 * k)) t ht0)
  have h3 := abs_le.1 (hL (π / k) t ht0)
  have h4 := abs_le.1 (hL (3 * π / (2 * k)) t ht0)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- The triangle wave with the period `π/k`: the distance of `x` to the points where `sin 2kx = -1`. -/
noncomputable def wave (k x : ℝ) : ℝ := ‖((x + π / (4 * k) : ℝ) : AddCircle (π / k))‖

theorem wave_lipschitz (k : ℝ) : LipschitzWith 1 (wave k) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, wave, wave]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← AddCircle.coe_sub, ← Real.norm_eq_abs]
  refine (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (π / k))).trans (le_of_eq ?_)
  congr 1
  ring

theorem wave_periodic (k x : ℝ) : wave k (x + π / k) = wave k x := by
  rw [wave, wave, add_right_comm, AddCircle.coe_add_period]

theorem wave_eq {k : ℝ} (hk : 0 < k) {x : ℝ} (hx : |x + π / (4 * k)| ≤ π / (2 * k)) :
    wave k x = |x + π / (4 * k)| := by
  have hp : 0 < π / k := by positivity
  rw [wave, AddCircle.norm_coe_eq_abs_iff _ hp.ne', abs_of_pos hp]
  refine hx.trans (le_of_eq ?_)
  field_simp

/-- The bound is attained by the triangle wave. -/
theorem integral_wave {k : ℝ} (hk : 0 < k) :
    ∫ x in (0 : ℝ)..2 * π / k, sin (2 * k * x) * wave k x = 2 / k ^ 2 := by
  have hper : ∀ x, wave k (x + 2 * π / k) = wave k x := by
    intro x
    have e : x + 2 * π / k = x + π / k + π / k := by ring
    rw [e, wave_periodic, wave_periodic]
  rw [fold hk (wave_lipschitz k).continuous hper, ← integral_quarter hk]
  refine intervalIntegral.integral_congr fun t ht => ?_
  have hd : 0 < π / (4 * k) := by positivity
  rw [uIcc_of_le hd.le] at ht
  obtain ⟨ht0, ht1⟩ := ht
  have hh : π / (2 * k) = 2 * (π / (4 * k)) := by field_simp; ring
  have hq : π / k = 4 * (π / (4 * k)) := by field_simp
  have hr : 3 * π / (2 * k) = 6 * (π / (4 * k)) := by field_simp; ring
  have hP := wave_periodic k
  have w1 : wave k t = t + π / (4 * k) := by
    rw [wave_eq hk, abs_of_nonneg (by linarith)]
    rw [abs_of_nonneg (by linarith)]; linarith
  have w2 : wave k (-t) = π / (4 * k) - t := by
    rw [wave_eq hk, abs_of_nonneg (by linarith)]
    · ring
    · rw [abs_of_nonneg (by linarith)]; linarith
  have w3 : wave k (-(2 * (π / (4 * k))) + t) = π / (4 * k) - t := by
    rw [wave_eq hk, abs_of_nonpos (by linarith)]
    · ring
    · rw [abs_of_nonpos (by linarith)]; linarith
  have w4 : wave k (-(2 * (π / (4 * k))) - t) = π / (4 * k) + t := by
    rw [wave_eq hk, abs_of_nonpos (by linarith)]
    · ring
    · rw [abs_of_nonpos (by linarith)]; linarith
  have u1 : wave k (0 + t) = t + π / (4 * k) := by rw [zero_add, w1]
  have u2 : wave k (0 - t) = π / (4 * k) - t := by rw [zero_sub, w2]
  have u3 : wave k (π / (2 * k) + t) = π / (4 * k) - t := by
    rw [← w3, ← hP (-(2 * (π / (4 * k))) + t)]; congr 1; linarith
  have u4 : wave k (π / (2 * k) - t) = π / (4 * k) + t := by
    rw [← w4, ← hP (-(2 * (π / (4 * k))) - t)]; congr 1; linarith
  have u5 : wave k (π / k + t) = t + π / (4 * k) := by rw [add_comm, hP, w1]
  have u6 : wave k (π / k - t) = π / (4 * k) - t := by
    rw [← w2, ← hP (-t)]; congr 1; ring
  have u7 : wave k (3 * π / (2 * k) + t) = π / (4 * k) - t := by
    rw [← u3, ← hP (π / (2 * k) + t)]; congr 1; linarith
  have u8 : wave k (3 * π / (2 * k) - t) = π / (4 * k) + t := by
    rw [← u4, ← hP (π / (2 * k) - t)]; congr 1; linarith
  simp only [u1, u2, u3, u4, u5, u6, u7, u8]
  ring

theorem shear_integral (k α : ℝ) (v : ℝ → ℝ) :
    1 / (4 * π) * ∫ x in (0 : ℝ)..2 * π / k, linearArcade k α (x, 0) 1 * linearArcade k α (x, 0) 2 * v x =
      -(α / (8 * π * k)) * ∫ x in (0 : ℝ)..2 * π / k, sin (2 * k * x) * v x := by
  have h : ∀ x, linearArcade k α (x, 0) 1 * linearArcade k α (x, 0) 2 * v x =
      -(α / (2 * k)) * (sin (2 * k * x) * v x) := by
    intro x
    have e : sin (2 * k * x) = 2 * sin (k * x) * cos (k * x) := by rw [← sin_two_mul]; ring_nf
    simp [linearArcade, e]
    ring
  simp only [h]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- The shear distance of one period. -/
theorem shear_eq {k : ℝ} (hk : 0 < k) (α : ℝ) : periodShear k α = |α| / (4 * π * k ^ 3) := by
  have hpi := pi_pos
  have hval : |α| / (4 * π * k ^ 3) = |α| / (8 * π * k) * (2 / k ^ 2) := by field_simp; ring
  have hper : ∀ x, wave k (x + 2 * π / k) = wave k x := by
    intro x
    have e : x + 2 * π / k = x + π / k + π / k := by ring
    rw [e, wave_periodic, wave_periodic]
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · rcases le_total 0 α with h | h
    · refine ⟨fun x => -wave k x, (wave_lipschitz k).neg, fun x => congrArg Neg.neg (hper x), ?_⟩
      rw [shear_integral]
      simp only [mul_neg, intervalIntegral.integral_neg, integral_wave hk]
      rw [hval, abs_of_nonneg h]
      ring
    · refine ⟨wave k, wave_lipschitz k, hper, ?_⟩
      rw [shear_integral, integral_wave hk, hval, abs_of_nonpos h]
      ring
  · rintro e ⟨v, hv, hvp, rfl⟩
    rw [shear_integral, hval]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * π * k)]
    exact mul_le_mul_of_nonneg_left (abs_integral_le hk hv hvp) (by positivity)

/-! ### The order of the free energy -/

/-- `a/2 ≤ (1 - a)^{-1/2} - 1 ≤ a` for `a = α²/k² ≤ 1/2`. -/
theorem factor_bounds {k α : ℝ} (hk : 0 < k) (h : α ^ 2 ≤ k ^ 2 / 2) :
    α ^ 2 / (2 * k ^ 2) ≤ k / √(k ^ 2 - α ^ 2) - 1 ∧ k / √(k ^ 2 - α ^ 2) - 1 ≤ α ^ 2 / k ^ 2 := by
  have hk2 : 0 < k ^ 2 := by positivity
  have hpos : 0 < k ^ 2 - α ^ 2 := by linarith
  have hs := Real.sq_sqrt hpos.le
  have hl := Real.sqrt_pos.2 hpos
  set l := √(k ^ 2 - α ^ 2)
  have ha : 0 ≤ α ^ 2 := sq_nonneg α
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hl]
    refine le_of_sq_le_sq ?_ hk.le
    rw [mul_pow, hs]
    have e : (α ^ 2 / (2 * k ^ 2) + 1) ^ 2 * (k ^ 2 - α ^ 2) =
        k ^ 2 - (3 * (α ^ 2) ^ 2 * k ^ 2 + (α ^ 2) ^ 3) / (4 * (k ^ 2) ^ 2) := by
      field_simp
      ring
    rw [e]
    have : 0 ≤ (3 * (α ^ 2) ^ 2 * k ^ 2 + (α ^ 2) ^ 3) / (4 * (k ^ 2) ^ 2) := by positivity
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hl]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hs]
    have e : (α ^ 2 / k ^ 2 + 1) ^ 2 * (k ^ 2 - α ^ 2) =
        k ^ 2 + α ^ 2 * ((k ^ 2) ^ 2 - α ^ 2 * k ^ 2 - (α ^ 2) ^ 2) / (k ^ 2) ^ 2 := by
      field_simp
      ring
    rw [e]
    have h1 : 0 ≤ (k ^ 2) ^ 2 - α ^ 2 * k ^ 2 - (α ^ 2) ^ 2 := by nlinarith
    have : 0 ≤ α ^ 2 * ((k ^ 2) ^ 2 - α ^ 2 * k ^ 2 - (α ^ 2) ^ 2) / (k ^ 2) ^ 2 := by positivity
    linarith

end LinearArcade

/-- **Theorem 2A (3)**, the scaling. The arcade `linearArcade k α` with `|α| < k` satisfies `∇ × B = α B` and `∇·B = 0`, and `linearArcade k 0`
is the potential field with the same vertical component on the photosphere. Per period `2π/k`, with `E_pot = 1/(8k²)`: the free
energy is `(k/√(k² - α²) - 1) E_pot`, the shear distance is `|α|/(4π k³) ≤ 2 E_pot`, and the bound (9) is `(α²/(π² k²)) E_pot`. For
`α² ≤ k²/2` the free energy lies between `(α²/(2k²)) E_pot` and `(α²/k²) E_pot`. So both are of the order `(α²/k²) E_pot`. -/
theorem linearArcade_scaling {k α : ℝ} (hk : 0 < k) (hα : |α| < k) :
    let E := periodEnergy k (linearArcade k 0)
    let F := periodEnergy k fun q => linearArcade k α q - linearArcade k 0 q
    (∀ r, curl (extrude (linearArcade k α)) r = α • extrude (linearArcade k α) r ∧ div (extrude (linearArcade k α)) r = 0) ∧
      (∀ x, linearArcade k α (x, 0) 2 = linearArcade k 0 (x, 0) 2) ∧ E = 1 / (8 * k ^ 2) ∧
      F = (k / √(k ^ 2 - α ^ 2) - 1) * E ∧ periodShear k α = |α| / (4 * π * k ^ 3) ∧ periodShear k α ≤ 2 * E ∧
      arcadeLB (periodShear k α) E = α ^ 2 / (π ^ 2 * k ^ 2) * E ∧
      (α ^ 2 ≤ k ^ 2 / 2 → α ^ 2 / (2 * k ^ 2) * E ≤ F ∧ F ≤ α ^ 2 / k ^ 2 * E) := by
  intro E F
  have hpi := pi_pos
  have hE : E = 1 / (8 * k ^ 2) := LinearArcade.energy_potential hk
  have hF : F = (k / √(k ^ 2 - α ^ 2) - 1) * E := by rw [hE]; exact LinearArcade.energy_free hk hα
  have hE0 : 0 < E := by rw [hE]; positivity
  have hS := LinearArcade.shear_eq hk α
  have hle : periodShear k α ≤ 2 * E := by
    rw [hS, hE, div_le_iff₀ (by positivity)]
    have e : 2 * (1 / (8 * k ^ 2)) * (4 * π * k ^ 3) = π * k := by field_simp; ring
    rw [e]
    nlinarith [pi_gt_three]
  refine ⟨LinearArcade.curl_div hk hα, fun x => ?_, hE, hF, hS, hle, ?_, fun h => ?_⟩
  · simp [linearArcade]
  · rw [arcadeLB, ite_eq_left hle, hS, hE, div_pow, sq_abs]
    field_simp
    ring
  · rw [hF]
    have hb := LinearArcade.factor_bounds hk h
    exact ⟨mul_le_mul_of_nonneg_right hb.1 hE0.le, mul_le_mul_of_nonneg_right hb.2 hE0.le⟩

end SolarMHSVirial

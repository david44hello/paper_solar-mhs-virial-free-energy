-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Proofs.Auxiliary
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The tail of the length of a standard Gaussian vector
-/

@[expose] public section
noncomputable section

namespace SolarMHSVirial
open MeasureTheory Matrix Real Filter Topology

open ProbabilityTheory

namespace GaussianGuard

/-- The exponential moment of a squared standard normal variable. -/
theorem squareMoment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℝ} (hG : Measurable G) (hgauss : P.map G = gaussianReal 0 1)
    {t : ℝ} (ht : t < 1 / 2) :
    mgf (fun ω => G ω ^ 2) P t = Real.sqrt (1 / (1 - 2 * t)) := by
  have hmap := integral_map hG.aemeasurable
    (show AEStronglyMeasurable (fun x : ℝ => Real.exp (t * x ^ 2)) (P.map G) from
      (by fun_prop : Continuous (fun x : ℝ => Real.exp (t * x ^ 2))).aestronglyMeasurable)
  rw [hgauss, integral_gaussianReal_eq_integral_smul one_ne_zero] at hmap
  have hd (x : ℝ) : gaussianPDFReal 0 1 x • Real.exp (t * x ^ 2) =
      (Real.sqrt (2 * π))⁻¹ * Real.exp (-(1 / 2 - t) * x ^ 2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul,
      mul_assoc, ← Real.exp_add]
    congr 2
    ring
  unfold mgf
  rw [← hmap]
  simp_rw [hd]
  rw [integral_const_mul, integral_gaussian, inv_mul_eq_div,
    ← Real.sqrt_div (by positivity)]
  congr 1
  have ht' : 0 < 1 / 2 - t := by linarith
  have ht'' : 0 < 1 - 2 * t := by linarith
  have := Real.pi_pos
  field_simp

/-- The independence of the original coordinates passes to their squares. -/
theorem sumMoment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℕ} {G : Fin r → Ω → ℝ}
    (hG : ∀ i, Measurable (G i)) (hind : iIndepFun G P)
    (hgauss : ∀ i, P.map (G i) = gaussianReal 0 1) {t : ℝ} (ht : t < 1 / 2) :
    mgf (fun ω => ∑ i, G i ω ^ 2) P t = Real.sqrt (1 / (1 - 2 * t)) ^ r := by
  let Y := fun i ω => G i ω ^ 2
  have hi : iIndepFun Y P := hind.comp (fun _ (x : ℝ) => x ^ 2) (by intros; fun_prop)
  have hm (i : Fin r) : Measurable (Y i) := (hG i).pow_const 2
  have he : (fun ω => ∑ i, G i ω ^ 2) = ∑ i, Y i := by ext ω; simp [Y]
  rw [he, hi.mgf_sum hm]
  have hfactor (i : Fin r) : mgf (Y i) P t = Real.sqrt (1 / (1 - 2 * t)) :=
    squareMoment (hG i) (hgauss i) ht
  simp [hfactor]

/-- At the chosen tilt, the square-root factor costs at most exp(z/(2a))
per coordinate, where a is the square root of the dimension. -/
theorem tilt {a z : ℝ} {r : ℕ} (ha : 0 < a) (hz : 0 ≤ z) (hr : a ^ 2 = r) :
    let t := z / (2 * (a + z))
    0 ≤ t ∧ t < 1 / 2 ∧
      Real.exp (-t * (a + z) ^ 2) * (Real.sqrt (1 / (1 - 2 * t))) ^ r ≤
        Real.exp (-z ^ 2 / 2) := by
  intro t
  have ht : t < 1 / 2 := by
    unfold t
    rw [div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨by unfold t; positivity, ht, ?_⟩
  have hbase : Real.sqrt (1 / (1 - 2 * t)) ≤ Real.exp (z / (2 * a)) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [sq, ← Real.exp_add]
    have hid : 1 / (1 - 2 * t) = z / (2 * a) + z / (2 * a) + 1 := by
      rw [div_eq_iff (show 1 - 2 * t ≠ 0 by linarith)]
      unfold t
      field_simp
      ring
    rw [hid]
    exact Real.add_one_le_exp _
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hbase r)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← hr]
  congr 1
  unfold t
  field_simp
  ring

end GaussianGuard

theorem thm4_guard_gaussian_proof {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (r K : ℕ) (hrK : r ≤ K) (G : Fin r → Ω → ℝ)
    (hG : ∀ i, Measurable (G i)) (hind : ProbabilityTheory.iIndepFun G P)
    (hgauss : ∀ i, P.map (G i) = ProbabilityTheory.gaussianReal 0 1) (z : ℝ) (hz : 0 ≤ z) :
    P {ω | Real.sqrt K + z ≤ Real.sqrt (∑ i, G i ω ^ 2)} ≤
      ENNReal.ofReal (Real.exp (-z ^ 2 / 2)) := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst r
    rcases hz.eq_or_lt with h | h
    · subst z
      rw [zero_pow (by norm_num : (2 : ℕ) ≠ 0), neg_zero, zero_div, Real.exp_zero,
        ENNReal.ofReal_one]
      exact prob_le_one
    · have hpos : 0 < Real.sqrt K + z := by positivity
      simp [not_le.mpr hpos]
  let a := Real.sqrt r
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hsq : a ^ 2 = r := Real.sq_sqrt (by positivity)
  let t := z / (2 * (a + z))
  obtain ⟨ht0, ht, htail⟩ := GaussianGuard.tilt ha hz hsq
  let X := fun ω => ∑ i, G i ω ^ 2
  have hmgf : mgf X P t = Real.sqrt (1 / (1 - 2 * t)) ^ r :=
    GaussianGuard.sumMoment hG hind hgauss ht
  have hpos : 0 < 1 - 2 * t := by change t < 1 / 2 at ht; linarith
  have hi : Integrable (fun ω => Real.exp (t * X ω)) P := by
    apply Integrable.of_integral_ne_zero
    change mgf X P t ≠ 0
    rw [hmgf]
    positivity
  have hc := measure_ge_le_exp_mul_mgf ((a + z) ^ 2) ht0 hi
  have hb : P.real {ω | (a + z) ^ 2 ≤ X ω} ≤ Real.exp (-z ^ 2 / 2) := by
    rw [hmgf] at hc
    exact hc.trans htail
  refine (measure_mono (t := {ω | (a + z) ^ 2 ≤ X ω}) ?_).trans ?_
  · intro ω hω
    have hk : a ≤ Real.sqrt K := Real.sqrt_le_sqrt (by exact_mod_cast hrK)
    have hw : a + z ≤ Real.sqrt (X ω) := (add_le_add_left hk z).trans hω
    exact (Real.le_sqrt (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)).mp hw
  · rw [← ofReal_measureReal (measure_ne_top P {ω | (a + z) ^ 2 ≤ X ω})]
    exact ENNReal.ofReal_le_ofReal hb

end SolarMHSVirial

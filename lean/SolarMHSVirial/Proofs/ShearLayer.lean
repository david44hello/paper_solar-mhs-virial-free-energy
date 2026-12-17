-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs.Basic
public import SolarMHSVirial.Proofs.ShearMatrix
public import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

namespace SolarMHSVirial
open Matrix Real MeasureTheory Filter Topology

theorem cor3A_split_proof (B : Vec3) (R : Mat3) :
    liftedStress (vecMulVec B B + R) = maxwellStress B - effPressure R := by
  rw [liftedStress, maxwellStress, effPressure, trace_add, trace_vecMulVec]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem cor3A_peff_psd_proof (R : Mat3) (hR : R.IsSymm) :
    (effPressure R).PosSemidef ↔ ∀ v, v ⬝ᵥ (R *ᵥ v) ≤ (1 / 2) * R.trace * (v ⬝ᵥ v) := by
  have he : (effPressure R).IsHermitian := by
    apply isHermitian_iff_isSymm.mpr
    simp only [effPressure, IsSymm, transpose_smul, transpose_sub, transpose_one, hR.eq]
  rw [posSemidef_iff_dotProduct_mulVec, and_iff_right he]
  apply forall_congr'
  intro v
  simp only [star_trivial, effPressure, smul_mulVec, sub_mulVec, one_mulVec,
    dotProduct_smul, dotProduct_sub, smul_eq_mul]
  rw [mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg]

theorem cor3A_peff_rank1_proof :
    (vecMulVec ![1, 0, 0] ![1, 0, 0] : Mat3).PosSemidef ∧
      ¬ (effPressure (vecMulVec ![1, 0, 0] ![1, 0, 0])).PosSemidef := by
  let e : Vec3 := ![1, 0, 0]
  have hr : (vecMulVec e e).PosSemidef := by simpa using posSemidef_vecMulVec_self_star e
  refine ⟨hr, fun h => ?_⟩
  have hx := (cor3A_peff_psd_proof _ hr.isHermitian.isSymm).mp h e
  change  e ⬝ᵥ (vecMulVec e e) *ᵥ e ≤ (1/2:ℝ) * (vecMulVec e e).trace * (e ⬝ᵥ e) at hx
  rw [trace_vecMulVec] at hx
  norm_num [e, mulVec, dotProduct, Fin.sum_univ_three, vecMulVec_apply] at hx

theorem cor3A_isotropic_proof (B : Vec3) (peff : ℝ) :
    liftedStress (vecMulVec B B + (8 * π * peff) • (1 : Mat3)) =
        maxwellStress B - peff • (1 : Mat3) ∧
      (1 / (8 * π)) * (vecMulVec B B + (8 * π * peff) • (1 : Mat3)).trace =
        (B ⬝ᵥ B) / (8 * π) + 3 * peff := by
  have := Real.pi_pos
  rw [cor3A_split_proof, effPressure, trace_add, trace_smul, trace_one,
    trace_vecMulVec, Fintype.card_fin]
  constructor
  · ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_ofNat]
    field_simp
    ring
  · simp only [smul_eq_mul, Nat.cast_ofNat]
    field_simp

theorem cor3A_1i_proof (B : Vec3 → Vec3) (p : Vec3 → ℝ) (x : Vec3) (hp : 0 ≤ p x)
    (hbal : divMat (fun y => maxwellStress (B y) - p y • (1 : Mat3)) x = 0) :
    divMat (fun y => liftedStress (vecMulVec (B y) (B y) + (8 * π * p y) • (1 : Mat3))) x = 0 ∧
      (momentMatrix (vecMulVec (B x) (B x) + (8 * π * p x) • (1 : Mat3)) (B x)).PosSemidef := by
  constructor
  · simp_rw [(cor3A_isotropic_proof _ _).1]
    exact hbal
  · apply (SolarMHSVirial.Shear.shorIff _ _).mpr
    rw [add_sub_cancel_left]
    exact PosSemidef.one.smul (by positivity)

theorem cor3A_1ii_slack_proof (Bx Bz b : ℝ) :
    (collapseSlack Bx Bz b).PosSemidef ∧
      (collapseSlack Bx Bz b).charpoly =
        Polynomial.X * (Polynomial.X - Polynomial.C (Real.sqrt (Bx ^ 2 + Bz ^ 2) * |b|)) *
          (Polynomial.X - Polynomial.C (2 * (Real.sqrt (Bx ^ 2 + Bz ^ 2) * |b|))) := by
  let c := Real.sqrt (Bx ^ 2 + Bz ^ 2) * |b|
  have he : c ^ 2 = (Bx*b) ^ 2 + (Bz*b) ^ 2 := by
    unfold c
    rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
    ring
  refine ⟨SolarMHSVirial.Shear.layerPsd (u := Bx*b) (v := Bz*b) (c := c) (by unfold c; positivity) he, ?_⟩
  have hp := congrArg (Polynomial.C (R := ℝ)) he
  simp only [map_pow, map_add, map_mul] at hp
  change (SolarMHSVirial.Shear.layerSlack (Bx*b) (Bz*b) c).charpoly = Polynomial.X *
    (Polynomial.X - Polynomial.C c) * (Polynomial.X - Polynomial.C (2 * c))
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix, SolarMHSVirial.Shear.layerSlack, map_ofNat]
  linear_combination (Polynomial.X - Polynomial.C c) * hp

theorem cor3A_1ii_stress_proof (Bx Bz b : ℝ) :
    let Q := vecMulVec ![Bx, b, Bz] ![Bx, b, Bz] + collapseSlack Bx Bz b
    Q 0 1 = 0 ∧ Q 1 2 = 0 ∧
      liftedStress Q 0 2 = maxwellStress ![Bx, 0, Bz] 0 2 ∧
      liftedStress Q 0 0 - maxwellStress ![Bx, 0, Bz] 0 0 =
        -(b ^ 2 + Real.sqrt (Bx ^ 2 + Bz ^ 2) * |b|) / (8 * π) ∧
      liftedStress Q 2 2 - maxwellStress ![Bx, 0, Bz] 2 2 =
        -(b ^ 2 + Real.sqrt (Bx ^ 2 + Bz ^ 2) * |b|) / (8 * π) ∧
      Q.trace - 2 * (![Bx, 0, Bz] ⬝ᵥ ![Bx, b, Bz]) + ![Bx, 0, Bz] ⬝ᵥ ![Bx, 0, Bz] =
        b ^ 2 + 3 * (Real.sqrt (Bx ^ 2 + Bz ^ 2) * |b|) := by
  intro Q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Q, liftedStress, maxwellStress, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, vecMulVec_apply, trace_add, trace_vecMulVec] <;>
    simp [collapseSlack, trace, diag, dotProduct, Fin.sum_univ_three] <;> ring

theorem cor3A_2_pinning_proof (B : Vec3) (R : Mat3) (peff : ℝ)
    (hpin : vecMulVec B B + R = vecMulVec B B) (hiso : R = (8 * π * peff) • (1 : Mat3)) :
    R = 0 ∧ peff = 0 := by
  have hr : R = 0 := add_left_cancel (hpin.trans (add_zero _).symm)
  have h := congrFun (congrFun (hiso.symm.trans hr) 0) 0
  simp [Real.pi_ne_zero] at h
  exact ⟨hr, h⟩

theorem cor3A_2_noisy_proof (b e : Vec3) (a : ℝ) :
    (1 / 2 : ℝ) • (vecMulVec (b + a • e) (b + a • e) + vecMulVec (b - a • e) (b - a • e)) =
        vecMulVec b b + a ^ 2 • vecMulVec e e ∧
      (1 / 2 : ℝ) • ((b + a • e) + (b - a • e)) = b := by
  constructor
  · ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  · ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

end SolarMHSVirial

namespace SolarMHSVirial
open Matrix Real MeasureTheory Filter Topology

theorem cor3A_1ii_collapse_proof (L H K : ℝ) (Bx Bz : ℝ × ℝ → ℝ) (By0 f : ℝ → ℝ)
    (hBx : Continuous Bx) (hBz : Continuous Bz) (hBy0 : Continuous By0) (hf : Continuous f)
    (_hKx : ∀ q, |Bx q| ≤ K) (_hKz : ∀ q, |Bz q| ≤ K) (_hKy : ∀ x, |By0 x| ≤ K)
    (hf1 : ∀ s, |f s| ≤ 1) (hf0 : ∀ s, 1 ≤ s → f s = 0) :
    Tendsto (fun ε => (1 / (8 * π)) *
        ∫ q in Set.Icc 0 L ×ˢ Set.Icc 0 H,
          ((f (q.2 / ε) * By0 q.1) ^ 2 +
            3 * (Real.sqrt (Bx q ^ 2 + Bz q ^ 2) * |f (q.2 / ε) * By0 q.1|)))
      (𝓝[>] 0) (𝓝 0) := by
  let box := Set.Icc 0 L ×ˢ Set.Icc 0 H
  let dom := fun q : ℝ × ℝ => By0 q.1 ^ 2 + 3 * (Real.sqrt (Bx q ^ 2 + Bz q ^ 2) * |By0 q.1|)
  let val := fun (ε : ℝ) (q : ℝ × ℝ) =>
    (f (q.2 / ε) * By0 q.1) ^ 2 +
      3 * (Real.sqrt (Bx q ^ 2 + Bz q ^ 2) * |f (q.2 / ε) * By0 q.1|)
  have hdom : IntegrableOn dom box := by
    have hc : Continuous dom := by unfold dom; fun_prop
    exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hbd (ε : ℝ) (q : ℝ × ℝ) : ‖val ε q‖ ≤ dom q := by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ val ε q by unfold val; positivity)]
    have hb : |f (q.2 / ε) * By0 q.1| ≤ |By0 q.1| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hf1 _)
    exact add_le_add (sq_le_sq.mpr hb)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) (by norm_num))
  have hpos : ∀ᵐ q : ℝ × ℝ ∂volume.restrict box, 0 < q.2 := by
    have hn : ∀ᵐ q : ℝ × ℝ ∂volume, q.2 ≠ 0 := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne (0 : ℝ))
    filter_upwards [ae_restrict_mem (show MeasurableSet box from measurableSet_Icc.prod
      measurableSet_Icc), ae_restrict_of_ae hn] with q hq hnq
    exact lt_of_le_of_ne hq.2.1 (Ne.symm hnq)
  have ht : Tendsto (fun ε => ∫ q in box, val ε q) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlim : ∀ᵐ q ∂volume.restrict box, Tendsto (fun ε => val ε q) (𝓝[>] 0) (𝓝 0) := by
      filter_upwards [hpos] with q hq
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds hq)] with ε he heq
      have hz := hf0 (q.2 / ε) ((one_le_div (show 0 < ε from he)).mpr (le_of_lt heq))
      simp [val, hz]
    have hc (ε : ℝ) : Continuous (val ε) := by unfold val; fun_prop
    simpa using tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict box) (F := val) (f := fun _ => (0 : ℝ)) dom
      (.of_forall fun ε => (hc ε).aestronglyMeasurable)
      (.of_forall fun ε => ae_of_all _ (hbd ε)) hdom hlim
  simpa only [mul_zero] using ht.const_mul (1 / (8 * π))

end SolarMHSVirial

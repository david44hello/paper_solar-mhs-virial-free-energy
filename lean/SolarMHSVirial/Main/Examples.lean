-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs
public import SolarMHSVirial.Main.Trace
public import SolarMHSVirial.Main.CavityField
public import SolarMHSVirial.Main.Cavity
public import SolarMHSVirial.Main.WeakIdentity
public import SolarMHSVirial.Proofs.Lemma0Sec2

public section

/-!
# Equilibria that satisfy the hypotheses
-/

namespace SolarMHSVirial

open Matrix Real MeasureTheory Set Filter Topology

namespace Examples

open CavityField

/-! ### Smooth fields -/

/-- A continuous field has its own values on the photosphere as boundary values. -/
lemma continuous_hasTrace {B : Vec3 → Vec3} (hB : Continuous B) {S : Set (Fin 2 → ℝ)} (hS : IsCompact S) :
    HasTrace S B fun s => B (photo s) := by
  have hph : Continuous photo := WeakIdentity.continuous_photo
  have hl : Continuous fun q : ℝ × (Fin 2 → ℝ) => lift q.2 q.1 := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [lift] <;> fun_prop
  have hc : Continuous fun q : ℝ × (Fin 2 → ℝ) => eucl (B (lift q.2 q.1) - B (photo q.2)) ^ 2 :=
    (eucl_continuous.comp ((hB.comp hl).sub (hB.comp (hph.comp continuous_snd)))).pow 2
  refine ⟨(hB.comp hph).aestronglyMeasurable, ?_⟩
  have h1 : Continuous fun z : ℝ => ∫ s in S, eucl (B (lift s z) - B (photo s)) ^ 2 :=
    continuous_parametric_integral_of_continuous (f := fun z s => eucl (B (lift s z) - B (photo s)) ^ 2) hc hS
  have h2 : (fun z : ℝ => ∫⁻ s in S, ENNReal.ofReal (eucl (B (lift s z) - B (photo s)) ^ 2)) =
      fun z => ENNReal.ofReal (∫ s in S, eucl (B (lift s z) - B (photo s)) ^ 2) := by
    funext z
    have hz : Continuous fun s => eucl (B (lift s z) - B (photo s)) ^ 2 := hc.comp (Continuous.prodMk_right z)
    rw [ofReal_integral_eq_lintegral_ofReal (hz.continuousOn.integrableOn_compact hS)
      (Eventually.of_forall fun s => sq_nonneg _)]
  have h3 : ∫ s in S, eucl (B (lift s 0) - B (photo s)) ^ 2 = 0 := by
    have h4 : ∀ s, eucl (B (lift s 0) - B (photo s)) ^ 2 = 0 := by
      intro s
      rw [show lift s 0 = photo s from rfl, sub_self]
      simp [eucl]
    simp only [h4, integral_zero]
  have h5 := (ENNReal.continuous_ofReal.comp h1).tendsto 0
  simp only [Function.comp_def, h3, ENNReal.ofReal_zero] at h5
  rw [h2]
  exact h5.mono_left (inf_le_left.trans nhdsWithin_le_nhds)

/-- A continuously differentiable field without divergence satisfies the weak equation. -/
lemma weakDivFree_of_div {Ω : Set Vec3} {B : Vec3 → Vec3} (hB : ContDiff ℝ 1 B) (hdiv : ∀ r, div B r = 0) :
    WeakDivFree Ω B := by
  intro φ hφ hc hs
  have hz : ∀ r, r ∉ tsupport φ → φ r = 0 := fun r hr => image_eq_zero_of_notMem_tsupport hr
  have hz' : ∀ (r : Vec3) (j : Fin 3), r ∉ tsupport φ → fderiv ℝ φ r (Pi.single j 1) = 0 := fun r j hr => by
    simp [fderiv_of_notMem_tsupport ℝ hr]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr =>
    Finset.sum_eq_zero fun j _ => by rw [hz' r j fun h => hr (hs h), mul_zero]]
  have hBj : ∀ j, ContDiff ℝ 1 fun y => B y j := contDiff_pi.mp hB
  have hcB : ∀ j, Continuous fun y => fderiv ℝ (fun y => B y j) y (Pi.single j 1) := fun j =>
    ((hBj j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcφ : ∀ j : Fin 3, Continuous fun y => fderiv ℝ φ y (Pi.single j 1) := fun j =>
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i1 : ∀ j : Fin 3, Integrable fun y => fderiv ℝ (fun y => B y j) y (Pi.single j 1) * φ y := fun j =>
    ((hcB j).mul hφ.continuous).integrable_of_hasCompactSupport (HasCompactSupport.intro hc fun r hr => by simp [hz r hr])
  have i2 : ∀ j : Fin 3, Integrable fun y => B y j * fderiv ℝ φ y (Pi.single j 1) := fun j =>
    ((hBj j).continuous.mul (hcφ j)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hc fun r hr => by simp [hz' r j hr])
  have i3 : ∀ j : Fin 3, Integrable fun y => B y j * φ y := fun j =>
    ((hBj j).continuous.mul hφ.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hc fun r hr => by simp [hz r hr])
  rw [integral_finsetSum _ fun j _ => i2 j]
  have h1 : ∀ j : Fin 3, ∫ y, B y j * fderiv ℝ φ y (Pi.single j 1) =
      -∫ y, fderiv ℝ (fun y => B y j) y (Pi.single j 1) * φ y := fun j =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i1 j) (i2 j) (i3 j)
      (fun x _ => (hBj j).differentiable one_ne_zero x) (fun x _ => hφ.differentiable one_ne_zero x)
  simp only [h1, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ fun j _ => i1 j]
  have h2 : ∀ y, ∑ j, fderiv ℝ (fun y => B y j) y (Pi.single j 1) * φ y = 0 := by
    intro y
    have h3 : ∑ j, fderiv ℝ (fun y => B y j) y (Pi.single j 1) = div B y := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(hasFDerivAt_pi'.mp (hB.differentiable one_ne_zero y).hasFDerivAt j).fderiv]
      rfl
    rw [← Finset.sum_mul, h3, hdiv y, zero_mul]
  simp only [h2, integral_zero, neg_zero]

/-- A continuously differentiable field and pressure on all of space, with `∇·B = 0` and `∇·(T_M(B) - p I₃) = 0`, form an
equilibrium without gravity in every cutout. -/
lemma smooth_equilibrium (C : Cutout) {B : Vec3 → Vec3} {p : Vec3 → ℝ} (hB : ContDiff ℝ 1 B) (hp : ContDiff ℝ 1 p)
    (hdiv : ∀ r, div B r = 0) (hbal : ∀ r, divMat (fun y => maxwellStress (B y) - p y • (1 : Mat3)) r = 0) :
    C.IsEquilibrium 0 B p 0 fun s => B (photo s) := by
  have hm := WeakIdentity.measurableSet_box C
  have hbox : ∀ {f : Vec3 → ℝ}, Continuous f → IntegrableOn f C.box := fun hf =>
    (hf.continuousOn.integrableOn_compact (WeakIdentity.isCompact_closedBox C)).mono_set (WeakIdentity.box_subset C)
  have hS : ∀ i j, Continuous fun r => maxwellStress (B r) i j := fun i j =>
    continuousOn_univ.mp (Cavity.stress_continuousOn hB.continuous.continuousOn i j)
  refine ⟨⟨hB.continuous.aestronglyMeasurable, weakDivFree_of_div hB hdiv,
    ⟨fun i j => (hbox (hS i j)).locallyIntegrableOn, (hbox hp.continuous).locallyIntegrableOn, ?_, ?_⟩⟩, ?_,
    hbox hp.continuous, continuous_hasTrace hB.continuous (WeakIdentity.isCompact_base C)⟩
  · simpa using (hbox (continuous_const (y := (0 : ℝ)))).locallyIntegrableOn
  · intro φ hφ _ hs
    simp only [Pi.zero_apply, mul_zero, zero_smul, zero_dotProduct, integral_zero, neg_zero]
    refine WeakIdentity.weakDiv_zero C (fun r => ?_) (fun r _ i j => ?_) (fun r _ => hbal r) hφ hs
    · exact (WeakIdentity.maxwellStress_isSymm _).sub (Matrix.isSymm_one.smul _)
    · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact (WeakIdentity.differentiableAt_maxwellStress (hB.differentiable one_ne_zero r) i j).sub
        ((hp.differentiable one_ne_zero r).mul_const _)
  · exact hbox (hB.continuous.dotProduct hB.continuous)

/-! ### The linear force-free arcade -/

/-- The derivatives of the linear force-free arcade. -/
lemma arcade_pd {k : ℝ} (hk : k ≠ 0) (α : ℝ) (r : Vec3) (i j : Fin 3) :
    pd (extrude (linearArcade k α)) r i j = rexp (-(√(k ^ 2 - α ^ 2) * r 2)) *
      (!![√(k ^ 2 - α ^ 2) * sin (k * r 0), 0, √(k ^ 2 - α ^ 2) ^ 2 / k * cos (k * r 0);
        α * sin (k * r 0), 0, √(k ^ 2 - α ^ 2) * α / k * cos (k * r 0);
        k * cos (k * r 0), 0, -√(k ^ 2 - α ^ 2) * sin (k * r 0)] : Mat3) i j := by
  generalize hl : √(k ^ 2 - α ^ 2) = l
  have hE : HasGrad (fun y => rexp (-(l * y 2))) ((rexp (-(l * r 2)) * -l) • Pi.single 2 1) r := by
    refine HasGrad.comp (h := fun z => rexp (-(l * z))) (g := fun y : Vec3 => y 2) ?_ (hasGrad_coord 2 r)
    simpa using (((hasDerivAt_id (r 2)).const_mul l).neg).exp
  have hcos : HasGrad (fun y => cos (k * y 0)) ((-sin (k * r 0) * k) • Pi.single 0 1) r := by
    refine HasGrad.comp (h := fun x => cos (k * x)) (g := fun y : Vec3 => y 0) ?_ (hasGrad_coord 0 r)
    simpa using ((hasDerivAt_id (r 0)).const_mul k).cos
  have hsin : HasGrad (fun y => sin (k * y 0)) ((cos (k * r 0) * k) • Pi.single 0 1) r := by
    refine HasGrad.comp (h := fun x => sin (k * x)) (g := fun y : Vec3 => y 0) ?_ (hasGrad_coord 0 r)
    simpa using ((hasDerivAt_id (r 0)).const_mul k).sin
  have h0 : (fun y => extrude (linearArcade k α) y 0) = fun y => rexp (-(l * y 2)) * (-(l / k) * cos (k * y 0)) := by
    funext y
    simp [extrude, linearArcade, hl]
  have h1 : (fun y => extrude (linearArcade k α) y 1) = fun y => rexp (-(l * y 2)) * (-(α / k) * cos (k * y 0)) := by
    funext y
    simp [extrude, linearArcade, hl]
  have h2 : (fun y => extrude (linearArcade k α) y 2) = fun y => rexp (-(l * y 2)) * sin (k * y 0) := by
    funext y
    simp [extrude, linearArcade, hl]
  have h := (hasFDerivAt_of_grad (F := extrude (linearArcade k α)) (D := ![_, _, _]) (y := r) (fun i => by
    fin_cases i
    · exact h0 ▸ hE.mul (hcos.const_mul (-(l / k)))
    · exact h1 ▸ hE.mul (hcos.const_mul (-(α / k)))
    · exact h2 ▸ hE.mul hsin)).2 i j
  rw [h]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp

lemma arcade_contDiff (k α : ℝ) : ContDiff ℝ 1 (extrude (linearArcade k α)) := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i <;> simp [extrude, linearArcade] <;> fun_prop

lemma arcade_div {k : ℝ} (hk : k ≠ 0) (α : ℝ) (r : Vec3) : div (extrude (linearArcade k α)) r = 0 := by
  simp only [div, arcade_pd hk, Fin.sum_univ_three]
  simp

/-- The linear arcade is force-free: `∇ × B = α B`. -/
lemma arcade_curl {k α : ℝ} (hk : 0 < k) (hα : |α| < k) (r : Vec3) :
    curl (extrude (linearArcade k α)) r = α • extrude (linearArcade k α) r := by
  have hl : √(k ^ 2 - α ^ 2) ^ 2 = k ^ 2 - α ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq.mpr (by rw [abs_of_pos hk]; exact hα.le)))
  funext i
  simp only [curl, arcade_pd hk.ne', hl]
  fin_cases i <;> simp [extrude, linearArcade] <;> field_simp
  ring

/-! ### Sheared fields over a uniform vertical field -/

lemma fderiv_coord_zero {h : ℝ → ℝ} (hh : Differentiable ℝ h) (r : Vec3) {j : Fin 3} (hj : j ≠ 0) :
    fderiv ℝ (fun y : Vec3 => h (y 0)) r (Pi.single j 1) = 0 := by
  have h1 : HasGrad (fun y : Vec3 => h (y 0)) (deriv h (r 0) • Pi.single 0 1) r :=
    HasGrad.comp (h := h) (g := fun y : Vec3 => y 0) (hh _).hasDerivAt (hasGrad_coord 0 r)
  rw [h1.fderiv_single]
  simp [hj]

/-- The field `(0, f(x), 1)` with the pressure `-f(x)²/(8π)` is an equilibrium in every cutout. -/
lemma sheared_equilibrium (C : Cutout) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    C.IsEquilibrium 0 (fun r => ![0, f (r 0), 1]) (fun r => -(f (r 0) ^ 2 / (8 * π))) 0 fun s => ![0, f (s 0), 1] := by
  have hf0 : ContDiff ℝ 1 fun r : Vec3 => f (r 0) := hf.comp (by fun_prop)
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hB : ContDiff ℝ 1 fun r : Vec3 => (![0, f (r 0), 1] : Vec3) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact contDiff_const
    · exact hf0
    · exact contDiff_const
  refine smooth_equilibrium C hB ((hf0.pow 2).div_const _).neg (fun r => ?_) fun r => ?_
  · have h : ∀ j, pd (fun r : Vec3 => (![0, f (r 0), 1] : Vec3)) r j j = 0 := by
      intro j
      have h1 := (hasFDerivAt_pi'.mp (hB.differentiable one_ne_zero r).hasFDerivAt j).fderiv
      have h2 : pd (fun r : Vec3 => (![0, f (r 0), 1] : Vec3)) r j j =
          fderiv ℝ (fun y : Vec3 => (![0, f (y 0), 1] : Vec3) j) r (Pi.single j 1) := by
        rw [h1]
        rfl
      rw [h2]
      fin_cases j
      · simp
      · exact fderiv_coord_zero hd r (by decide)
      · simp
    simp [div, h]
  · funext i
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = 0
    · subst hj
      have h1 : (fun y : Vec3 => (maxwellStress ![0, f (y 0), 1] - -(f (y 0) ^ 2 / (8 * π)) • (1 : Mat3)) i 0) =
          fun _ => if i = 0 then -(1 / (8 * π)) else 0 := by
        funext y
        simp only [Matrix.sub_apply, maxwellStress_apply, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_three]
        fin_cases i
        · simp
          field_simp
          ring
        · simp
        · simp
      rw [h1]
      simp
    · refine fderiv_coord_zero (h := fun x => (maxwellStress ![0, f x, 1] - -(f x ^ 2 / (8 * π)) • (1 : Mat3)) i j) ?_ r hj
      have h2 : ∀ k : Fin 3, Differentiable ℝ fun x => (![0, f x, 1] : Vec3) k := by
        intro k
        fin_cases k
        · exact differentiable_const _
        · exact hd
        · exact differentiable_const _
      simp only [Matrix.sub_apply, maxwellStress_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      fun_prop

/-- The unit cube as a cutout. -/
noncomputable def unitCutout : Cutout := ⟨0, 1, 1, fun _ => zero_lt_one, zero_lt_one⟩

/-- `x (1 - x) y (1 - y) (1 - z)`, zero on the walls and on the top of the unit cube. -/
def wallFun (r : Vec3) : ℝ := r 0 * (1 - r 0) * (r 1 * (1 - r 1)) * (1 - r 2)

lemma wallFun_contDiff : ContDiff ℝ 2 wallFun := by
  unfold wallFun
  fun_prop

lemma wallFun_sq_fderiv (r v : Vec3) : fderiv ℝ (fun y => wallFun y ^ 2) r v = 2 * wallFun r * fderiv ℝ wallFun r v := by
  rw [fderiv_fun_pow 2 (wallFun_contDiff.differentiable two_ne_zero r)]
  simp

lemma wallFun_isTest : unitCutout.IsTest fun y => wallFun y ^ 2 := by
  refine ⟨wallFun_contDiff.pow 2, fun r h1 h2 h3 => ?_⟩
  have h0 : wallFun r = 0 := by
    by_contra hne
    simp only [wallFun, mul_eq_zero, not_or] at hne
    obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5⟩ := hne
    have l0 : 0 ≤ r 0 := h1.1 0
    have l1 : 0 ≤ r 1 := h1.1 1
    have l2 : 0 ≤ r 2 := h1.1 2
    have u0 : r 0 ≤ 1 := h1.2 0
    have u1 : r 1 ≤ 1 := h1.2 1
    have u2 : r 2 ≤ 1 := h1.2 2
    refine h2 fun i _ => ?_
    fin_cases i
    · exact ⟨lt_of_le_of_ne l0 (Ne.symm a1), lt_of_le_of_ne u0 fun h => a2 (sub_eq_zero.mpr (show (1 : ℝ) = r 0 from h.symm))⟩
    · exact ⟨lt_of_le_of_ne l1 (Ne.symm a3), lt_of_le_of_ne u1 fun h => a4 (sub_eq_zero.mpr (show (1 : ℝ) = r 1 from h.symm))⟩
    · exact ⟨lt_of_le_of_ne l2 (Ne.symm h3), lt_of_le_of_ne u2 fun h => a5 (sub_eq_zero.mpr (show (1 : ℝ) = r 2 from h.symm))⟩
  refine ⟨by simp [h0], ?_⟩
  ext v
  simp [wallFun_sq_fderiv, h0]

/-- The shear `f(x) = 2 x (1 - x) (1 - 2x)`. -/
def bump (x : ℝ) : ℝ := 2 * (x * (1 - x)) * (1 - 2 * x)

lemma bump_contDiff : ContDiff ℝ 1 bump := by
  unfold bump
  fun_prop

/-- On the photosphere `∂_x ψ = f(x) (y (1 - y))²`. -/
lemma wallFun_shear (s : Fin 2 → ℝ) :
    testField (fun y => wallFun y ^ 2) (photo s) 1 = bump (s 0) * (s 1 * (1 - s 1)) ^ 2 := by
  have hF : HasFDerivAt wallFun (fderiv ℝ wallFun (photo s)) (photo s) :=
    (wallFun_contDiff.differentiable two_ne_zero _).hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => wallFun (photo s + t • Pi.single 0 1))
      (fderiv ℝ wallFun (photo s) (Pi.single 0 1)) 0 := by
    have := hF.hasLineDerivAt (Pi.single 0 1)
    exact this
  have h2 : (fun t : ℝ => wallFun (photo s + t • Pi.single 0 1)) =
      fun t => (s 0 + t) * (1 - (s 0 + t)) * (s 1 * (1 - s 1)) := by
    funext t
    simp [wallFun, photo]
  have h3 : HasDerivAt (fun t : ℝ => (s 0 + t) * (1 - (s 0 + t)) * (s 1 * (1 - s 1)))
      ((1 - 2 * s 0) * (s 1 * (1 - s 1))) 0 := by
    have h4 := (((hasDerivAt_id (0 : ℝ)).const_add (s 0)).mul
      (((hasDerivAt_id (0 : ℝ)).const_add (s 0)).const_sub 1)).mul_const (s 1 * (1 - s 1))
    refine h4.congr_deriv ?_
    simp only [id_eq]
    ring
  rw [h2] at h1
  have h5 : testField (fun y => wallFun y ^ 2) (photo s) 1 = fderiv ℝ (fun y => wallFun y ^ 2) (photo s) (Pi.single 0 1) :=
    rfl
  rw [h5, wallFun_sq_fderiv, h1.unique h3]
  simp [wallFun, photo, bump]
  ring

/-- The work of the shear on the test field is positive. -/
lemma work_pos : 0 < ∫ s in unitCutout.base, bump (s 0) ^ 2 * (s 1 * (1 - s 1)) ^ 2 := by
  have hc : Continuous fun s : Fin 2 → ℝ => bump (s 0) ^ 2 * (s 1 * (1 - s 1)) ^ 2 := by
    have := bump_contDiff.continuous
    fun_prop
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun s => by positivity)
    (hc.continuousOn.integrableOn_compact (WeakIdentity.isCompact_base _))]
  let U : Set (Fin 2 → ℝ) := Set.pi univ fun _ => Ioo 0 (1 / 2)
  have hU : IsOpen U := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  refine (hU.measure_pos volume ⟨fun _ => 1 / 4, fun i _ => by norm_num⟩).trans_le (measure_mono fun s hs => ?_)
  have h0 : 0 < s 0 ∧ s 0 < 1 / 2 := hs 0 (mem_univ _)
  have h1 : 0 < s 1 ∧ s 1 < 1 / 2 := hs 1 (mem_univ _)
  have hb : 0 < bump (s 0) := by
    have := h0.1
    have h2 : 0 < 1 - s 0 := by linarith
    have h3 : 0 < 1 - 2 * s 0 := by linarith
    unfold bump
    positivity
  have h4 : 0 < s 1 * (1 - s 1) := mul_pos h1.1 (by linarith)
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · rw [Function.mem_support]
    positivity
  · fin_cases i
    · exact h0.1.le
    · exact h1.1.le
  · fin_cases i
    · exact (h0.2.trans (by norm_num : (1 : ℝ) / 2 < 1)).le
    · exact (h1.2.trans (by norm_num : (1 : ℝ) / 2 < 1)).le

/-! ### The corona without a field -/

lemma potField_zero (r : Vec3) : potField 0 r = 0 := by
  simp [potField, potFieldOn]

lemma const_locallyIntegrableOn (a : ℝ) : LocallyIntegrableOn (fun _ : Vec3 => a) corona :=
  (continuousOn_const (c := a)).locallyIntegrableOn Cavity.corona_measurable

/-- No field and a uniform pressure. -/
lemma uniform_equilibrium {q : ℝ} (hq : 0 < q) : IsCoronalEquilibrium 0 0 (fun _ => q) 0 0 where
  mhs := by
    refine ⟨aestronglyMeasurable_zero, fun φ _ _ _ => by simp, ⟨fun i j => ?_, ?_, ?_, fun φ hφ hc hs => ?_⟩⟩
    · exact const_locallyIntegrableOn (maxwellStress 0 i j)
    · exact const_locallyIntegrableOn q
    · simpa using const_locallyIntegrableOn 0
    · have h1 : ∀ r, frob (maxwellStress ((0 : Vec3 → Vec3) r) - q • (1 : Mat3)) (fun i j => pd φ r i j) =
          -q * ∑ i, pd φ r i i := by
        intro r
        simp [frob, maxwellStress_zero, Matrix.one_apply, Fin.sum_univ_three]
        ring
      simp only [h1]
      rw [integral_const_mul, integral_finsetSum _ fun i _ => (Cavity.integral_pd hφ hc hs i).1,
        Finset.sum_eq_zero fun i _ => (Cavity.integral_pd hφ hc hs i).2]
      simp
  finite_energy := by simp
  field_continuous := continuousOn_const
  pressure_continuous := continuousOn_const
  pressure_pos := fun _ _ => hq
  trace := fun S _ => ⟨aestronglyMeasurable_zero, by simp [eucl]⟩

lemma uniform_freeEnergy : HasFreeEnergy 0 0 :=
  ⟨aestronglyMeasurable_zero, by simp, by simp [potField_zero]⟩

end Examples

/-- The linear force-free arcade is an equilibrium in every cutout, without pressure and density. -/
theorem linearArcade_isEquilibrium (C : Cutout) {k α : ℝ} (hk : 0 < k) (hα : |α| < k) :
    C.IsEquilibrium 0 (extrude (linearArcade k α)) 0 0 fun s => linearArcade k α (s 0, 0) := by
  have hB := Examples.arcade_contDiff k α
  refine Examples.smooth_equilibrium C hB contDiff_const (Examples.arcade_div hk.ne' α) fun r => ?_
  simp only [Pi.zero_apply, zero_smul, sub_zero]
  rw [(sec2_divStress_proof _ r (hB.differentiable one_ne_zero r) (Examples.arcade_div hk.ne' α r)).1,
    Examples.arcade_curl hk hα, map_smul, LinearMap.smul_apply, cross_self, smul_zero, smul_zero]

/-- There are a cutout, an equilibrium and a test field with `𝓘(w) ≠ 0`, so the bound (8) is positive for it. -/
theorem exists_shear_ne_zero :
    ∃ (C : Cutout) (B : Vec3 → Vec3) (p : Vec3 → ℝ) (Bobs : (Fin 2 → ℝ) → Vec3) (ψ : Vec3 → ℝ),
      C.IsEquilibrium 0 B p 0 Bobs ∧ C.IsTest ψ ∧ C.shear Bobs ψ ≠ 0 := by
  have h1 := Examples.sheared_equilibrium Examples.unitCutout Examples.bump_contDiff
  have h2 := Examples.sheared_equilibrium Examples.unitCutout (f := fun _ => 0) contDiff_const
  have hψ := Examples.wallFun_isTest
  by_contra hne
  push Not at hne
  have e1 := hne _ _ _ _ _ h1 hψ
  have e2 := hne _ _ _ _ _ h2 hψ
  have hP := WeakIdentity.memLp_potTrace Examples.unitCutout (WeakIdentity.memLp_vertical h1)
  have i1 := WeakIdentity.integrable_boundary (h1.memLp_obs.sub hP) h1.memLp_obs hψ.contDiff
  have i2 := WeakIdentity.integrable_boundary (h2.memLp_obs.sub hP) h2.memLp_obs hψ.contDiff
  have hπ : (1 : ℝ) / (4 * π) ≠ 0 := by positivity
  have z1 := (mul_eq_zero.mp e1).resolve_left hπ
  have z2 := (mul_eq_zero.mp e2).resolve_left hπ
  have h3 := (integral_sub i1 i2).trans (congrArg₂ (· - ·) z1 z2)
  rw [sub_zero] at h3
  refine Examples.work_pos.ne' (Eq.trans (integral_congr_ae (Eventually.of_forall fun s => ?_)) h3)
  have h4 := Examples.wallFun_shear s
  simp only [Pi.sub_apply, dotProduct, Fin.sum_univ_three, h4]
  simp
  ring

/-- The hypotheses of Theorem 1 hold together, with a field that is not zero: there are an equilibrium with positive pressure and
finite free energy, and a ball above the photosphere in which its field vanishes and its pressure is at least `1`. -/
theorem exists_coronalEquilibrium :
    ∃ (B : Vec3 → Vec3) (p : Vec3 → ℝ) (B₀ : (Fin 2 → ℝ) → Vec3) (R : ℝ) (c : Vec3),
      IsCoronalEquilibrium 0 B p 0 B₀ ∧ HasFreeEnergy B B₀ ∧ (∃ r ∈ corona, B r ≠ 0) ∧ 0 < R ∧ R < c 2 ∧
        ∀ r, eucl (r - c) < R → B r = 0 ∧ 1 ≤ p r := by
  obtain ⟨K, hK⟩ := (CavityField.compactSupport_of_outside (R := 1) fun _ hy =>
    cavityPressure_outside 1 hy).exists_bound_of_continuous (cavityPressure_contDiff 1 one_pos).continuous
  have hq : 0 < |K| + 1 := by positivity
  have hamb : ∀ y, -cavityPressure 1 1 y < |K| + 1 := fun y => by
    linarith [(neg_le_abs _).trans (hK y), le_abs_self K]
  have hc : (1 : ℝ) < (![0, 0, 2] : Vec3) 2 := by simp
  obtain ⟨h1, h2, -, h3, -, h4, -⟩ := cavity_equilibrium (R := 1) (c := ![0, 0, 2]) (pamb := |K| + 1) (c₀ := 1)
    (Examples.uniform_equilibrium hq) Examples.uniform_freeEnergy one_pos hc (fun _ _ => rfl) (fun _ _ => le_rfl)
    one_ne_zero hamb
  refine ⟨_, _, 0, 1, ![0, 0, 5], h1, h2, ?_, one_pos, by simp, fun r hr => ?_⟩
  · by_contra hne
    push Not at hne
    refine h4.ne' ?_
    have h5 : ∀ y, cavityField 1 1 y = 0 := by
      intro y
      rcases lt_or_ge (eucl y) 1 with hy | hy
      · have h6 := hne (y + ![0, 0, 2]) (Cavity.mem_corona_of_ball hc (by rw [add_sub_cancel_right]; exact hy.le))
        simp only [Pi.zero_apply, zero_add, add_sub_cancel_right] at h6
        exact h6
      · exact (h3 y hy).1
    simp [energy, h5]
  · have h5 : 4 < r 2 := by
      have h6 := (abs_lt.mp ((PotentialField.coordBound (r - ![0, 0, 5]) 2).trans_lt hr)).1
      simp only [Pi.sub_apply, show (![0, 0, 5] : Vec3) 2 = 5 from rfl] at h6
      linarith
    have h7 : 1 ≤ eucl (r - ![0, 0, 2]) := by
      have h8 := (le_abs_self _).trans (PotentialField.coordBound (r - ![0, 0, 2]) 2)
      simp only [Pi.sub_apply, show (![0, 0, 2] : Vec3) 2 = 2 from rfl] at h8
      linarith
    refine ⟨?_, ?_⟩
    · change (0 : Vec3) + cavityField 1 1 (r - ![0, 0, 2]) = 0
      rw [(h3 _ h7).1, add_zero]
    · change 1 ≤ |K| + 1 + cavityPressure 1 1 (r - ![0, 0, 2])
      rw [(h3 _ h7).2]
      linarith [abs_nonneg K]

end SolarMHSVirial

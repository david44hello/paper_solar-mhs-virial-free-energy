-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs
public import SolarMHSVirial.Proofs.ShearScalar
public import SolarMHSVirial.Main.WeakIdentity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

public section

/-!
# Theorem 2A (3): arcades and the transport distance of the shear
-/

namespace SolarMHSVirial

open Matrix Real MeasureTheory Set Filter Topology

variable {g : ℝ → ℝ} {b P : ℝ × ℝ → Vec3} {p ρ : ℝ × ℝ → ℝ} {b₀ : ℝ → Vec3}

namespace ArcadeBound

/-! ## The monotone transport plan on the line -/

/-- The quantile function of a distribution function `F`. -/
noncomputable def quantile (F : ℝ → ℝ) (t : ℝ) : ℝ := sInf {x | t ≤ F x}

theorem quantile_le_iff {F : ℝ → ℝ} (hF : Monotone F) (hc : Continuous F) {m t : ℝ} (h0 : Tendsto F atBot (𝓝 0))
    (hm : Tendsto F atTop (𝓝 m)) (ht : t ∈ Ioo 0 m) (x : ℝ) : quantile F t ≤ x ↔ t ≤ F x := by
  obtain ⟨y, hy⟩ := (h0.eventually (gt_mem_nhds ht.1)).exists
  obtain ⟨w, hw⟩ := (hm.eventually (lt_mem_nhds ht.2)).exists
  have hbdd : BddBelow {x | t ≤ F x} := ⟨y, fun x hx => le_of_not_gt fun h => absurd (hF h.le) (by
    have : t ≤ F x := hx
    linarith)⟩
  have hcl : IsClosed {x | t ≤ F x} := isClosed_le continuous_const hc
  have hmem : t ≤ F (quantile F t) := hcl.csInf_mem ⟨w, hw.le⟩ hbdd
  exact ⟨fun h => hmem.trans (hF h), fun h => csInf_le hbdd h⟩

theorem quantile_aemeasurable {F : ℝ → ℝ} (hF : Monotone F) (hc : Continuous F) {m : ℝ} (h0 : Tendsto F atBot (𝓝 0))
    (hm : Tendsto F atTop (𝓝 m)) : AEMeasurable (quantile F) (volume.restrict (Ioo 0 m)) := by
  refine aemeasurable_restrict_of_monotoneOn measurableSet_Ioo fun s hs t ht hst => ?_
  rw [quantile_le_iff hF hc h0 hm hs]
  exact hst.trans ((quantile_le_iff hF hc h0 hm ht _).1 le_rfl)

/-- The quantile function carries Lebesgue measure on `(0, m)` to the measure with the distribution function `F`. -/
theorem map_quantile {F : ℝ → ℝ} (hF : Monotone F) (hc : Continuous F) {m : ℝ} (h0 : Tendsto F atBot (𝓝 0))
    (hm : Tendsto F atTop (𝓝 m)) {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ x, μ (Iic x) = ENNReal.ofReal (F x)) :
    (volume.restrict (Ioo 0 m)).map (quantile F) = μ := by
  have hq := quantile_aemeasurable hF hc h0 hm
  refine Measure.ext_of_Iic _ _ fun x => ?_
  have hF0 : 0 ≤ F x := hF.le_of_tendsto h0 x
  have hFm : F x ≤ m := hF.ge_of_tendsto hm x
  rw [Measure.map_apply_of_aemeasurable hq measurableSet_Iic, hμ]
  have h1 : (volume.restrict (Ioo 0 m)) (quantile F ⁻¹' Iic x) = (volume.restrict (Ioo 0 m)) (Iic (F x)) := by
    refine measure_congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact propext (quantile_le_iff hF hc h0 hm ht x)
  rw [h1, Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.restrict_apply measurableSet_Iic]
  have h2 : Iic (F x) ∩ Ioc 0 m = Ioc 0 (F x) := by
    ext t
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, h2.trans hFm⟩
  rw [h2, Real.volume_Ioc, sub_zero]

/-- The monotone plan costs at most the area between the two distribution functions. -/
theorem wasserstein_le_area {F G : ℝ → ℝ} (hF : Monotone F) (hG : Monotone G) (hcF : Continuous F) (hcG : Continuous G)
    {m : ℝ} (hF0 : Tendsto F atBot (𝓝 0)) (hG0 : Tendsto G atBot (𝓝 0)) (hFm : Tendsto F atTop (𝓝 m))
    (hGm : Tendsto G atTop (𝓝 m)) {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ x, μ (Iic x) = ENNReal.ofReal (F x)) (hν : ∀ x, ν (Iic x) = ENNReal.ofReal (G x)) :
    wasserstein μ ν ≤ ∫⁻ x, ENNReal.ofReal |F x - G x| := by
  have hqF := quantile_aemeasurable hF hcF hF0 hFm
  have hqG := quantile_aemeasurable hG hcG hG0 hGm
  have hq := hqF.prodMk hqG
  let plan : Measure (ℝ × ℝ) := (volume.restrict (Ioo 0 m)).map fun t => (quantile F t, quantile G t)
  have h1 : plan.map Prod.fst = μ := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hq]
    exact map_quantile hF hcF hF0 hFm hμ
  have h2 : plan.map Prod.snd = ν := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hq]
    exact map_quantile hG hcG hG0 hGm hν
  refine (iInf₂_le plan ⟨h1, h2⟩).trans ?_
  have hmeas : Measurable fun q : ℝ × ℝ => ENNReal.ofReal |q.1 - q.2| :=
    (continuous_fst.sub continuous_snd).abs.measurable.ennreal_ofReal
  rw [lintegral_map' hmeas.aemeasurable hq]
  -- the points between the two quantiles
  let E : Set (ℝ × ℝ) := {q | (q.1 ≤ F q.2 ∧ G q.2 < q.1) ∨ (q.1 ≤ G q.2 ∧ F q.2 < q.1)}
  have hE : MeasurableSet E := by
    have hF' : Continuous fun q : ℝ × ℝ => F q.2 := hcF.comp continuous_snd
    have hG' : Continuous fun q : ℝ × ℝ => G q.2 := hcG.comp continuous_snd
    exact ((measurableSet_le measurable_fst hF'.measurable).inter (measurableSet_lt hG'.measurable measurable_fst)).union
      ((measurableSet_le measurable_fst hG'.measurable).inter (measurableSet_lt hF'.measurable measurable_fst))
  calc ∫⁻ t in Ioo 0 m, ENNReal.ofReal |quantile F t - quantile G t|
      = ∫⁻ t in Ioo 0 m, ∫⁻ x, E.indicator 1 (t, x) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        have e : (fun x => E.indicator (1 : ℝ × ℝ → ENNReal) (t, x)) =
            (Ico (min (quantile F t) (quantile G t)) (max (quantile F t) (quantile G t))).indicator 1 := by
          funext x
          have hi : (t, x) ∈ E ↔ x ∈ Ico (min (quantile F t) (quantile G t)) (max (quantile F t) (quantile G t)) := by
            simp only [E, mem_ofPred_eq, mem_Ico, min_le_iff, ← not_le, max_le_iff,
              quantile_le_iff hF hcF hF0 hFm ht, quantile_le_iff hG hcG hG0 hGm ht]
            tauto
          simp only [indicator, hi, Pi.one_apply]
        rw [e, lintegral_indicator_one measurableSet_Ico, Real.volume_Ico, max_sub_min_eq_abs']
    _ = ∫⁻ x, ∫⁻ t in Ioo 0 m, E.indicator 1 (t, x) := by
        refine lintegral_lintegral_swap ?_
        exact ((measurable_one.indicator hE).aemeasurable)
    _ ≤ ∫⁻ x, ENNReal.ofReal |F x - G x| := by
        refine lintegral_mono fun x => ?_
        have hEx : MeasurableSet {t | (t, x) ∈ E} := measurable_prodMk_right hE
        have e : (fun t => E.indicator (1 : ℝ × ℝ → ENNReal) (t, x)) = {t | (t, x) ∈ E}.indicator 1 := rfl
        simp only [e]
        rw [lintegral_indicator_one hEx]
        refine (Measure.restrict_apply_le _ _).trans ?_
        have hsub : {t | (t, x) ∈ E} ⊆ Ioc (min (F x) (G x)) (max (F x) (G x)) := by
          intro t ht
          simp only [E, mem_ofPred_eq] at ht
          simp only [mem_Ioc, min_lt_iff, le_max_iff]
          tauto
        refine (measure_mono hsub).trans ?_
        rw [Real.volume_Ioc, max_sub_min_eq_abs']

/-- The distribution function of a nonnegative integrable density. -/
theorem primitive_props {f : ℝ → ℝ} (hf : Integrable f) (h0 : ∀ x, 0 ≤ f x) :
    Monotone (fun x => ∫ y in Iic x, f y) ∧ Continuous (fun x => ∫ y in Iic x, f y) ∧
      Tendsto (fun x => ∫ y in Iic x, f y) atBot (𝓝 0) ∧ Tendsto (fun x => ∫ y in Iic x, f y) atTop (𝓝 (∫ y, f y)) ∧
      IsFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (f x)) ∧
      ∀ x, (volume.withDensity fun x => ENNReal.ofReal (f x)) (Iic x) = ENNReal.ofReal (∫ y in Iic x, f y) := by
  refine ⟨fun x y hxy => ?_, ?_, ?_, ?_, ?_, fun x => ?_⟩
  · exact setIntegral_mono_set hf.integrableOn (Eventually.of_forall h0) (Iic_subset_Iic.2 hxy).eventuallyLE
  · have : (fun x => ∫ y in Iic x, f y) = fun x => (∫ y in (0 : ℝ)..x, f y) + ∫ y in Iic 0, f y := by
      funext x
      rw [← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
      ring
    rw [this]
    exact (hf.continuous_primitive 0).add continuous_const
  · exact tendsto_integral_Iic_zero tendsto_id
  · have h := intervalIntegral_tendsto_integral_Iic (0 : ℝ) hf.integrableOn (μ := volume) tendsto_id
    have h2 := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hf.integrableOn (μ := volume) tendsto_id
    have h3 := h2.const_add (∫ y in Iic 0, f y)
    rw [intervalIntegral.integral_Iic_add_Ioi hf.integrableOn hf.integrableOn] at h3
    refine h3.congr fun x => ?_
    rw [← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
    simp
  · refine isFiniteMeasure_withDensity_ofReal ?_
    exact hf.2
  · rw [withDensity_apply _ measurableSet_Iic, ofReal_integral_eq_lintegral_ofReal hf.integrableOn (Eventually.of_forall h0)]

end ArcadeBound

/-- On the line, two finite measures with densities `u⁺`, `u⁻` and equal mass have a transport plan of cost
`∫ |∫_{-∞}^x u| dx`. -/
theorem wasserstein_le {u : ℝ → ℝ} (hu : Integrable u) (h0 : ∫ x, u x = 0) :
    wasserstein (volume.withDensity fun x => ENNReal.ofReal (u x)) (volume.withDensity fun x => ENNReal.ofReal (-u x)) ≤
      ∫⁻ x, ENNReal.ofReal |∫ y in Iic x, u y| := by
  have hp : Integrable fun x => max (u x) 0 := hu.pos_part
  have hn : Integrable fun x => max (-u x) 0 := hu.neg_part
  have ep : (fun x => ENNReal.ofReal (u x)) = fun x => ENNReal.ofReal (max (u x) 0) := by
    funext x; simp [ENNReal.ofReal_max]
  have en : (fun x => ENNReal.ofReal (-u x)) = fun x => ENNReal.ofReal (max (-u x) 0) := by
    funext x; simp [ENNReal.ofReal_max]
  have hd (x : ℝ) : max (u x) 0 - max (-u x) 0 = u x := by
    rcases le_total 0 (u x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := ArcadeBound.primitive_props hp fun x => le_max_right _ _
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := ArcadeBound.primitive_props hn fun x => le_max_right _ _
  have hm : ∫ y, max (u y) 0 = ∫ y, max (-u y) 0 := by
    rw [← sub_eq_zero, ← integral_sub hp hn]
    simpa only [hd] using h0
  rw [← hm] at n4
  rw [ep, en]
  refine (ArcadeBound.wasserstein_le_area p1 n1 p2 n2 p3 n3 p4 n4 p6 n6).trans (le_of_eq ?_)
  refine lintegral_congr fun x => ?_
  rw [← integral_sub hp.integrableOn hn.integrableOn]
  simp only [hd]

namespace ArcadeBound

/-! ## The half-plane -/

theorem isOpen_halfPlane : IsOpen halfPlane := isOpen_lt continuous_const continuous_snd

theorem measurableSet_halfPlane : MeasurableSet halfPlane := isOpen_halfPlane.measurableSet

theorem restrict_halfPlane :
    (volume : Measure (ℝ × ℝ)).restrict halfPlane = (volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ))) := by
  have h : halfPlane = univ ×ˢ Ioi (0 : ℝ) := by
    ext q
    simp [halfPlane]
  rw [h, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

theorem eventually_of_ae_Ioi {A : ℝ → Prop} (h : ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ)), A z) : ∀ᶠ z in toPhotosphere, A z :=
  BoxIdentity.eventually_toPhotosphere zero_lt_one (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self h)

/-- Almost every horizontal slice of a measurable function is measurable. -/
theorem slice_measurable {α : Type*} [TopologicalSpace α] {F : ℝ × ℝ → α}
    (hF : AEStronglyMeasurable F (volume.restrict halfPlane)) :
    ∀ᶠ z in toPhotosphere, AEStronglyMeasurable (fun x => F (x, z)) volume := by
  rw [restrict_halfPlane] at hF
  exact eventually_of_ae_Ioi hF.prod_swap.prodMk_left

/-- Integration over the half-plane by horizontal slices. -/
theorem slice_integral {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f halfPlane) :
    (∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ)), Integrable fun x => f (x, z)) ∧
      IntegrableOn (fun z => ∫ x, f (x, z)) (Ioi 0) ∧ ∫ q in halfPlane, f q = ∫ z in Ioi (0 : ℝ), ∫ x, f (x, z) := by
  rw [IntegrableOn, restrict_halfPlane] at hf
  refine ⟨hf.prod_left_ae, hf.integral_prod_right, ?_⟩
  rw [restrict_halfPlane]
  exact integral_prod_symm _ hf

/-- Integration over the half-plane by vertical lines. -/
theorem column_integral {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f halfPlane) :
    Integrable (fun x => ∫ z in Ioi (0 : ℝ), f (x, z)) ∧ ∫ q in halfPlane, f q = ∫ x, ∫ z in Ioi (0 : ℝ), f (x, z) := by
  rw [IntegrableOn, restrict_halfPlane] at hf
  refine ⟨hf.integral_prod_left, ?_⟩
  rw [restrict_halfPlane]
  exact integral_prod _ hf

/-! ## Fields that do not depend on `y` -/

/-- The coordinates `((x, z), y)` of the space. -/
noncomputable def coords : (ℝ × ℝ) × ℝ ≃ᵐ Vec3 :=
  MeasurableEquiv.prodComm.trans (((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ)).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1).symm)

theorem coords_apply (w : (ℝ × ℝ) × ℝ) : coords w = ![w.1.1, w.2, w.1.2] := by
  ext i
  fin_cases i <;> rfl

theorem coords_measurePreserving : MeasurePreserving coords := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodComm : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × ℝ)) := Measure.measurePreserving_swap
  have h2 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ)).symm) :=
    (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ).symm
  have h3 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 1).symm
  exact h3.comp (h2.comp h1)

/-- The integral over the half-space of a product of a function of `(x, z)` and a function of `y`. -/
theorem integral_corona (f : ℝ × ℝ → ℝ) (k : ℝ → ℝ) :
    ∫ r in corona, f (r 0, r 2) * k (r 1) = (∫ q in halfPlane, f q) * ∫ y, k y := by
  have h := coords_measurePreserving.setIntegral_preimage_emb coords.measurableEmbedding
    (fun r : Vec3 => f (r 0, r 2) * k (r 1)) corona
  have hpre : coords ⁻¹' corona = halfPlane ×ˢ univ := by
    ext w
    simp [corona, halfPlane, coords_apply]
  rw [← h, hpre, Measure.volume_eq_prod]
  have h2 := setIntegral_prod_mul (μ := volume) (ν := volume) f k halfPlane univ
  rw [setIntegral_univ] at h2
  rw [← h2]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp [coords_apply]

theorem integrableOn_mul_of_compact {Ω K : Set Vec3} (hK : IsCompact K) {f c : Vec3 → ℝ}
    (hf : IntegrableOn f K) (hc : Continuous c) (h0 : ∀ r, r ∉ K → c r = 0) :
    IntegrableOn (fun r => f r * c r) Ω := by
  have h1 : IntegrableOn (fun r => f r * c r) K := hf.mul_continuousOn hc.continuousOn hK
  have h2 : Integrable fun r => f r * c r := by
    refine (integrableOn_iff_integrable_of_support_subset fun r hr => ?_).1 h1
    by_contra h
    exact hr (by simp [h0 r h])
  exact h2.integrableOn

/-- The weak equation `∇·V = 0` for a field that does not depend on `y`: the component along `y` drops out. -/
theorem planar_weak {V : ℝ × ℝ → Vec3} (hV : WeakDivFree corona (extrude V))
    (hl : ∀ j, ∀ K : Set Vec3, IsCompact K → K ⊆ corona → IntegrableOn (fun r => extrude V r j) K) {v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ halfPlane) :
    (∫ q in halfPlane, V q 0 * fderiv ℝ v q (1, 0)) + ∫ q in halfPlane, V q 2 * fderiv ℝ v q (0, 1) = 0 := by
  let κ : ContDiffBump (0 : ℝ) := default
  let k : ℝ → ℝ := κ.normed volume
  have hk : ContDiff ℝ 1 k := κ.contDiff_normed (n := 1)
  have hkc : HasCompactSupport k := κ.hasCompactSupport_normed
  have hk1 : ∫ y, k y = 1 := κ.integral_normed
  have hk0 : ∫ y, deriv k y = 0 := by
    have h := integral_of_hasDerivAt_of_tendsto (f := k) (f' := deriv k) (m := 0) (n := 0)
      (fun x => (hk.differentiable one_ne_zero x).hasDerivAt)
      ((hk.continuous_deriv le_rfl).integrable_of_hasCompactSupport hkc.deriv)
      (hkc.is_zero_at_infty.mono_left atBot_le_cocompact) (hkc.is_zero_at_infty.mono_left atTop_le_cocompact)
    simpa using h
  let A : Vec3 →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 2)
  let φ : Vec3 → ℝ := fun r => v (r 0, r 2) * k (r 1)
  have hA (r : Vec3) : A r = (r 0, r 2) := rfl
  have hφ : ContDiff ℝ 1 φ := (hv.comp A.contDiff).mul (hk.comp (contDiff_pi.1 contDiff_id 1))
  have hd (r : Vec3) (h : Vec3) : fderiv ℝ φ r h =
      fderiv ℝ v (r 0, r 2) (h 0, h 2) * k (r 1) + v (r 0, r 2) * (deriv k (r 1) * h 1) := by
    have h1 : HasFDerivAt (fun r : Vec3 => v (r 0, r 2)) ((fderiv ℝ v (r 0, r 2)).comp A) r :=
      HasFDerivAt.comp r (hv.differentiable one_ne_zero (r 0, r 2)).hasFDerivAt A.hasFDerivAt
    have h2 : HasFDerivAt (fun r : Vec3 => k (r 1)) (deriv k (r 1) • (ContinuousLinearMap.proj 1 : Vec3 →L[ℝ] ℝ)) r :=
      HasDerivAt.comp_hasFDerivAt (f := fun r : Vec3 => r 1) r (hk.differentiable one_ne_zero (r 1)).hasDerivAt
        (hasFDerivAt_apply 1 r)
    rw [show fderiv ℝ φ r = _ from (h1.mul h2).fderiv]
    simp [hA]
    ring
  let K : Set Vec3 := (fun w : (ℝ × ℝ) × ℝ => (![w.1.1, w.2, w.1.2] : Vec3)) '' (tsupport v ×ˢ tsupport k)
  have hK : IsCompact K := by
    refine (hc.isCompact.prod hkc.isCompact).image (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd
    · exact continuous_snd.comp continuous_fst
  have hKs : K ⊆ corona := by
    rintro _ ⟨w, hw, rfl⟩
    exact hs hw.1
  have hmem (r : Vec3) (h1 : (r 0, r 2) ∈ tsupport v) (h2 : r 1 ∈ tsupport k) : r ∈ K := by
    refine ⟨((r 0, r 2), r 1), ⟨h1, h2⟩, ?_⟩
    ext i
    fin_cases i <;> rfl
  have hzero (r : Vec3) (hr : r ∉ K) : φ r = 0 := by
    by_contra h
    exact hr (hmem r (subset_tsupport _ (left_ne_zero_of_mul h)) (subset_tsupport _ (right_ne_zero_of_mul h)))
  have hts : tsupport φ ⊆ K :=
    closure_minimal (fun r hr => by_contra fun h => (Function.mem_support.1 hr) (hzero r h)) hK.isClosed
  have hφc : HasCompactSupport φ := HasCompactSupport.intro hK hzero
  have h := hV φ hφ hφc (hts.trans hKs)
  have hint (j : Fin 3) : IntegrableOn (fun r => extrude V r j * fderiv ℝ φ r (Pi.single j 1)) corona := by
    refine integrableOn_mul_of_compact hK (hl j K hK hKs) ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      fun r hr => ?_
    have : fderiv ℝ φ r = 0 := by
      by_contra hne
      exact hr (hts (support_fderiv_subset ℝ hne))
    simp [this]
  rw [integral_finsetSum _ fun j _ => hint j, Fin.sum_univ_three] at h
  have e0 : ∫ r in corona, extrude V r 0 * fderiv ℝ φ r (Pi.single 0 1) = ∫ q in halfPlane, V q 0 * fderiv ℝ v q (1, 0) := by
    have := integral_corona (fun q => V q 0 * fderiv ℝ v q (1, 0)) k
    rw [hk1, mul_one] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp [hd, extrude]
    ring
  have e1 : ∫ r in corona, extrude V r 1 * fderiv ℝ φ r (Pi.single 1 1) = 0 := by
    have := integral_corona (fun q => V q 1 * v q) (deriv k)
    rw [hk0, mul_zero] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    have e : ((0 : ℝ), (0 : ℝ)) = 0 := rfl
    simp [hd, extrude, e]
    ring
  have e2 : ∫ r in corona, extrude V r 2 * fderiv ℝ φ r (Pi.single 2 1) = ∫ q in halfPlane, V q 2 * fderiv ℝ v q (0, 1) := by
    have := integral_corona (fun q => V q 2 * fderiv ℝ v q (0, 1)) k
    rw [hk1, mul_one] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp [hd, extrude]
    ring
  rwa [e0, e1, e2, add_zero] at h

/-! ## Cutoffs -/

/-- Cutoffs that are `1` on the ball of radius `n`, vanish outside the ball of radius `2n`, and have a gradient of order `1/n`. -/
theorem exists_cutoff : ∃ C : ℝ, 0 ≤ C ∧ ∃ η : ℕ → ℝ × ℝ → ℝ, ∀ n : ℕ, 1 ≤ n → ContDiff ℝ 1 (η n) ∧
    (∀ q, 0 ≤ η n q) ∧ (∀ q, η n q ≤ 1) ∧ (∀ q, ‖q‖ ≤ n → η n q = 1) ∧ (∀ q, 2 * n ≤ ‖q‖ → η n q = 0) ∧
    (∀ q, ‖fderiv ℝ (η n) q‖ ≤ C / n) ∧ (∀ q, ‖q‖ < n → fderiv ℝ (η n) q = 0) ∧
    ∀ q, 2 * n < ‖q‖ → fderiv ℝ (η n) q = 0 := by
  let β : ContDiffBump (0 : ℝ × ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβ : ContDiff ℝ 1 (β : ℝ × ℝ → ℝ) := β.contDiff (n := 1)
  obtain ⟨C, hC⟩ := (hβ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (β.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hnorm (n : ℕ) (hn : 1 ≤ n) (q : ℝ × ℝ) : ‖(n : ℝ)⁻¹ • q‖ = ‖q‖ / n := by
    rw [norm_smul, norm_inv, Real.norm_natCast, inv_mul_eq_div]
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun n q => β ((n : ℝ)⁻¹ • q), fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hone (q : ℝ × ℝ) (hq : ‖q‖ ≤ n) : β ((n : ℝ)⁻¹ • q) = 1 := by
    refine β.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, hnorm n hn]
    exact (div_le_one hn0).2 hq
  have hzero (q : ℝ × ℝ) (hq : 2 * n ≤ ‖q‖) : β ((n : ℝ)⁻¹ • q) = 0 := by
    refine β.zero_of_le_dist ?_
    rw [dist_zero_right, hnorm n hn]
    exact (le_div_iff₀ hn0).2 hq
  refine ⟨hβ.comp (contDiff_const_smul (n : ℝ)⁻¹), fun q => β.nonneg, fun q => β.le_one, hone, hzero, fun q => ?_,
    fun q hq => ?_, fun q hq => ?_⟩
  · rw [show fderiv ℝ (fun q => β ((n : ℝ)⁻¹ • q)) q = _ from fderiv_comp_smul (𝕜 := ℝ) (f := (β : ℝ × ℝ → ℝ)) (x := q) (n : ℝ)⁻¹,
      norm_smul, norm_inv, Real.norm_natCast, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hC _) hn0.le
  · have : (fun q => β ((n : ℝ)⁻¹ • q)) =ᶠ[𝓝 q] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hq] with x hx using hone x (le_of_lt hx)
    rw [this.fderiv_eq]
    simp
  · have : (fun q => β ((n : ℝ)⁻¹ • q)) =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hq] with x hx using hzero x (le_of_lt hx)
    rw [this.fderiv_eq]
    simp

/-! ## Integration by parts with boundary values -/

/-- For a planar field `(f, h)` free of divergence in the half-plane, tested with a function `w` that is continuously
differentiable in the open half-plane and vanishes far away: only the boundary values of `h w` remain. -/
theorem green {f h w : ℝ × ℝ → ℝ} {L R : ℝ}
    (hdiv : ∀ v : ℝ × ℝ → ℝ, ContDiff ℝ 1 v → HasCompactSupport v → tsupport v ⊆ halfPlane →
      (∫ q in halfPlane, f q * fderiv ℝ v q (1, 0)) + ∫ q in halfPlane, h q * fderiv ℝ v q (0, 1) = 0)
    (hw : ContDiffOn ℝ 1 w halfPlane) (hR : ∀ q, R ≤ ‖q‖ → w q = 0)
    (h1 : IntegrableOn (fun q => f q * fderiv ℝ w q (1, 0)) halfPlane)
    (h2 : IntegrableOn (fun q => h q * fderiv ℝ w q (0, 1)) halfPlane)
    (h3 : IntegrableOn (fun q => h q * w q) halfPlane)
    (hL : Tendsto (fun z => ∫ x, h (x, z) * w (x, z)) toPhotosphere (𝓝 L)) :
    (∫ q in halfPlane, f q * fderiv ℝ w q (1, 0)) + ∫ q in halfPlane, h q * fderiv ℝ w q (0, 1) = -L := by
  have hstep (n : ℕ) : ContDiff ℝ 1 fun q : ℝ × ℝ => BoxIdentity.step (n * q.2) :=
    BoxIdentity.step_contDiff.comp (contDiff_const.mul contDiff_snd)
  have hderiv (n : ℕ) (z : ℝ) : HasDerivAt (fun z => BoxIdentity.step (n * z)) (deriv BoxIdentity.step (n * z) * n) z := by
    have h1 := (BoxIdentity.step_contDiff.differentiable one_ne_zero ((n : ℝ) * z)).hasDerivAt
    have h2 : HasDerivAt (fun z : ℝ => (n : ℝ) * z) n z := by
      simpa using (hasDerivAt_id z).const_mul (n : ℝ)
    exact h1.comp z h2
  have hstepd (n : ℕ) (q : ℝ × ℝ) : HasFDerivAt (fun q : ℝ × ℝ => BoxIdentity.step (n * q.2))
      ((deriv BoxIdentity.step (n * q.2) * n) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (hderiv n q.2).comp_hasFDerivAt q hasFDerivAt_snd
  have hwd (q : ℝ × ℝ) (hq : q ∈ halfPlane) : DifferentiableAt ℝ w q :=
    (hw.contDiffAt (isOpen_halfPlane.mem_nhds hq)).differentiableAt one_ne_zero
  have hvd (n : ℕ) (q : ℝ × ℝ) (hq : q ∈ halfPlane) (e : ℝ × ℝ) :
      fderiv ℝ (fun q : ℝ × ℝ => BoxIdentity.step (n * q.2) * w q) q e =
        BoxIdentity.step (n * q.2) * fderiv ℝ w q e + deriv BoxIdentity.step (n * q.2) * n * (e.2 * w q) := by
    rw [show fderiv ℝ (fun q : ℝ × ℝ => BoxIdentity.step (n * q.2) * w q) q = _ from
      ((hstepd n q).mul (hwd q hq).hasFDerivAt).fderiv]
    simp
    ring
  obtain ⟨K₁, hK0, hK1⟩ := BoxIdentity.exists_deriv_step_le
  have hsm (n : ℕ) : Continuous fun q : ℝ × ℝ => BoxIdentity.step (n * q.2) := (hstep n).continuous
  have hdm (n : ℕ) : Continuous fun q : ℝ × ℝ => deriv BoxIdentity.step (n * q.2) * n :=
    ((BoxIdentity.step_contDiff.continuous_deriv le_rfl).comp (continuous_const.mul continuous_snd)).mul_const _
  have hbs {G : ℝ × ℝ → ℝ} (hG : IntegrableOn G halfPlane) (n : ℕ) :
      IntegrableOn (fun q => BoxIdentity.step (n * q.2) * G q) halfPlane := by
    refine Integrable.bdd_mul (c := 1) hG (hsm n).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (BoxIdentity.step_nonneg _)]
    exact BoxIdentity.step_le_one _
  have hbd (n : ℕ) : IntegrableOn (fun q => deriv BoxIdentity.step (n * q.2) * n * (h q * w q)) halfPlane := by
    refine Integrable.bdd_mul (c := K₁ * n) h3 (hdm n).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n)]
    exact mul_le_mul_of_nonneg_right (hK1 _) n.cast_nonneg
  -- the identity with the cutoff at the photosphere
  have hid (n : ℕ) (hn : 1 ≤ n) : (∫ q in halfPlane, BoxIdentity.step (n * q.2) * (f q * fderiv ℝ w q (1, 0))) +
      (∫ q in halfPlane, BoxIdentity.step (n * q.2) * (h q * fderiv ℝ w q (0, 1))) +
      ∫ q in halfPlane, deriv BoxIdentity.step (n * q.2) * n * (h q * w q) = 0 := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    let S : Set (ℝ × ℝ) := {q | 1 ≤ n * q.2} ∩ Metric.closedBall 0 R
    have hSc : IsClosed {q : ℝ × ℝ | 1 ≤ n * q.2} := isClosed_le continuous_const (continuous_const.mul continuous_snd)
    have hS : IsCompact S := (isCompact_closedBall (0 : ℝ × ℝ) R).inter_left hSc
    have hSs : S ⊆ halfPlane := fun q hq => by
      have h1 : 1 ≤ n * q.2 := hq.1
      exact pos_of_mul_pos_right (by linarith) hn0.le
    have hz (q : ℝ × ℝ) (hq : q ∉ S) : BoxIdentity.step (n * q.2) * w q = 0 := by
      by_cases h1 : 1 ≤ n * q.2
      · have : R ≤ ‖q‖ := by
          by_contra hlt
          exact hq ⟨h1, by simpa using (not_le.1 hlt).le⟩
        simp [hR q this]
      · simp [BoxIdentity.step_of_le_one (not_le.1 h1).le]
    have hcd : ContDiff ℝ 1 fun q : ℝ × ℝ => BoxIdentity.step (n * q.2) * w q := by
      rw [contDiff_iff_contDiffAt]
      intro q
      by_cases hq : q ∈ halfPlane
      · exact (hstep n).contDiffAt.mul (hw.contDiffAt (isOpen_halfPlane.mem_nhds hq))
      · have : (fun q : ℝ × ℝ => BoxIdentity.step (n * q.2) * w q) =ᶠ[𝓝 q] fun _ => 0 := by
          have hlt : n * q.2 < 1 := by
            have : q.2 ≤ 0 := not_lt.1 hq
            linarith [mul_nonpos_of_nonneg_of_nonpos hn0.le this]
          filter_upwards [(isOpen_lt (continuous_const.mul continuous_snd) continuous_const).mem_nhds hlt] with x hx
          have hx' : n * x.2 < 1 := hx
          simp [BoxIdentity.step_of_le_one hx'.le]
        exact contDiffAt_const.congr_of_eventuallyEq this
    have hv := hdiv _ hcd (HasCompactSupport.intro hS hz)
      ((closure_minimal (fun r hr => by_contra fun h => (Function.mem_support.1 hr) (hz r h)) hS.isClosed).trans hSs)
    have e1 : ∫ q in halfPlane, f q * fderiv ℝ (fun q : ℝ × ℝ => BoxIdentity.step (n * q.2) * w q) q (1, 0) =
        ∫ q in halfPlane, BoxIdentity.step (n * q.2) * (f q * fderiv ℝ w q (1, 0)) := by
      refine setIntegral_congr_fun measurableSet_halfPlane fun q hq => ?_
      simp only [hvd n q hq]
      ring
    have e2 : ∫ q in halfPlane, h q * fderiv ℝ (fun q : ℝ × ℝ => BoxIdentity.step (n * q.2) * w q) q (0, 1) =
        (∫ q in halfPlane, BoxIdentity.step (n * q.2) * (h q * fderiv ℝ w q (0, 1))) +
          ∫ q in halfPlane, deriv BoxIdentity.step (n * q.2) * n * (h q * w q) := by
      rw [← integral_add (hbs h2 n) (hbd n)]
      refine setIntegral_congr_fun measurableSet_halfPlane fun q hq => ?_
      simp only [hvd n q hq]
      ring
    rwa [e1, e2, ← add_assoc] at hv
  -- the limits
  have hlim {G : ℝ × ℝ → ℝ} (hG : IntegrableOn G halfPlane) :
      Tendsto (fun n : ℕ => ∫ q in halfPlane, BoxIdentity.step (n * q.2) * G q) atTop (𝓝 (∫ q in halfPlane, G q)) := by
    refine tendsto_integral_of_dominated_convergence (fun q => ‖G q‖)
      (fun n => (hbs hG n).aestronglyMeasurable) hG.norm (fun n => Eventually.of_forall fun q => ?_)
      ((ae_restrict_iff' measurableSet_halfPlane).2 (Eventually.of_forall fun q hq => ?_))
    · rw [norm_mul, Real.norm_eq_abs (BoxIdentity.step _), abs_of_nonneg (BoxIdentity.step_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (BoxIdentity.step_le_one _)
    · refine tendsto_const_nhds.congr' ?_
      have hq2 : 0 < q.2 := hq
      obtain ⟨N, hN⟩ := exists_nat_ge (2 / q.2)
      filter_upwards [eventually_ge_atTop N] with n hn
      have : 2 / q.2 ≤ n := hN.trans (by exact_mod_cast hn)
      rw [div_le_iff₀ hq2] at this
      simp [BoxIdentity.step_of_two_le this]
  have hbot : Tendsto (fun n : ℕ => ∫ q in halfPlane, deriv BoxIdentity.step (n * q.2) * n * (h q * w q)) atTop (𝓝 L) := by
    have hIoo : Ioo (0 : ℝ) 1 ⊆ Ioi 0 := fun z hz => hz.1
    have ht := BoxIdentity.tendsto_step_integral zero_lt_one
      ((slice_integral h3).2.1.mono_set hIoo) hL
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    rw [(slice_integral (hbd n)).2.2]
    symm
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hIoo]
    · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [(hderiv n z).deriv, ← integral_const_mul]
    · intro z hz
      have hz1 : 1 ≤ z := by
        by_contra hlt
        exact hz.2 ⟨hz.1, not_le.1 hlt⟩
      have : 2 < (n : ℝ) * z := by nlinarith
      simp [BoxIdentity.deriv_step_of_two_lt this]
  have hall := ((hlim h1).add (hlim h2)).add hbot
  have h0 : (∫ q in halfPlane, f q * fderiv ℝ w q (1, 0)) + (∫ q in halfPlane, h q * fderiv ℝ w q (0, 1)) + L = 0 := by
    refine tendsto_nhds_unique hall (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn using (hid n hn).symm
  linarith

/-! ## Limits of integrals -/

theorem integrable_mul_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α} {m c : α → ℝ} {K : ℝ} (hm : Integrable m μ)
    (hc : AEStronglyMeasurable c μ) (hK : ∀ x, |c x| ≤ K) : Integrable (fun x => m x * c x) μ :=
  (Integrable.bdd_mul (c := K) hm hc (Eventually.of_forall hK)).congr (Eventually.of_forall fun _ => mul_comm _ _)

theorem tendsto_mul_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α} {m c₀ : α → ℝ} {c : ℕ → α → ℝ} {K : ℝ}
    (hm : Integrable m μ) (hc : ∀ n, 1 ≤ n → AEStronglyMeasurable (c n) μ) (hK : ∀ n, 1 ≤ n → ∀ x, |c n x| ≤ K)
    (hl : ∀ x, Tendsto (fun n => c n x) atTop (𝓝 (c₀ x))) :
    Tendsto (fun n => ∫ x, m x * c n x ∂μ) atTop (𝓝 (∫ x, m x * c₀ x ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖m x‖ * K) ?_ ?_ (hm.norm.mul_const K)
    (Eventually.of_forall fun x => (hl x).const_mul _)
  · filter_upwards [eventually_ge_atTop 1] with n hn using hm.aestronglyMeasurable.mul (hc n hn)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hK n hn x) (norm_nonneg _)

theorem ofReal_sq_eq (t : ℝ) : ENNReal.ofReal (t ^ 2) = ‖t‖ₑ ^ (2 : ℝ) := by
  rw [ENNReal.rpow_two, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- The integral of a product tends to zero if one factor tends to zero in `L²` and the other one is bounded in `L²`. -/
theorem tendsto_integral_mul_zero {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι} {h w : ι → α → ℝ}
    {A : ENNReal} (hA : A ≠ ⊤) (hhm : ∀ᶠ i in l, AEStronglyMeasurable (h i) μ) (hwm : ∀ᶠ i in l, AEStronglyMeasurable (w i) μ)
    (hw : ∀ᶠ i in l, ∫⁻ x, ENNReal.ofReal (w i x ^ 2) ∂μ ≤ A)
    (hh : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (h i x ^ 2) ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, h i x * w i x ∂μ) l (𝓝 0) := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : Tendsto (fun i => (∫⁻ x, ENNReal.ofReal (h i x ^ 2) ∂μ) ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ)) l (𝓝 0) := by
    have h2 := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0 |>.comp hh
    rw [ENNReal.zero_rpow_of_pos hhalf] at h2
    have h3 := ENNReal.Tendsto.mul_const (b := A ^ (1 / 2 : ℝ)) h2
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg hhalf.le hA))
    simpa using h3
  rw [tendsto_zero_iff_enorm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun i => zero_le) ?_
  filter_upwards [hhm, hwm, hw] with i h1 h2 h3
  calc ‖∫ x, h i x * w i x ∂μ‖ₑ ≤ ∫⁻ x, ‖h i x * w i x‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ x, ((fun x => ‖h i x‖ₑ) * fun x => ‖w i x‖ₑ) x ∂μ := lintegral_congr fun x => enorm_mul _ _
    _ ≤ (∫⁻ x, ‖h i x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, ‖w i x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two h1.enorm h2.enorm
    _ ≤ _ := by
      simp only [ofReal_sq_eq] at h3 ⊢
      gcongr

/-- The products of the components converge in `L¹` if the fields converge in `L²`. -/
theorem tendsto_products {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι} {F : ι → α → Vec3} {F₀ : α → Vec3}
    (h₀ : MemLp F₀ 2 μ) (h : Tendsto (fun z => ∫⁻ s, ENNReal.ofReal (eucl (F z s - F₀ s) ^ 2) ∂μ) l (𝓝 0)) (i j : Fin 3) :
    Tendsto (fun z => ∫⁻ s, ENNReal.ofReal |F z s i * F z s j - F₀ s i * F₀ s j| ∂μ) l (𝓝 0) := by
  have hfin : ∫⁻ s, ENNReal.ofReal (eucl (F₀ s) ^ 2) ∂μ ≠ ⊤ :=
    ((Trace.lintegral_eucl_le F₀).trans_lt
      (ENNReal.mul_lt_top (by norm_num) (ENNReal.pow_lt_top h₀.eLpNorm_lt_top))).ne
  have hm : AEMeasurable (fun s => ENNReal.ofReal (eucl (F₀ s) ^ 2)) μ :=
    ((PotentialField.euclContinuous.comp_aestronglyMeasurable h₀.aestronglyMeasurable).pow 2).aemeasurable.ennreal_ofReal
  have hle (ε : ℝ) (hε : 0 < ε) (z : ι) :
      ∫⁻ s, ENNReal.ofReal |F z s i * F z s j - F₀ s i * F₀ s j| ∂μ ≤
        ENNReal.ofReal ε * (∫⁻ s, ENNReal.ofReal (eucl (F₀ s) ^ 2) ∂μ) +
          ENNReal.ofReal (1 + 1 / ε) * ∫⁻ s, ENNReal.ofReal (eucl (F z s - F₀ s) ^ 2) ∂μ := by
    calc
      _ ≤ ∫⁻ s, (ENNReal.ofReal ε * ENNReal.ofReal (eucl (F₀ s) ^ 2) +
          ENNReal.ofReal (1 + 1 / ε) * ENNReal.ofReal (eucl (F z s - F₀ s) ^ 2)) ∂μ := by
        refine lintegral_mono fun s => ?_
        rw [← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (WeakIdentity.product_diff_le _ _ hε i j)
      _ = _ := by
        rw [lintegral_add_left' (hm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  set A := ∫⁻ s, ENNReal.ofReal (eucl (F₀ s) ^ 2) ∂μ with hA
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
      ENNReal.ofReal (1 + 1 / ε) * ∫⁻ s, ENNReal.ofReal (eucl (F z s - F₀ s) ^ 2) ∂μ) l
      (𝓝 (ENNReal.ofReal ε * A)) := by
    have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 + 1 / ε)) h (Or.inr ENNReal.ofReal_ne_top)
    simpa using tendsto_const_nhds.add h1
  filter_upwards [ht.eventually (gt_mem_nhds hεA)] with z hz
  exact (hle ε hε z).trans hz.le

/-- A function with an integrable boundary value: the product with a bounded continuous function has the product as boundary
value. -/
theorem tendsto_bottom {m u : ℝ × ℝ → ℝ} {m₀ : ℝ → ℝ} {K : ℝ} (hm : IntegrableOn m halfPlane) (hu : Continuous u)
    (hK : ∀ q, |u q| ≤ K) (h₀ : Integrable m₀)
    (ht : Tendsto (fun z => ∫⁻ x, ENNReal.ofReal |m (x, z) - m₀ x|) toPhotosphere (𝓝 0)) :
    Tendsto (fun z => ∫ x, m (x, z) * u (x, z)) toPhotosphere (𝓝 (∫ x, m₀ x * u (x, 0))) := by
  have hsec : ∀ᶠ z in toPhotosphere, Integrable fun x => m (x, z) := eventually_of_ae_Ioi (slice_integral hm).1
  have hsm (z : ℝ) : Continuous fun x : ℝ => u (x, z) := hu.comp (continuous_id.prodMk continuous_const)
  have hlim1 : Tendsto (fun z => ∫ x, m₀ x * u (x, z)) toPhotosphere (𝓝 (∫ x, m₀ x * u (x, 0))) := by
    refine Tendsto.mono_left ?_ inf_le_left
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖m₀ x‖ * K)
      (Eventually.of_forall fun z => h₀.aestronglyMeasurable.mul (hsm z).aestronglyMeasurable)
      (Eventually.of_forall fun z => Eventually.of_forall fun _ => ?_)
      (h₀.norm.mul_const K) (Eventually.of_forall fun x => ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hK _) (norm_nonneg _)
    · have hc : Continuous fun z : ℝ => u (x, z) := hu.comp (continuous_const.prodMk continuous_id)
      exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul _
  have hlim2 : Tendsto (fun z => ∫ x, (m (x, z) - m₀ x) * u (x, z)) toPhotosphere (𝓝 0) := by
    have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    have hr' := hr.mul_const K
    simp only [ENNReal.toReal_zero, zero_mul] at hr'
    refine squeeze_zero_norm' ?_ hr'
    filter_upwards [hsec] with z hz
    have hd : Integrable fun x => |m (x, z) - m₀ x| := (hz.sub h₀).abs
    have he : (∫⁻ x, ENNReal.ofReal |m (x, z) - m₀ x|).toReal = ∫ x, |m (x, z) - m₀ x| :=
      (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun s => abs_nonneg _) hd.aestronglyMeasurable).symm
    simp only [Function.comp_apply, he]
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (hd.mul_const K) (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hK _) (norm_nonneg _)
  have hsum := hlim2.add hlim1
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [hsec] with z hz
  have hd : Integrable fun x => m (x, z) - m₀ x := hz.sub h₀
  rw [← integral_add (integrable_mul_bounded hd (hsm z).aestronglyMeasurable fun x => hK _)
    (integrable_mul_bounded h₀ (hsm z).aestronglyMeasurable fun x => hK _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  ring

/-! ## The arcade -/

theorem dot_eq_eucl (v : Vec3) : eucl v ^ 2 = v ⬝ᵥ v := Real.sq_sqrt (dotSelfNN v)

/-- The boundary values of an arcade with finite energy are square-integrable. -/
theorem memLp_trace (h : IsArcade g b p ρ b₀) : MemLp b₀ 2 volume := by
  have h1 := h.trace.eventually (gt_mem_nhds zero_lt_one)
  have h2 : ∀ᶠ z in toPhotosphere, Integrable fun x => b (x, z) ⬝ᵥ b (x, z) :=
    eventually_of_ae_Ioi (slice_integral h.finite_energy).1
  obtain ⟨z, hz1, hz2, hz3⟩ := (h1.and (h2.and (slice_measurable h.measurable))).exists
  have hb : MemLp (fun x => b (x, z)) 2 volume := WeakIdentity.memLp_of_dot hz3 hz2
  have hdm : AEStronglyMeasurable (fun x => b (x, z) - b₀ x) volume := hz3.sub h.trace_measurable
  have hd : MemLp (fun x => b (x, z) - b₀ x) 2 volume := by
    refine WeakIdentity.memLp_of_dot hdm ⟨?_, ?_⟩
    · exact (continuous_id.dotProduct continuous_id).comp_aestronglyMeasurable hdm
    · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => dotSelfNN _)]
      simp only [dot_eq_eucl] at hz1
      exact hz1.trans ENNReal.one_lt_top
  have := hb.sub hd
  refine this.congr_norm h.trace_measurable (Eventually.of_forall fun x => ?_)
  simp

theorem memLp_arcade (h : IsArcade g b p ρ b₀) : MemLp b 2 (volume.restrict halfPlane) :=
  WeakIdentity.memLp_of_dot h.measurable h.finite_energy

/-- The balance of the `y` component in the half-plane. -/
theorem torque_weak (h : IsArcade g b p ρ b₀) {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v)
    (hs : tsupport v ⊆ halfPlane) :
    (∫ q in halfPlane, b q 0 * b q 1 * fderiv ℝ v q (1, 0)) + ∫ q in halfPlane, b q 1 * b q 2 * fderiv ℝ v q (0, 1) = 0 := by
  let V : ℝ × ℝ → Vec3 := fun q j => maxwellStress (b q) 1 j - p q * (1 : Mat3) 1 j
  have hV : WeakDivFree corona (extrude V) := by
    intro φ hφ hφc hφs
    have h1 := h.mhs.balanced.balance (fun r => φ r • (Pi.single 1 1 : Vec3)) (hφ.smul contDiff_const) hφc.smul_right
      ((tsupport_smul_subset_left _ _).trans hφs)
    have h2 (r : Vec3) : ((extrude ρ r * g (r 2)) • zhat) ⬝ᵥ (φ r • (Pi.single 1 1 : Vec3)) = 0 := by
      simp [zhat, dotProduct, Fin.sum_univ_three]
    simp only [h2, integral_zero, neg_zero] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    have h3 (i j : Fin 3) : pd (fun r => φ r • (Pi.single 1 1 : Vec3)) r i j =
        fderiv ℝ φ r (Pi.single j 1) * (Pi.single 1 1 : Vec3) i := by
      rw [pd, fderiv_smul_const (hφ.differentiable one_ne_zero r)]
      simp
    simp only [h3, frob, Fin.sum_univ_three, V, extrude, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    simp
  have hl (j : Fin 3) (K : Set Vec3) (hK : IsCompact K) (hKs : K ⊆ corona) : IntegrableOn (fun r => extrude V r j) K :=
    ((h.mhs.balanced.stress 1 j).integrableOn_compact_subset hKs hK).sub
      ((h.mhs.balanced.pressure.integrableOn_compact_subset hKs hK).mul_const _)
  have h1 := planar_weak hV hl hv hc hs
  have e0 (q : ℝ × ℝ) : V q 0 * fderiv ℝ v q (1, 0) = 1 / (4 * π) * (b q 0 * b q 1 * fderiv ℝ v q (1, 0)) := by
    simp [V, maxwellStress, vecMulVec_apply]
    ring
  have e2 (q : ℝ × ℝ) : V q 2 * fderiv ℝ v q (0, 1) = 1 / (4 * π) * (b q 1 * b q 2 * fderiv ℝ v q (0, 1)) := by
    simp [V, maxwellStress, vecMulVec_apply]
    ring
  simp only [e0, e2, integral_const_mul, ← mul_add] at h1
  exact (mul_eq_zero.1 h1).resolve_left (by positivity)

/-- The primitive `G(x) = -∫_x^∞ g` of a continuous function with compact support. -/
theorem primitive_right {k : ℝ → ℝ} (hk : Continuous k) (hc : HasCompactSupport k) :
    let G : ℝ → ℝ := fun x => -∫ y in Ioi x, k y
    (∀ x, HasDerivAt G (k x) x) ∧ ∀ x, |G x| ≤ ∫ y, ‖k y‖ := by
  intro G
  have hi : Integrable k := hk.integrable_of_hasCompactSupport hc
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have h1 : G = fun x => (∫ y in (0 : ℝ)..x, k y) - ∫ y in Ioi 0, k y := by
      funext x
      rw [← intervalIntegral.integral_interval_add_Ioi (a := 0) (b := x) hi.integrableOn hi.integrableOn]
      simp [G]
    rw [h1]
    exact (hk.integral_hasStrictDerivAt 0 x).hasDerivAt.sub_const _
  · simp only [G, abs_neg]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral hi.norm (Eventually.of_forall fun y => norm_nonneg _))

/-- Integration by parts for the primitive from the right. -/
theorem integral_primitive {u k : ℝ → ℝ} (hu : Integrable u) (hk : Integrable k) :
    ∫ x, u x * ∫ y in Ioi x, k y = ∫ y, k y * ∫ x in Iic y, u x := by
  let S : Set (ℝ × ℝ) := {w | w.1 < w.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_fst measurable_snd
  have hint : Integrable (Function.uncurry fun x y => S.indicator (fun w : ℝ × ℝ => u w.1 * k w.2) (x, y))
      ((volume : Measure ℝ).prod volume) := (hu.mul_prod hk).indicator hS
  have h := integral_integral_swap hint
  have e1 (x : ℝ) : ∫ y, S.indicator (fun w : ℝ × ℝ => u w.1 * k w.2) (x, y) = u x * ∫ y in Ioi x, k y := by
    rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi]
    rfl
  have e2 (y : ℝ) : ∫ x, S.indicator (fun w : ℝ × ℝ => u w.1 * k w.2) (x, y) = k y * ∫ x in Iic y, u x := by
    rw [integral_Iic_eq_integral_Iio, ← integral_const_mul, ← integral_indicator measurableSet_Iio]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [indicator, S, mem_ofPred_eq, mem_Iio]
    split
    · ring
    · rfl
  simp only [e1, e2] at h
  exact h

/-- The torque in the weak form: the test function depends on `x` only. -/
theorem torque_test (h : IsArcade g b p ρ b₀) {k : ℝ → ℝ} (hk : Continuous k) (hc : HasCompactSupport k) :
    ∫ q in halfPlane, b q 0 * b q 1 * k q.1 = ∫ x, b₀ x 1 * b₀ x 2 * ∫ y in Ioi x, k y := by
  have hb := memLp_arcade h
  have hb0 := memLp_trace h
  have hf : IntegrableOn (fun q => b q 0 * b q 1) halfPlane := WeakIdentity.integrable_coord_mul hb hb 0 1
  have hh : IntegrableOn (fun q => b q 1 * b q 2) halfPlane := WeakIdentity.integrable_coord_mul hb hb 1 2
  have hu : Integrable fun x => b₀ x 1 * b₀ x 2 := WeakIdentity.integrable_coord_mul hb0 hb0 1 2
  have ht := tendsto_products (l := toPhotosphere) (F := fun z x => b (x, z)) hb0 h.trace 1 2
  obtain ⟨hG, hGA⟩ := primitive_right hk hc
  set G : ℝ → ℝ := fun x => -∫ y in Ioi x, k y with hGdef
  set A : ℝ := ∫ y, ‖k y‖ with hA
  have hA0 : 0 ≤ A := integral_nonneg fun y => norm_nonneg _
  obtain ⟨M, hM⟩ := hk.bounded_above_of_compact_support hc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hGc : ContDiff ℝ 1 G := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (hG x).differentiableAt, ?_⟩
    rw [show deriv G = k from funext fun x => (hG x).deriv]
    exact hk
  obtain ⟨C, hC0, η, hη⟩ := exists_cutoff
  let w : ℕ → ℝ × ℝ → ℝ := fun n q => η n q * G q.1
  have hw (n : ℕ) (hn : 1 ≤ n) : ContDiff ℝ 1 (w n) := (hη n hn).1.mul (hGc.comp contDiff_fst)
  have hwd (n : ℕ) (hn : 1 ≤ n) (q e : ℝ × ℝ) :
      fderiv ℝ (w n) q e = fderiv ℝ (η n) q e * G q.1 + η n q * (k q.1 * e.1) := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => G q.1) (k q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
      HasDerivAt.comp_hasFDerivAt (f := fun q : ℝ × ℝ => q.1) q (hG q.1) hasFDerivAt_fst
    rw [show fderiv ℝ (w n) q = _ from ((((hη n hn).1.differentiable one_ne_zero q).hasFDerivAt).mul h1).fderiv]
    simp
    ring
  have hηe (n : ℕ) (hn : 1 ≤ n) (q e : ℝ × ℝ) (he : ‖e‖ = 1) : |fderiv ℝ (η n) q e| ≤ C := by
    have h1 := (fderiv ℝ (η n) q).le_opNorm e
    rw [he, mul_one] at h1
    refine h1.trans (((hη n hn).2.2.2.2.2.1 q).trans (div_le_self hC0 (by exact_mod_cast hn)))
  have hη1 (n : ℕ) (hn : 1 ≤ n) (q : ℝ × ℝ) : |η n q| ≤ 1 := by
    rw [abs_of_nonneg ((hη n hn).2.1 q)]
    exact (hη n hn).2.2.1 q
  have he1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have he2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have hc1 (n : ℕ) (hn : 1 ≤ n) (q : ℝ × ℝ) : |fderiv ℝ (w n) q (1, 0)| ≤ C * A + 1 * M := by
    rw [hwd n hn]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul (hηe n hn q _ he1) (hGA _) (abs_nonneg _) hC0
    · rw [abs_mul, mul_one]
      exact mul_le_mul (hη1 n hn q) (hM _) (abs_nonneg _) zero_le_one
  have hc2 (n : ℕ) (hn : 1 ≤ n) (q : ℝ × ℝ) : |fderiv ℝ (w n) q (0, 1)| ≤ C * A := by
    rw [hwd n hn]
    simp only [mul_zero, add_zero]
    rw [abs_mul]
    exact mul_le_mul (hηe n hn q _ he2) (hGA _) (abs_nonneg _) hC0
  have hwK (n : ℕ) (hn : 1 ≤ n) (q : ℝ × ℝ) : |w n q| ≤ A := by
    simp only [w, abs_mul]
    exact (mul_le_mul (hη1 n hn q) (hGA _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hm (n : ℕ) (hn : 1 ≤ n) (e : ℝ × ℝ) : Continuous fun q => fderiv ℝ (w n) q e :=
    ((hw n hn).continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- the identity with a cutoff at infinity
  have hid (n : ℕ) (hn : 1 ≤ n) : (∫ q in halfPlane, b q 0 * b q 1 * fderiv ℝ (w n) q (1, 0)) +
      ∫ q in halfPlane, b q 1 * b q 2 * fderiv ℝ (w n) q (0, 1) = -∫ x, b₀ x 1 * b₀ x 2 * w n (x, 0) := by
    refine green (R := 2 * n) (fun v hv hvc hvs => torque_weak h hv hvc hvs) (hw n hn).contDiffOn (fun q hq => ?_)
      (integrable_mul_bounded hf (hm n hn _).aestronglyMeasurable (hc1 n hn))
      (integrable_mul_bounded hh (hm n hn _).aestronglyMeasurable (hc2 n hn))
      (integrable_mul_bounded hh (hw n hn).continuous.aestronglyMeasurable (hwK n hn))
      (tendsto_bottom hh (hw n hn).continuous (hwK n hn) hu ht)
    simp [w, (hη n hn).2.2.2.2.1 q hq]
  have hev (q : ℝ × ℝ) : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ ‖q‖ < n := by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖q‖
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    exact ⟨(le_max_right _ _).trans hn, hN.trans_le (by exact_mod_cast (le_max_left _ _).trans hn)⟩
  have hl1 (q : ℝ × ℝ) : Tendsto (fun n => fderiv ℝ (w n) q (1, 0)) atTop (𝓝 (k q.1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev q] with n hn
    rw [hwd n hn.1, (hη n hn.1).2.2.2.2.2.2.1 q hn.2, (hη n hn.1).2.2.2.1 q hn.2.le]
    simp
  have hl2 (q : ℝ × ℝ) : Tendsto (fun n => fderiv ℝ (w n) q (0, 1)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev q] with n hn
    rw [hwd n hn.1, (hη n hn.1).2.2.2.2.2.2.1 q hn.2]
    simp
  have hl3 (x : ℝ) : Tendsto (fun n => w n (x, 0)) atTop (𝓝 (G x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev (x, 0)] with n hn
    simp [w, (hη n hn.1).2.2.2.1 _ hn.2.le]
  have t1 := tendsto_mul_bounded hf (fun n hn => (hm n hn (1, 0)).aestronglyMeasurable) hc1 hl1
  have t2 := tendsto_mul_bounded hh (fun n hn => (hm n hn (0, 1)).aestronglyMeasurable) hc2 hl2
  have t3 := tendsto_mul_bounded hu (c := fun n x => w n (x, 0)) (fun n hn =>
    ((hw n hn).continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable) (fun n hn x => hwK n hn _) hl3
  have hfin := tendsto_nhds_unique ((t1.add t2).congr' (by
    filter_upwards [eventually_ge_atTop 1] with n hn using hid n hn)) t3.neg
  simp only [mul_zero, integral_zero, add_zero] at hfin
  rw [hfin, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [hGdef]

end ArcadeBound

/-- The balance of the `y` component: the torque to the left of `x` is the integral of the stress over the vertical line. -/
theorem IsArcade.torque_eq (h : IsArcade g b p ρ b₀) :
    ∀ᵐ x, ∫ y in Iic x, b₀ y 1 * b₀ y 2 = ∫ z in Ioi (0 : ℝ), b (x, z) 0 * b (x, z) 1 := by
  have hb := ArcadeBound.memLp_arcade h
  have hb0 := ArcadeBound.memLp_trace h
  have hf : IntegrableOn (fun q => b q 0 * b q 1) halfPlane := WeakIdentity.integrable_coord_mul hb hb 0 1
  have hu : Integrable fun x => b₀ x 1 * b₀ x 2 := WeakIdentity.integrable_coord_mul hb0 hb0 1 2
  have hU : Continuous fun x => ∫ y in Iic x, b₀ y 1 * b₀ y 2 := by
    have : (fun x => ∫ y in Iic x, b₀ y 1 * b₀ y 2) =
        fun x => (∫ y in (0 : ℝ)..x, b₀ y 1 * b₀ y 2) + ∫ y in Iic 0, b₀ y 1 * b₀ y 2 := by
      funext x
      rw [← intervalIntegral.integral_Iic_sub_Iic hu.integrableOn hu.integrableOn]
      ring
    rw [this]
    exact (hu.continuous_primitive 0).add continuous_const
  refine ae_eq_of_integral_contDiff_smul_eq hU.locallyIntegrable (ArcadeBound.column_integral hf).1.locallyIntegrable
    fun k hk hkc => ?_
  have hki : Integrable k := hk.continuous.integrable_of_hasCompactSupport hkc
  obtain ⟨M, hM⟩ := hk.continuous.bounded_above_of_compact_support hkc
  have h1 := ArcadeBound.torque_test h hk.continuous hkc
  rw [ArcadeBound.integral_primitive hu hki] at h1
  have h2 : IntegrableOn (fun q : ℝ × ℝ => b q 0 * b q 1 * k q.1) halfPlane :=
    ArcadeBound.integrable_mul_bounded hf (hk.continuous.comp continuous_fst).aestronglyMeasurable fun q => hM q.1
  simp only [smul_eq_mul]
  rw [← h1, (ArcadeBound.column_integral h2).2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [integral_mul_const]
  ring

namespace ArcadeBound

/-! ## The potential field and the field without divergence -/

theorem continuousOn_potential (hP : IsArcadePotential P b₀) : ContinuousOn P halfPlane := by
  obtain ⟨χ, hχ, hPχ⟩ := hP.gradient
  have hd : ContinuousOn (fderiv ℝ χ) halfPlane := hχ.continuousOn_fderiv_of_isOpen isOpen_halfPlane le_rfl
  refine ContinuousOn.congr (f := fun q => -![fderiv ℝ χ q (1, 0), 0, fderiv ℝ χ q (0, 1)]) ?_ hPχ
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact (hd.clm_apply continuousOn_const).neg
  · simpa using continuousOn_const
  · exact (hd.clm_apply continuousOn_const).neg

theorem memLp_potential (hP : IsArcadePotential P b₀) : MemLp P 2 (volume.restrict halfPlane) :=
  WeakIdentity.memLp_of_dot ((continuousOn_potential hP).aestronglyMeasurable measurableSet_halfPlane) hP.finite_energy

theorem potential_one (hP : IsArcadePotential P b₀) {q : ℝ × ℝ} (hq : q ∈ halfPlane) : P q 1 = 0 := by
  obtain ⟨χ, _, hPχ⟩ := hP.gradient
  simp [hPχ q hq]

/-- The field of an arcade is free of divergence in the half-plane. -/
theorem arcade_weak (h : IsArcade g b p ρ b₀) {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v)
    (hs : tsupport v ⊆ halfPlane) :
    (∫ q in halfPlane, b q 0 * fderiv ℝ v q (1, 0)) + ∫ q in halfPlane, b q 2 * fderiv ℝ v q (0, 1) = 0 := by
  refine planar_weak h.mhs.divFree (fun j K hK hKs => ?_) hv hc hs
  have hst (i : Fin 3) : IntegrableOn (fun r => maxwellStress (extrude b r) i i) K :=
    (h.mhs.balanced.stress i i).integrableOn_compact_subset hKs hK
  have hsq : IntegrableOn (fun r => 1 + -(8 * π) * (maxwellStress (extrude b r) 0 0 + maxwellStress (extrude b r) 1 1 +
      maxwellStress (extrude b r) 2 2)) K :=
    (integrableOn_const hK.measure_lt_top.ne).add (((hst 0).add (hst 1)).add (hst 2) |>.const_mul _)
  have hm : AEStronglyMeasurable (fun r => extrude b r j) (volume.restrict K) :=
    (continuous_apply j).comp_aestronglyMeasurable (h.mhs.measurable.mono_measure (Measure.restrict_mono hKs le_rfl))
  refine Integrable.mono' hsq hm (Eventually.of_forall fun r => ?_)
  have e : -(8 * π) * (maxwellStress (extrude b r) 0 0 + maxwellStress (extrude b r) 1 1 +
      maxwellStress (extrude b r) 2 2) = extrude b r ⬝ᵥ extrude b r := by
    simp only [maxwellStress, Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, Matrix.one_apply_eq, smul_eq_mul,
      dotProduct, Fin.sum_univ_three]
    field_simp
    ring
  have h2 : extrude b r j ^ 2 ≤ extrude b r ⬝ᵥ extrude b r := by
    rw [pow_two]
    exact Finset.single_le_sum (f := fun i => extrude b r i * extrude b r i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ j)
  rw [e, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (extrude b r j - 1), sq_nonneg (extrude b r j + 1)]

/-- The potential field is free of divergence in the half-plane. -/
theorem potential_weak (hP : IsArcadePotential P b₀) {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v)
    (hs : tsupport v ⊆ halfPlane) :
    (∫ q in halfPlane, P q 0 * fderiv ℝ v q (1, 0)) + ∫ q in halfPlane, P q 2 * fderiv ℝ v q (0, 1) = 0 := by
  refine planar_weak hP.divFree (fun j K hK hKs => ?_) hv hc hs
  have h1 : ContinuousOn (fun r => extrude P r j) K := by
    have h2 : Continuous fun r : Vec3 => (r 0, r 2) := (continuous_apply 0).prodMk (continuous_apply 2)
    exact (continuous_apply j).comp_continuousOn ((continuousOn_potential hP).comp h2.continuousOn fun r hr => hKs hr)
  exact h1.integrableOn_compact hK

/-- The components along `x` and `z` of the difference of the two fields. -/
theorem difference_weak (h : IsArcade g b p ρ b₀) (hP : IsArcadePotential P b₀) {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 v)
    (hc : HasCompactSupport v) (hs : tsupport v ⊆ halfPlane) :
    (∫ q in halfPlane, (b q 0 - P q 0) * fderiv ℝ v q (1, 0)) +
      ∫ q in halfPlane, (b q 2 - P q 2) * fderiv ℝ v q (0, 1) = 0 := by
  have hv2 (e : ℝ × ℝ) : MemLp (fun q => fderiv ℝ v q e) 2 (volume.restrict halfPlane) := by
    have h1 : Continuous fun q => fderiv ℝ v q e := (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (h1.memLp_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) e)).restrict _
  have hbm (i : Fin 3) (e : ℝ × ℝ) : Integrable (fun q => b q i * fderiv ℝ v q e) (volume.restrict halfPlane) :=
    (WeakIdentity.memLp_coord (memLp_arcade h) i).integrable_mul (hv2 e)
  have hPm (i : Fin 3) (e : ℝ × ℝ) : Integrable (fun q => P q i * fderiv ℝ v q e) (volume.restrict halfPlane) :=
    (WeakIdentity.memLp_coord (memLp_potential hP) i).integrable_mul (hv2 e)
  simp only [sub_mul]
  rw [integral_sub (hbm 0 _) (hPm 0 _), integral_sub (hbm 2 _) (hPm 2 _)]
  linarith [arcade_weak h hv hc hs, potential_weak hP hv hc hs]

/-- The vertical component of the difference vanishes on the photosphere. -/
theorem difference_trace (h : IsArcade g b p ρ b₀) (hP : IsArcadePotential P b₀) :
    Tendsto (fun z => ∫⁻ x, ENNReal.ofReal ((b (x, z) 2 - P (x, z) 2) ^ 2)) toPhotosphere (𝓝 0) := by
  have h1 := (ENNReal.Tendsto.const_mul (a := 2) h.trace (Or.inr (by norm_num))).add
    (ENNReal.Tendsto.const_mul (a := 2) hP.trace (Or.inr (by norm_num)))
  simp only [mul_zero, add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun i => zero_le) ?_
  filter_upwards [slice_measurable h.measurable] with z hz
  have hm : AEMeasurable (fun x => 2 * ENNReal.ofReal (eucl (b (x, z) - b₀ x) ^ 2)) volume :=
    ((PotentialField.euclContinuous.comp_aestronglyMeasurable (hz.sub h.trace_measurable)).pow
      2).aemeasurable.ennreal_ofReal.const_mul _
  rw [← lintegral_const_mul' _ _ (by norm_num), ← lintegral_const_mul' _ _ (by norm_num), ← lintegral_add_left' hm]
  refine lintegral_mono fun x => ?_
  have e2 : (2 : ENNReal) = ENNReal.ofReal 2 := by simp
  rw [e2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (b (x, z) 2 - b₀ x 2) ^ 2 ≤ eucl (b (x, z) - b₀ x) ^ 2 := by
    rw [dot_eq_eucl, pow_two]
    exact Finset.single_le_sum (f := fun i => (b (x, z) - b₀ x) i * (b (x, z) - b₀ x) i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ 2)
  nlinarith [sq_nonneg (b (x, z) 2 - b₀ x 2 + (P (x, z) 2 - b₀ x 2))]

/-- The part of a square-integrable function outside a large ball is small. -/
theorem tendsto_tail {f : ℝ × ℝ → ℝ} {μ : Measure (ℝ × ℝ)} (hf : MemLp f 2 μ) :
    Tendsto (fun n : ℕ => ∫⁻ q, ENNReal.ofReal ((if (n : ℝ) ≤ ‖q‖ then f q else 0) ^ 2) ∂μ) atTop (𝓝 0) := by
  have h0 : (0 : ENNReal) = ∫⁻ _, 0 ∂μ := by simp
  rw [h0]
  have hfin : ∫⁻ q, ENNReal.ofReal (f q ^ 2) ∂μ ≠ ⊤ := by
    have := hf.integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal this (Eventually.of_forall fun q => sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  refine tendsto_lintegral_of_dominated_convergence' (fun q => ENNReal.ofReal (f q ^ 2)) (fun n => ?_)
    (fun n => Eventually.of_forall fun q => ?_) hfin (Eventually.of_forall fun q => ?_)
  · have : AEStronglyMeasurable (fun q => if (n : ℝ) ≤ ‖q‖ then f q else 0) μ :=
      hf.aestronglyMeasurable.indicator (s := {q | (n : ℝ) ≤ ‖q‖}) (measurableSet_le measurable_const measurable_norm)
    exact (this.pow 2).aemeasurable.ennreal_ofReal
  · refine ENNReal.ofReal_le_ofReal ?_
    split
    · exact le_rfl
    · rw [zero_pow two_ne_zero]
      exact sq_nonneg _
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖q‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have : ¬ (n : ℝ) ≤ ‖q‖ := not_le.2 (hN.trans_le (by exact_mod_cast hn))
    simp [this]

/-- The square of a function of size `K/n` on the ball of radius `2n` has a bounded integral. -/
theorem lintegral_cutoff_le {c : ℝ × ℝ → ℝ} {K : ℝ} {n : ℕ} (hn : 1 ≤ n) (hK : ∀ q, |c q| ≤ K / n)
    (h0 : ∀ q, 2 * n < ‖q‖ → c q = 0) (s : Set (ℝ × ℝ)) :
    ∫⁻ q in s, ENNReal.ofReal (c q ^ 2) ≤ ENNReal.ofReal (16 * K ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  calc ∫⁻ q in s, ENNReal.ofReal (c q ^ 2) ≤ ∫⁻ q, ENNReal.ofReal (c q ^ 2) := setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ q, (Metric.closedBall (0 : ℝ × ℝ) (2 * n)).indicator (fun _ => ENNReal.ofReal ((K / n) ^ 2)) q := by
      refine lintegral_mono fun q => ?_
      by_cases hq : q ∈ Metric.closedBall (0 : ℝ × ℝ) (2 * n)
      · rw [indicator_of_mem hq]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hK q) 2
      · rw [mem_closedBall_zero_iff, not_le] at hq
        simp [h0 q hq]
    _ = ENNReal.ofReal ((K / n) ^ 2) * volume (Metric.closedBall (0 : ℝ × ℝ) (2 * n)) := by
      rw [lintegral_indicator_const measurableSet_closedBall]
    _ = _ := by
      have hb : volume (Metric.closedBall (0 : ℝ × ℝ) (2 * n)) = ENNReal.ofReal (4 * n) * ENNReal.ofReal (4 * n) := by
        rw [show (0 : ℝ × ℝ) = (0, 0) from rfl, ← closedBall_prod_same, Measure.volume_eq_prod, Measure.prod_prod,
          Real.volume_closedBall]
        congr 2 <;> ring
      rw [hb, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      ring

/-- The bounded function `T(t) = k arctan(t/k)`. -/
theorem trunc_props {k : ℝ} (hk : 0 < k) :
    (∀ t, HasDerivAt (fun t => k * arctan (t / k)) (1 / (1 + (t / k) ^ 2)) t) ∧ (∀ t, |k * arctan (t / k)| ≤ k * 2) ∧
      ContDiff ℝ 1 fun t => k * arctan (t / k) := by
  refine ⟨fun t => ?_, fun t => ?_, contDiff_const.mul (contDiff_arctan.comp (contDiff_id.div_const k))⟩
  · have h1 : HasDerivAt (fun t => t / k) (1 / k) t := (hasDerivAt_id t).div_const k
    refine (h1.arctan.const_mul k).congr_deriv ?_
    field_simp
  · rw [abs_mul, abs_of_pos hk]
    refine mul_le_mul_of_nonneg_left ?_ hk.le
    have h1 := arctan_lt_pi_div_two (t / k)
    have h2 := neg_pi_div_two_lt_arctan (t / k)
    have h3 := Real.pi_le_four
    rw [abs_le]
    constructor <;> linarith

/-- The truncated potential, multiplied with a cutoff, as a test function. -/
theorem truncated_orthogonal (h : IsArcade g b p ρ b₀) (hP : IsArcadePotential P b₀) {χ : ℝ × ℝ → ℝ}
    (hχ : ContDiffOn ℝ 1 χ halfPlane) (hPχ : ∀ q ∈ halfPlane, P q = -![fderiv ℝ χ q (1, 0), 0, fderiv ℝ χ q (0, 1)])
    {k : ℝ} (hk : 0 < k) :
    ∫ q in halfPlane, ((b q 0 - P q 0) * P q 0 + (b q 2 - P q 2) * P q 2) * (1 / (1 + (χ q / k) ^ 2)) = 0 := by
  obtain ⟨hT, hTb, hTc⟩ := trunc_props hk
  set T : ℝ → ℝ := fun t => k * arctan (t / k) with hTdef
  let μ : Measure (ℝ × ℝ) := volume.restrict halfPlane
  have hbL := memLp_arcade h
  have hPL := memLp_potential hP
  have hf (i : Fin 3) : MemLp (fun q => b q i - P q i) 2 μ :=
    (WeakIdentity.memLp_coord hbL i).sub (WeakIdentity.memLp_coord hPL i)
  have hPi (i : Fin 3) : MemLp (fun q => P q i) 2 μ := WeakIdentity.memLp_coord hPL i
  have hχc : ContinuousOn χ halfPlane := hχ.continuousOn
  have hs : ContinuousOn (fun q => 1 / (1 + (χ q / k) ^ 2)) halfPlane := by
    refine continuousOn_const.div (continuousOn_const.add ((hχc.div_const k).pow 2)) fun q _ => ?_
    positivity
  have hs1 (q : ℝ × ℝ) : |1 / (1 + (χ q / k) ^ 2)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).2 (by linarith [sq_nonneg (χ q / k)])
  have hsm : AEStronglyMeasurable (fun q => 1 / (1 + (χ q / k) ^ 2)) μ := hs.aestronglyMeasurable measurableSet_halfPlane
  have hTm : AEStronglyMeasurable (fun q => T (χ q)) μ :=
    (hTc.continuous.comp_continuousOn hχc).aestronglyMeasurable measurableSet_halfPlane
  obtain ⟨C, hC0, η, hη⟩ := exists_cutoff
  have he1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have he2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have hηe (n : ℕ) (hn : 1 ≤ n) (q e : ℝ × ℝ) (he : ‖e‖ = 1) : |fderiv ℝ (η n) q e| ≤ C / n := by
    have h1 := (fderiv ℝ (η n) q).le_opNorm e
    rw [he, mul_one] at h1
    exact h1.trans ((hη n hn).2.2.2.2.2.1 q)
  have hη1 (n : ℕ) (hn : 1 ≤ n) (q : ℝ × ℝ) : |η n q| ≤ 1 := by
    rw [abs_of_nonneg ((hη n hn).2.1 q)]
    exact (hη n hn).2.2.1 q
  -- the two parts of the gradient of the test function
  let c : ℕ → ℝ × ℝ → ℝ × ℝ → ℝ := fun n e q => T (χ q) * fderiv ℝ (η n) q e
  have hcm (n : ℕ) (hn : 1 ≤ n) (e : ℝ × ℝ) : AEStronglyMeasurable (c n e) μ :=
    hTm.mul (((hη n hn).1.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
  have hcK (n : ℕ) (hn : 1 ≤ n) (e : ℝ × ℝ) (he : ‖e‖ = 1) (q : ℝ × ℝ) : |c n e q| ≤ k * 2 * C / n := by
    simp only [c, abs_mul]
    refine (mul_le_mul (by simpa only [hTdef, abs_mul] using hTb (χ q)) (hηe n hn q e he) (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hc0 (n : ℕ) (hn : 1 ≤ n) (e q : ℝ × ℝ) (hq : 2 * n < ‖q‖) : c n e q = 0 := by
    simp [c, (hη n hn).2.2.2.2.2.2.2 q hq]
  have hcn (n : ℕ) (hn : 1 ≤ n) (e q : ℝ × ℝ) (hq : ‖q‖ < n) : c n e q = 0 := by
    simp [c, (hη n hn).2.2.2.2.2.2.1 q hq]
  have hcL (n : ℕ) (hn : 1 ≤ n) (e : ℝ × ℝ) (he : ‖e‖ = 1) : MemLp (c n e) 2 μ := by
    rw [memLp_two_iff_integrable_sq (hcm n hn e)]
    refine ⟨(hcm n hn e).pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun q => sq_nonneg _)]
    exact (lintegral_cutoff_le hn (hcK n hn e he) (hc0 n hn e) halfPlane).trans_lt ENNReal.ofReal_lt_top
  let w : ℕ → ℝ × ℝ → ℝ := fun n q => η n q * T (χ q)
  have hw (n : ℕ) (hn : 1 ≤ n) : ContDiffOn ℝ 1 (w n) halfPlane :=
    (hη n hn).1.contDiffOn.mul (hTc.comp_contDiffOn hχ)
  have hwd (n : ℕ) (hn : 1 ≤ n) (q : ℝ × ℝ) (hq : q ∈ halfPlane) (e : ℝ × ℝ) :
      fderiv ℝ (w n) q e = c n e q + η n q * (1 / (1 + (χ q / k) ^ 2) * fderiv ℝ χ q e) := by
    have h1 : HasFDerivAt (fun q => T (χ q)) ((1 / (1 + (χ q / k) ^ 2)) • fderiv ℝ χ q) q :=
      HasDerivAt.comp_hasFDerivAt (f := χ) q (hT (χ q))
        ((hχ.contDiffAt (isOpen_halfPlane.mem_nhds hq)).differentiableAt one_ne_zero).hasFDerivAt
    rw [show fderiv ℝ (w n) q = _ from ((((hη n hn).1.differentiable one_ne_zero q).hasFDerivAt).mul h1).fderiv]
    simp [c]
    ring
  have hP0 (q : ℝ × ℝ) (hq : q ∈ halfPlane) : fderiv ℝ χ q (1, 0) = -P q 0 := by simp [hPχ q hq]
  have hP2 (q : ℝ × ℝ) (hq : q ∈ halfPlane) : fderiv ℝ χ q (0, 1) = -P q 2 := by simp [hPχ q hq]
  -- products with the second part
  have hsη (n : ℕ) (hn : 1 ≤ n) : AEStronglyMeasurable (fun q => η n q * (1 / (1 + (χ q / k) ^ 2))) μ :=
    (hη n hn).1.continuous.aestronglyMeasurable.mul hsm
  have hsη1 (n : ℕ) (hn : 1 ≤ n) (q : ℝ × ℝ) : |η n q * (1 / (1 + (χ q / k) ^ 2))| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (hη1 n hn q) (hs1 q) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hfP (i : Fin 3) : Integrable (fun q => (b q i - P q i) * P q i) μ := (hf i).integrable_mul (hPi i)
  have hi1 (n : ℕ) (hn : 1 ≤ n) (i : Fin 3) (e : ℝ × ℝ) (he : ‖e‖ = 1) : Integrable (fun q => (b q i - P q i) * c n e q) μ :=
    (hf i).integrable_mul (hcL n hn e he)
  have hi2 (n : ℕ) (hn : 1 ≤ n) (i : Fin 3) :
      Integrable (fun q => (b q i - P q i) * P q i * (η n q * (1 / (1 + (χ q / k) ^ 2)))) μ :=
    integrable_mul_bounded (hfP i) (hsη n hn) (hsη1 n hn)
  have hgrad (n : ℕ) (hn : 1 ≤ n) (i : Fin 3) (e : ℝ × ℝ) (hPe : ∀ q ∈ halfPlane, fderiv ℝ χ q e = -P q i) (q : ℝ × ℝ)
      (hq : q ∈ halfPlane) : (b q i - P q i) * fderiv ℝ (w n) q e =
        (b q i - P q i) * c n e q - (b q i - P q i) * P q i * (η n q * (1 / (1 + (χ q / k) ^ 2))) := by
    rw [hwd n hn q hq, hPe q hq]
    ring
  have hint (n : ℕ) (hn : 1 ≤ n) (i : Fin 3) (e : ℝ × ℝ) (he : ‖e‖ = 1) (hPe : ∀ q ∈ halfPlane, fderiv ℝ χ q e = -P q i) :
      IntegrableOn (fun q => (b q i - P q i) * fderiv ℝ (w n) q e) halfPlane :=
    ((hi1 n hn i e he).sub (hi2 n hn i)).congr ((ae_restrict_iff' measurableSet_halfPlane).2
      (Eventually.of_forall fun q hq => (hgrad n hn i e hPe q hq).symm))
  have heq (n : ℕ) (hn : 1 ≤ n) (i : Fin 3) (e : ℝ × ℝ) (he : ‖e‖ = 1) (hPe : ∀ q ∈ halfPlane, fderiv ℝ χ q e = -P q i) :
      ∫ q in halfPlane, (b q i - P q i) * fderiv ℝ (w n) q e = (∫ q in halfPlane, (b q i - P q i) * c n e q) -
        ∫ q in halfPlane, (b q i - P q i) * P q i * (η n q * (1 / (1 + (χ q / k) ^ 2))) := by
    rw [← integral_sub (hi1 n hn i e he) (hi2 n hn i)]
    exact setIntegral_congr_fun measurableSet_halfPlane fun q hq => hgrad n hn i e hPe q hq
  -- the test function in `L²`
  have hwb (n : ℕ) (hn : 1 ≤ n) (q : ℝ × ℝ) : |w n q| ≤ k * 2 * n / n := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [w, abs_mul]
    refine (mul_le_mul (hη1 n hn q) (by simpa only [hTdef, abs_mul] using hTb (χ q)) (by positivity) zero_le_one).trans_eq ?_
    field_simp
  have hw0 (n : ℕ) (hn : 1 ≤ n) (q : ℝ × ℝ) (hq : 2 * n ≤ ‖q‖) : w n q = 0 := by
    simp [w, (hη n hn).2.2.2.2.1 q hq]
  have hwm (n : ℕ) (hn : 1 ≤ n) : AEStronglyMeasurable (w n) μ := (hw n hn).continuousOn.aestronglyMeasurable measurableSet_halfPlane
  have hwL (n : ℕ) (hn : 1 ≤ n) : MemLp (w n) 2 μ := by
    rw [memLp_two_iff_integrable_sq (hwm n hn)]
    refine ⟨(hwm n hn).pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun q => sq_nonneg _)]
    exact (lintegral_cutoff_le hn (hwb n hn) (fun q hq => hw0 n hn q hq.le) halfPlane).trans_lt ENNReal.ofReal_lt_top
  -- no boundary term
  have hbot (n : ℕ) (hn : 1 ≤ n) :
      Tendsto (fun z => ∫ x, (b (x, z) 2 - P (x, z) 2) * w n (x, z)) toPhotosphere (𝓝 0) := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine tendsto_integral_mul_zero (A := ENNReal.ofReal ((k * 2) ^ 2) * ENNReal.ofReal (4 * n))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (slice_measurable (hf 2).aestronglyMeasurable)
      (slice_measurable (hwm n hn)) (Eventually.of_forall fun z => ?_) (difference_trace h hP)
    calc ∫⁻ x, ENNReal.ofReal (w n (x, z) ^ 2)
        ≤ ∫⁻ x, (Icc (-(2 * n : ℝ)) (2 * n)).indicator (fun _ => ENNReal.ofReal ((k * 2) ^ 2)) x := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ Icc (-(2 * n : ℝ)) (2 * n)
          · rw [indicator_of_mem hx]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← sq_abs]
            have := hwb n hn (x, z)
            rw [mul_div_assoc, div_self hn0.ne', mul_one] at this
            exact pow_le_pow_left₀ (abs_nonneg _) this 2
          · have h1 : 2 * n ≤ ‖((x, z) : ℝ × ℝ)‖ := by
              have h2 : 2 * (n : ℝ) < |x| := by
                by_contra hlt
                exact hx (abs_le.1 (not_lt.1 hlt))
              exact h2.le.trans (norm_fst_le ((x, z) : ℝ × ℝ))
            simp [hw0 n hn _ h1]
      _ = ENNReal.ofReal ((k * 2) ^ 2) * ENNReal.ofReal (4 * n) := by
          rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
          congr 2
          ring
  -- the identity with a cutoff at infinity
  have hid (n : ℕ) (hn : 1 ≤ n) : ∫ q in halfPlane, ((b q 0 - P q 0) * P q 0 + (b q 2 - P q 2) * P q 2) *
      (η n q * (1 / (1 + (χ q / k) ^ 2))) =
      (∫ q in halfPlane, (b q 0 - P q 0) * c n (1, 0) q) + ∫ q in halfPlane, (b q 2 - P q 2) * c n (0, 1) q := by
    have h1 := green (f := fun q => b q 0 - P q 0) (h := fun q => b q 2 - P q 2) (R := 2 * n)
      (fun v hv hvc hvs => difference_weak h hP hv hvc hvs) (hw n hn) (hw0 n hn)
      (hint n hn 0 _ he1 hP0) (hint n hn 2 _ he2 hP2) ((hf 2).integrable_mul (hwL n hn)) (hbot n hn)
    rw [heq n hn 0 _ he1 hP0, heq n hn 2 _ he2 hP2] at h1
    simp only [add_mul]
    rw [integral_add (hi2 n hn 0) (hi2 n hn 2)]
    linarith
  -- the gradient of the cutoff does not contribute
  have hlim (i : Fin 3) (e : ℝ × ℝ) (he : ‖e‖ = 1) :
      Tendsto (fun n : ℕ => ∫ q in halfPlane, (b q i - P q i) * c n e q) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ∫ q in halfPlane, (if (n : ℝ) ≤ ‖q‖ then b q i - P q i else 0) * c n e q) atTop (𝓝 0) := by
      refine tendsto_integral_mul_zero (A := ENNReal.ofReal (16 * (k * 2 * C) ^ 2)) ENNReal.ofReal_ne_top
        (Eventually.of_forall fun n => ?_) ?_ ?_ (tendsto_tail (hf i))
      · exact (hf i).aestronglyMeasurable.indicator (s := {q | (n : ℝ) ≤ ‖q‖}) (measurableSet_le measurable_const measurable_norm)
      · filter_upwards [eventually_ge_atTop 1] with n hn using hcm n hn e
      · filter_upwards [eventually_ge_atTop 1] with n hn using
          lintegral_cutoff_le hn (hcK n hn e he) (hc0 n hn e) halfPlane
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only
    split
    · rfl
    · next hq => rw [hcn n hn e q (not_le.1 hq)]; ring
  have hl (q : ℝ × ℝ) : Tendsto (fun n => η n q * (1 / (1 + (χ q / k) ^ 2))) atTop (𝓝 (1 / (1 + (χ q / k) ^ 2))) := by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖q‖
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have h1 : ‖q‖ ≤ n := hN.le.trans (by exact_mod_cast (le_max_left _ _).trans hn)
    rw [(hη n ((le_max_right _ _).trans hn)).2.2.2.1 q h1, one_mul]
  have t1 := tendsto_mul_bounded ((hfP 0).add (hfP 2)) hsη hsη1 hl
  have t2 := (hlim 0 _ he1).add (hlim 2 _ he2)
  rw [add_zero] at t2
  refine tendsto_nhds_unique (t1.congr' ?_) t2
  filter_upwards [eventually_ge_atTop 1] with n hn using hid n hn

end ArcadeBound

/-- The potential field is orthogonal to every field with finite energy that is free of divergence and has no vertical
component on the photosphere. -/
theorem IsArcadePotential.orthogonal (h : IsArcade g b p ρ b₀) (hP : IsArcadePotential P b₀) :
    ∫ q in halfPlane, P q ⬝ᵥ (![b q 0, 0, b q 2] - P q) = 0 := by
  obtain ⟨χ, hχ, hPχ⟩ := hP.gradient
  have hbL := ArcadeBound.memLp_arcade h
  have hPL := ArcadeBound.memLp_potential hP
  have hfP (i : Fin 3) : Integrable (fun q => (b q i - P q i) * P q i) (volume.restrict halfPlane) :=
    ((WeakIdentity.memLp_coord hbL i).sub (WeakIdentity.memLp_coord hPL i)).integrable_mul (WeakIdentity.memLp_coord hPL i)
  have hs (n : ℕ) : AEStronglyMeasurable (fun q => 1 / (1 + (χ q / n) ^ 2)) (volume.restrict halfPlane) := by
    refine ContinuousOn.aestronglyMeasurable ?_ ArcadeBound.measurableSet_halfPlane
    refine continuousOn_const.div (continuousOn_const.add ((hχ.continuousOn.div_const _).pow 2)) fun q _ => ?_
    positivity
  have hs1 (n : ℕ) (q : ℝ × ℝ) : |1 / (1 + (χ q / n) ^ 2)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).2 (by linarith [sq_nonneg (χ q / n)])
  have hl (q : ℝ × ℝ) : Tendsto (fun n : ℕ => 1 / (1 + (χ q / n) ^ 2)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => χ q / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    have h2 := ((h1.pow 2).const_add 1).inv₀ (by norm_num)
    simpa only [one_div, zero_pow two_ne_zero, add_zero, inv_one] using h2
  have t := ArcadeBound.tendsto_mul_bounded ((hfP 0).add (hfP 2)) (fun n _ => hs n) (fun n _ => hs1 n) hl
  have h0 := tendsto_nhds_unique (t.congr' (by
    filter_upwards [eventually_ge_atTop 1] with n hn using
      ArcadeBound.truncated_orthogonal h hP hχ hPχ (k := n) (by exact_mod_cast hn))) tendsto_const_nhds
  rw [← h0]
  refine setIntegral_congr_fun ArcadeBound.measurableSet_halfPlane fun q hq => ?_
  simp [dotProduct, Fin.sum_univ_three, ArcadeBound.potential_one hP hq]
  ring

/-- **Theorem 2A (3).** For an equilibrium that does not depend on `y`, with finite energy and no net torque, the distance `W_sh =
(1/4π) W₁((B_y B_z)⁺, (B_y B_z)⁻)` is finite and at most `2 √(E_tor E_pol)`. For every potential field `P` of the arcade
(`IsArcadePotential`) with the energy `E_pot > 0`, the energy of `B - P` satisfies (9): it is at least `W_sh²/(4 E_pot)` if
`W_sh ≤ 2 E_pot`, and at least `W_sh - E_pot` otherwise. -/
theorem arcade_bound (h : IsArcade g b p ρ b₀) :
    shearDistance b₀ ≠ ⊤ ∧
      (shearDistance b₀).toReal ≤ 2 * √(arcadeEnergy (fun q => ![0, b q 1, 0]) * arcadeEnergy fun q => ![b q 0, 0, b q 2]) ∧
      ∀ P : ℝ × ℝ → Vec3, IsArcadePotential P b₀ → 0 < arcadeEnergy P →
        arcadeLB (shearDistance b₀).toReal (arcadeEnergy P) ≤ arcadeEnergy fun q => b q - P q := by
  have hbL := ArcadeBound.memLp_arcade h
  have hb0 := ArcadeBound.memLp_trace h
  have hf : IntegrableOn (fun q => b q 0 * b q 1) halfPlane := WeakIdentity.integrable_coord_mul hbL hbL 0 1
  have hu : Integrable fun x => b₀ x 1 * b₀ x 2 := WeakIdentity.integrable_coord_mul hb0 hb0 1 2
  -- the distance is at most the integral of the stress
  have hW : shearDistance b₀ ≤ ENNReal.ofReal (1 / (4 * π) * ∫ q in halfPlane, |b q 0 * b q 1|) := by
    unfold shearDistance
    rw [ENNReal.ofReal_mul (by positivity)]
    gcongr
    refine (wasserstein_le hu h.no_torque).trans ?_
    obtain ⟨h1, h2⟩ := ArcadeBound.column_integral hf.abs
    rw [h2, ofReal_integral_eq_lintegral_ofReal h1 (Eventually.of_forall fun x => integral_nonneg fun z => abs_nonneg _)]
    refine lintegral_mono_ae ?_
    filter_upwards [h.torque_eq] with x hx
    rw [hx]
    exact ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
  -- the poloidal and the toroidal part
  have hpm : AEStronglyMeasurable (fun q => (![b q 0, 0, b q 2] : Vec3)) (volume.restrict halfPlane) := by
    have hc : Continuous fun v : Vec3 => (![v 0, 0, v 2] : Vec3) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_apply 0
      · exact continuous_const
      · exact continuous_apply 2
    exact hc.comp_aestronglyMeasurable hbL.aestronglyMeasurable
  have hpL : MemLp (fun q => (![b q 0, 0, b q 2] : Vec3)) 2 (volume.restrict halfPlane) := by
    refine WeakIdentity.memLp_of_dot hpm (((WeakIdentity.integrable_coord_mul hbL hbL 0 0).add
      (WeakIdentity.integrable_coord_mul hbL hbL 2 2)).congr (Eventually.of_forall fun q => ?_))
    simp [dotProduct, Fin.sum_univ_three]
  have hyL : MemLp (fun q => b q 1) 2 (volume.restrict halfPlane) := WeakIdentity.memLp_coord hbL 1
  have hgL : MemLp (fun q => eucl ![b q 0, 0, b q 2]) 2 (volume.restrict halfPlane) := by
    rw [memLp_two_iff_integrable_sq (PotentialField.euclContinuous.comp_aestronglyMeasurable hpm)]
    simpa only [ArcadeBound.dot_eq_eucl] using memLpDot hpL hpL
  have hbound : 1 / (4 * π) * ∫ q in halfPlane, |b q 0 * b q 1| ≤
      2 * √(arcadeEnergy (fun q => ![0, b q 1, 0]) * arcadeEnergy fun q => ![b q 0, 0, b q 2]) := by
    have h1 := thm2A_arcade_cs_proof (volume.restrict halfPlane) (fun q => b q 1) (fun q => ![b q 0, 0, b q 2]) hyL hpL
    have h2 : arcadeEnergy (fun q => ![0, b q 1, 0]) = 1 / (8 * π) * ∫ q in halfPlane, b q 1 ^ 2 := by
      simp [arcadeEnergy, energy, dotProduct, Fin.sum_univ_three, pow_two]
    rw [h2]
    refine le_trans ?_ h1
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine integral_mono hf.abs (hyL.norm.integrable_mul hgL) fun q => ?_
    simp only [abs_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by simpa using PotentialField.coordBound ![b q 0, 0, b q 2] 0) (abs_nonneg _)
  have hWb : (shearDistance b₀).toReal ≤
      2 * √(arcadeEnergy (fun q => ![0, b q 1, 0]) * arcadeEnergy fun q => ![b q 0, 0, b q 2]) :=
    (ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) (integral_nonneg fun q => abs_nonneg _)) hW).trans hbound
  refine ⟨(hW.trans_lt ENNReal.ofReal_lt_top).ne, hWb, fun P hP _ => ?_⟩
  have hPL := ArcadeBound.memLp_potential hP
  -- the energies
  have horth := hP.orthogonal h
  have hdL : MemLp (fun q => (![b q 0, 0, b q 2] : Vec3) - P q) 2 (volume.restrict halfPlane) := hpL.sub hPL
  have hPd := memLpDot hPL hdL
  have hpp := memLpDot hpL hpL
  have hPP := memLpDot hPL hPL
  have hyy : Integrable (fun q => b q 1 ^ 2) (volume.restrict halfPlane) := hyL.integrable_sq
  have i1 : Integrable (fun q => b q 1 ^ 2 + (![b q 0, 0, b q 2] : Vec3) ⬝ᵥ ![b q 0, 0, b q 2])
      (volume.restrict halfPlane) := hyy.add hpp
  have i2 : Integrable (fun q => b q 1 ^ 2 + (![b q 0, 0, b q 2] : Vec3) ⬝ᵥ ![b q 0, 0, b q 2] - P q ⬝ᵥ P q)
      (volume.restrict halfPlane) := i1.sub hPP
  have i3 : Integrable (fun q => P q ⬝ᵥ P q + 2 * (P q ⬝ᵥ (![b q 0, 0, b q 2] - P q))) (volume.restrict halfPlane) :=
    hPP.add (hPd.const_mul 2)
  have hnn (F : ℝ × ℝ → Vec3) : 0 ≤ arcadeEnergy F :=
    mul_nonneg (by positivity) (integral_nonneg fun q => dotSelfNN _)
  have hfree : arcadeEnergy (fun q => b q - P q) =
      arcadeEnergy (fun q => ![0, b q 1, 0]) + arcadeEnergy (fun q => ![b q 0, 0, b q 2]) - arcadeEnergy P := by
    have h1 : ∫ q in halfPlane, (b q - P q) ⬝ᵥ (b q - P q) = ∫ q in halfPlane, (b q 1 ^ 2 +
        (![b q 0, 0, b q 2] : Vec3) ⬝ᵥ ![b q 0, 0, b q 2] - P q ⬝ᵥ P q - 2 * (P q ⬝ᵥ (![b q 0, 0, b q 2] - P q))) := by
      refine setIntegral_congr_fun ArcadeBound.measurableSet_halfPlane fun q hq => ?_
      simp [dotProduct, Fin.sum_univ_three, ArcadeBound.potential_one hP hq]
      ring
    have h2 : arcadeEnergy (fun q => ![0, b q 1, 0]) = 1 / (8 * π) * ∫ q in halfPlane, b q 1 ^ 2 := by
      simp [arcadeEnergy, energy, dotProduct, Fin.sum_univ_three, pow_two]
    rw [h2]
    simp only [arcadeEnergy, energy]
    rw [h1, integral_sub i2 (hPd.const_mul 2), integral_sub i1 hPP, integral_add hyy hpp,
      integral_const_mul, horth]
    ring
  have hpol : arcadeEnergy P ≤ arcadeEnergy fun q => ![b q 0, 0, b q 2] := by
    have h1 : ∫ q in halfPlane, (![b q 0, 0, b q 2] : Vec3) ⬝ᵥ ![b q 0, 0, b q 2] = ∫ q in halfPlane, (P q ⬝ᵥ P q +
        2 * (P q ⬝ᵥ (![b q 0, 0, b q 2] - P q)) + (![b q 0, 0, b q 2] - P q) ⬝ᵥ (![b q 0, 0, b q 2] - P q)) := by
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp [dotProduct, Fin.sum_univ_three]
      ring
    simp only [arcadeEnergy, energy]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [h1, integral_add i3 (memLpDot hdL hdL), integral_add hPP (hPd.const_mul 2),
      integral_const_mul, horth]
    have h2 : 0 ≤ ∫ q in halfPlane, ((![b q 0, 0, b q 2] : Vec3) - P q) ⬝ᵥ (![b q 0, 0, b q 2] - P q) :=
      integral_nonneg fun q => dotSelfNN _
    linarith
  obtain ⟨hlo, hhi⟩ := Shear.arcadeEnvelope (hnn P) hpol (hnn fun q => ![0, b q 1, 0]) ENNReal.toReal_nonneg hWb
  rw [hfree, arcadeLB]
  split
  · exact hlo ‹_›
  · exact hhi (le_of_not_ge ‹_›)

end SolarMHSVirial

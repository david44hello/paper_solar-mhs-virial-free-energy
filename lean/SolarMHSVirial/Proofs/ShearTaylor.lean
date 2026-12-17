-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace SolarMHSVirial

open Matrix Set
open scoped Matrix.Norms.Elementwise

/-- If the second derivative on the unit interval is at least minus K,
the quadratic Taylor minorant at zero is valid at one. -/
theorem scalarTaylor (f g h : ℝ → ℝ) (K : ℝ) (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (h t) t) (hh : ∀ t ∈ Icc 0 1, -K ≤ h t) :
    f 0 + g 0 - K / 2 ≤ f 1 := by
  have step (F G : ℝ → ℝ) (hd : ∀ t, HasDerivAt F (G t) t)
      (hn : ∀ t ∈ Icc 0 1, 0 ≤ G t) : MonotoneOn F (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hd x).deriv]
    exact hn x (interior_subset hx)
  have h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hm := step (fun t => g t + t * K) (fun t => h t + 1 * K)
    (fun t => (hg t).add ((hasDerivAt_id' t).mul_const K)) (by
      intro t ht
      linarith [hh t ht])
  have hd (t : ℝ) : HasDerivAt (fun t => f t - t * g 0 + t * t * (K / 2))
      (g t - 1 * g 0 + (1 * t + t * 1) * (K / 2)) t :=
    ((hf t).sub ((hasDerivAt_id' t).mul_const (g 0))).add
      (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).mul_const (K / 2))
  have hm' := step _ _ hd (by
    intro t ht
    have hle := hm h0 ht ht.1
    dsimp only at hle ⊢
    linarith)
  have hle := hm' h0 h1 zero_le_one
  dsimp only at hle
  linarith

/-- Evaluation of a matrix quadratic form is linear in the matrix. -/
def evaluateForm (v : Vec3) : Mat3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => v ⬝ᵥ M *ᵥ v
      map_add' := by intros; rw [add_mulVec, dotProduct_add]
      map_smul' := by intros; rw [smul_mulVec, dotProduct_smul]; rfl }

/-- Differentiate along a segment and expand the increment in the coordinate basis. -/
theorem alongSegment (F : Vec3 → Mat3) (hf : Differentiable ℝ F) (r u v : Vec3)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ => v ⬝ᵥ F (r + s • u) *ᵥ v)
      (∑ i, u i * (v ⬝ᵥ fderiv ℝ F (r + t • u) (Pi.single i 1) *ᵥ v)) t := by
  have hu : HasDerivAt (fun s : ℝ => r + s • u) u t := by
    simpa only [one_smul, zero_add] using (hasDerivAt_const t r).fun_add ((hasDerivAt_id' t).smul_const u)
  have hd := (hf _).hasFDerivAt.comp_hasDerivAt t hu
  have hv := (evaluateForm v).hasFDerivAt.comp_hasDerivAt t hd
  have he : u = ∑ i, u i • (Pi.single i 1 : Vec3) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hq : (evaluateForm v) (fderiv ℝ F (r + t • u) u) =
      ∑ i, u i * (v ⬝ᵥ fderiv ℝ F (r + t • u) (Pi.single i 1) *ᵥ v) := by
    refine (congrArg (fun z => evaluateForm v (fderiv ℝ F (r + t • u) z)) he).trans ?_
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  rw [← hq]
  exact hv

theorem eq11p_weyl_taylor_proof (S : Vec3 → Mat3) (hS : ContDiff ℝ 2 S) (_hsym : ∀ x, (S x).IsSymm)
    (ri h : Vec3) (hh : 0 ≤ h) (m : ℝ) (hm : ∀ v, m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S ri *ᵥ v))
    (d : Fin 3 → ℝ)
    (hd : ∀ a v, |v ⬝ᵥ (fderiv ℝ S ri (Pi.single a 1) *ᵥ v)| ≤ d a * (v ⬝ᵥ v))
    (H : Fin 3 → Fin 3 → ℝ)
    (hH : ∀ y ∈ Set.Icc (ri - h) (ri + h), ∀ a c v,
      |v ⬝ᵥ (fderiv ℝ (fun z => fderiv ℝ S z (Pi.single c 1)) y (Pi.single a 1) *ᵥ v)| ≤
        H a c * (v ⬝ᵥ v))
    (γ : ℝ) (hγ : 0 ≤ γ) (x : Vec3) (hx : x ∈ Set.Icc (ri - h) (ri + h)) (v : Vec3) :
    (1 + 2 * γ * (m - ∑ a, h a * d a - (1 / 2) * ∑ a, ∑ c, h a * h c * H a c)) * (v ⬝ᵥ v) ≤
      v ⬝ᵥ ((1 + (2 * γ) • S x) *ᵥ v) := by
  let u := x - ri
  let path := fun t : ℝ => ri + t • u
  have hu (i : Fin 3) : |u i| ≤ h i := by
    have hl : ri i - h i ≤ x i := hx.1 i
    have hr : x i ≤ ri i + h i := hx.2 i
    change |x i - ri i| ≤ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hy (t : ℝ) (ht : t ∈ Icc 0 1) : path t ∈ Icc (ri - h) (ri + h) := by
    have htu (i : Fin 3) : |t * u i| ≤ h i := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hu i)
    constructor
    · intro i
      change ri i - h i ≤ ri i + t * u i
      linarith [(abs_le.mp (htu i)).1]
    · intro i
      change ri i + t * u i ≤ ri i + h i
      linarith [(abs_le.mp (htu i)).2]
  let D := fun (c : Fin 3) y => fderiv ℝ S y (Pi.single c 1)
  have hD (c : Fin 3) : Differentiable ℝ (D c) := by
    intro y
    have hd : DifferentiableAt ℝ (fderiv ℝ S) y :=
      (hS.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact hd.clm_apply (differentiableAt_const _)
  let f := fun t => v ⬝ᵥ S (path t) *ᵥ v
  let g := fun t => ∑ c, u c * (v ⬝ᵥ D c (path t) *ᵥ v)
  let G := fun t => ∑ c, u c * ∑ a, u a *
    (v ⬝ᵥ fderiv ℝ (D c) (path t) (Pi.single a 1) *ᵥ v)
  have hf (t : ℝ) : HasDerivAt f (g t) t :=
    alongSegment S (hS.differentiable (by norm_num)) ri u v t
  have hg (t : ℝ) : HasDerivAt g (G t) t := by
    apply HasDerivAt.fun_sum
    intro c _
    exact (alongSegment (D c) (hD c) ri u v t).const_mul (u c)
  let K := (∑ a, ∑ c, h a * h c * H a c) * (v ⬝ᵥ v)
  have hG (t : ℝ) (ht : t ∈ Icc 0 1) : -K ≤ G t := by
    refine (abs_le.mp ?_).1
    unfold G K
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun a c => h a * h c * H a c * (v ⬝ᵥ v))]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul, abs_mul]
    have hh' := mul_le_mul (hu c) (hu a) (abs_nonneg _) (hh c)
    rw [← mul_assoc, mul_comm (h a) (h c), mul_assoc (h c * h a)]
    exact mul_le_mul hh' (hH _ (hy t ht) a c v) (abs_nonneg _) (mul_nonneg (hh c) (hh a))
  have hg0 : -(∑ a, h a * d a) * (v ⬝ᵥ v) ≤ g 0 := by
    rw [neg_mul]
    refine (abs_le.mp ?_).1
    unfold g
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul, mul_assoc]
    simpa only [D, path, zero_smul, add_zero] using
      mul_le_mul (hu a) (hd a v) (abs_nonneg _) (hh a)
  have hbound := scalarTaylor f g G K hf hg hG
  have hf0 : f 0 = v ⬝ᵥ S ri *ᵥ v := by simp [f, path]
  have hf1 : f 1 = v ⬝ᵥ S x *ᵥ v := by simp [f, path, u]
  rw [hf0, hf1] at hbound
  have hq : (m - ∑ a, h a * d a - (1 / 2) * ∑ a, ∑ c, h a * h c * H a c) * (v ⬝ᵥ v) ≤
      v ⬝ᵥ S x *ᵥ v := by
    unfold K at hbound
    linarith [hm v]
  rw [add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hq hγ]

end SolarMHSVirial

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs.Basic
public import SolarMHSVirial.Proofs.ShearBox
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

namespace SolarMHSVirial

open Matrix Real MeasureTheory

theorem maxwellDiff {F : Vec3 → Vec3} {x : Vec3} (hd : DifferentiableAt ℝ F x)
    (i j : Fin 3) : DifferentiableAt ℝ (fun y => maxwellStress (F y) i j) x := by
  have h := differentiableAt_pi.mp hd
  have hsq : DifferentiableAt ℝ (fun y => F y ⬝ᵥ F y) x :=
    DifferentiableAt.fun_sum fun k _ => (h k).mul (h k)
  simp only [maxwellStress, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, vecMulVec_apply]
  exact (((h i).mul (h j)).sub ((hsq.const_mul _).mul_const _)).const_mul _

theorem divMat_sub {F G : Vec3 → Mat3} {x : Vec3}
    (hF : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) x)
    (hG : ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x) :
    divMat (fun y => F y - G y) x = divMat F x - divMat G x := by
  ext i
  simp only [divMat, Matrix.sub_apply, Pi.sub_apply, fderiv_fun_sub (hF i _) (hG i _),
    _root_.sub_apply, Finset.sum_sub_distrib]

theorem symJacSymm (w : Vec3 → Vec3) (x : Vec3) : (symJac w x).IsSymm := by
  ext i j
  simp [symJac, add_comm]

theorem maxwellSymm (B : Vec3) : (maxwellStress B).IsSymm := by
  simp only [IsSymm, maxwellStress, transpose_smul, transpose_sub, transpose_one, transpose_vecMulVec]

theorem horizontalVertical (ψ : Vec3 → ℝ) (x : Vec3) (k : ℝ) :
    testField ψ x ⬝ᵥ k • zhat = 0 := by
  simp [testField, dotProduct, zhat, Fin.sum_univ_three]

theorem flowFrob (P b v : Vec3) (ρ p : ℝ) (S : Mat3) (hs : S.IsSymm) (ht : S.trace = 0) :
    frob (maxwellStress (P + b) - ρ • vecMulVec v v - p • (1 : Mat3) - maxwellStress P) S =
    1 / (2 * π) * (b ⬝ᵥ S *ᵥ P) + 1 / (4 * π) * (b ⬝ᵥ S *ᵥ b) -
      ρ * (v ⬝ᵥ S *ᵥ v) := by
  obtain ⟨h1, h2, h3⟩ := thm2A_contractions_proof P b S hs ht p
  rw [thm2A_stress_split_proof]
  simp only [frobTrace _ _ hs, Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add] at h1 h2 h3 ⊢
  rw [h1, h2, h3, Matrix.mul_smul, trace_smul, mul_vecMulVec, trace_vecMulVec,
    dotProduct_comm (S *ᵥ v) v, smul_eq_mul]
  ring

theorem flowBoundary (P b v w : Vec3) (ρ p : ℝ) (hb : b 2 = 0) (hv : v 2 = 0)
    (hw : w 2 = 0) :
    w ⬝ᵥ (maxwellStress (P + b) - ρ • vecMulVec v v - p • (1 : Mat3) - maxwellStress P) *ᵥ zhat =
      1 / (4 * π) * ((w 0 * b 0 + w 1 * b 1) * (P 2 + b 2)) := by
  obtain ⟨h1, h2, h3⟩ := thm2A_boundary_terms_proof P b w p hw hb
  have hzero : (ρ • vecMulVec v v) *ᵥ zhat = 0 := by
    rw [smul_mulVec, vecMulVec_mulVec]
    simp [dotProduct, Fin.sum_univ_three, zhat, hv]
  rw [thm2A_stress_split_proof]
  simp only [sub_mulVec, add_mulVec, dotProduct_add, dotProduct_sub, hzero, dotProduct_zero,
    h1, h2, h3, hb]
  ring

theorem flowWeak (a b : Vec3) (hab : a ≤ b) (Bp bt vel : Vec3 → Vec3)
    (p rho load : Vec3 → ℝ) (ψ : Vec3 → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (hdiff : ∀ x ∈ openBox a b,
      DifferentiableAt ℝ Bp x ∧ DifferentiableAt ℝ bt x ∧ DifferentiableAt ℝ p x ∧
        DifferentiableAt ℝ rho x ∧ DifferentiableAt ℝ vel x)
    (hMHD : ∀ x ∈ openBox a b,
      divMat (fun y => maxwellStress (Bp y + bt y) - rho y • vecMulVec (vel y) (vel y) -
        p y • (1 : Mat3)) x = load x • zhat)
    (hpot : ∀ x ∈ openBox a b, divMat (fun y => maxwellStress (Bp y)) x = 0)
    (hw0 : ∀ x ∈ Set.Icc a b,
      (x 0 = a 0 ∨ x 0 = b 0 ∨ x 1 = a 1 ∨ x 1 = b 1 ∨ x 2 = b 2) → testField ψ x = 0)
    (hbt0 : ∀ x ∈ Set.Icc a b, x 2 = a 2 → bt x 2 = 0)
    (hv0 : ∀ x ∈ Set.Icc a b, x 2 = a 2 → vel x 2 = 0)
    (hcont : ContinuousOn (fun x => (maxwellStress (Bp x + bt x) - maxwellStress (Bp x) -
      rho x • vecMulVec (vel x) (vel x) - p x • (1 : Mat3)) *ᵥ testField ψ x) (Set.Icc a b))
    (hint1 : IntegrableOn (fun x => bt x ⬝ᵥ (symJac (testField ψ) x *ᵥ Bp x)) (Set.Icc a b))
    (hint2 : IntegrableOn (fun x => bt x ⬝ᵥ (symJac (testField ψ) x *ᵥ bt x)) (Set.Icc a b))
    (hint3 : IntegrableOn (fun x => rho x * (vel x ⬝ᵥ (symJac (testField ψ) x *ᵥ vel x)))
      (Set.Icc a b)) :
    (1 / (4 * π)) * boxBottomIntegral a b (fun x =>
        (testField ψ x 0 * bt x 0 + testField ψ x 1 * bt x 1) * (Bp x 2 + bt x 2)) =
      -(∫ x in Set.Icc a b, ((1 / (2 * π)) * (bt x ⬝ᵥ (symJac (testField ψ) x *ᵥ Bp x)) +
          (1 / (4 * π)) * (bt x ⬝ᵥ (symJac (testField ψ) x *ᵥ bt x)))) +
        ∫ x in Set.Icc a b, rho x * (vel x ⬝ᵥ (symJac (testField ψ) x *ᵥ vel x)) := by
  let w := testField ψ
  let F := fun x => maxwellStress (Bp x + bt x) - rho x • vecMulVec (vel x) (vel x) -
    p x • (1 : Mat3)
  let T := fun x => F x - maxwellStress (Bp x)
  have hdF (x : Vec3) (hx : x ∈ openBox a b) (i j : Fin 3) :
      DifferentiableAt ℝ (fun y => F y i j) x := by
    obtain ⟨hP, hb, hp, hr, hv⟩ := hdiff x hx
    have hv' := differentiableAt_pi.mp hv
    exact ((maxwellDiff (F := fun y => Bp y + bt y) (hP.add hb) i j).sub
      (hr.mul ((hv' i).mul (hv' j)))).sub (hp.mul_const ((1 : Mat3) i j))
  have hsym (x : Vec3) : (T x).IsSymm := by
    simp only [T, F, IsSymm, transpose_sub, transpose_smul, transpose_one,
      transpose_vecMulVec, (maxwellSymm _).eq]
  have hc : ContinuousOn (fun x => T x *ᵥ w x) (Set.Icc a b) := by
    have eqn (x : Vec3) : T x = maxwellStress (Bp x + bt x) - maxwellStress (Bp x) -
        rho x • vecMulVec (vel x) (vel x) - p x • (1 : Mat3) := by unfold T F; abel
    simp_rw [eqn]
    exact hcont
  let src := fun x => (1 / (2 * π)) * (bt x ⬝ᵥ (symJac w x *ᵥ Bp x)) +
      (1 / (4 * π)) * (bt x ⬝ᵥ (symJac w x *ᵥ bt x))
  have hi : IntegrableOn src (Set.Icc a b) :=
    (hint1.const_mul _).add (hint2.const_mul _)
  rw [boxBottomIntegral, ← integral_const_mul, neg_add_eq_sub, ← neg_sub, ← integral_sub hi hint3]
  apply boxGreen hab T w _ (fun x => (1 / (4 * π)) *
    ((w x 0 * bt x 0 + w x 1 * bt x 1) * (Bp x 2 + bt x 2)))
    (fun x hx i j => (hdF x hx i j).sub (maxwellDiff (hdiff x hx).1 i j))
    (fun x => (streamComponents (hψ.contDiffAt (x := x))).1)
    hsym hw0 hc (hi.sub hint3)
  · intro x hx
    have hdiv : divMat T x = load x • zhat := by
      rw [divMat_sub (F := F) (G := fun y => maxwellStress (Bp y))
        (hdF x hx) (maxwellDiff (hdiff x hx).1), hpot x hx, sub_zero]
      exact hMHD x hx
    rw [hdiv, horizontalVertical, zero_add]
    exact flowFrob _ _ _ _ _ _ (symJacSymm _ _) (sec32_strain_proof ψ hψ x).2.1
  · intro x hx hx0
    exact flowBoundary _ _ _ _ _ _ (hbt0 x hx hx0) (hv0 x hx hx0) rfl

theorem thm2C_weak_identity_proof (a b : Vec3) (hab : a ≤ b) (Bp bt vel : Vec3 → Vec3)
    (p rho : Vec3 → ℝ) (g : ℝ → ℝ) (ψ : Vec3 → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (hdiff : ∀ x ∈ openBox a b,
      DifferentiableAt ℝ Bp x ∧ DifferentiableAt ℝ bt x ∧ DifferentiableAt ℝ p x ∧
        DifferentiableAt ℝ rho x ∧ DifferentiableAt ℝ vel x)
    (hMHD : ∀ x ∈ openBox a b,
      divMat (fun y => maxwellStress (Bp y + bt y) - rho y • vecMulVec (vel y) (vel y) -
        p y • (1 : Mat3)) x = (rho x * g (x 2)) • zhat)
    (hpot : ∀ x ∈ openBox a b, divMat (fun y => maxwellStress (Bp y)) x = 0)
    (hw0 : ∀ x ∈ Set.Icc a b,
      (x 0 = a 0 ∨ x 0 = b 0 ∨ x 1 = a 1 ∨ x 1 = b 1 ∨ x 2 = b 2) → testField ψ x = 0)
    (hbt0 : ∀ x ∈ Set.Icc a b, x 2 = a 2 → bt x 2 = 0)
    (hv0 : ∀ x ∈ Set.Icc a b, x 2 = a 2 → vel x 2 = 0)
    (hcont : ContinuousOn (fun x => (maxwellStress (Bp x + bt x) - maxwellStress (Bp x) -
      rho x • vecMulVec (vel x) (vel x) - p x • (1 : Mat3)) *ᵥ testField ψ x) (Set.Icc a b))
    (hint1 : IntegrableOn (fun x => bt x ⬝ᵥ (symJac (testField ψ) x *ᵥ Bp x)) (Set.Icc a b))
    (hint2 : IntegrableOn (fun x => bt x ⬝ᵥ (symJac (testField ψ) x *ᵥ bt x)) (Set.Icc a b))
    (hint3 : IntegrableOn (fun x => rho x * (vel x ⬝ᵥ (symJac (testField ψ) x *ᵥ vel x)))
      (Set.Icc a b)) :
    (1 / (4 * π)) * boxBottomIntegral a b (fun x =>
        (testField ψ x 0 * bt x 0 + testField ψ x 1 * bt x 1) * (Bp x 2 + bt x 2)) =
      -(∫ x in Set.Icc a b, ((1 / (2 * π)) * (bt x ⬝ᵥ (symJac (testField ψ) x *ᵥ Bp x)) +
          (1 / (4 * π)) * (bt x ⬝ᵥ (symJac (testField ψ) x *ᵥ bt x)))) +
        ∫ x in Set.Icc a b, rho x * (vel x ⬝ᵥ (symJac (testField ψ) x *ᵥ vel x)) := by
  exact flowWeak a b hab Bp bt vel p rho (fun x => rho x * g (x 2)) ψ hψ hdiff hMHD
    hpot hw0 hbt0 hv0 hcont hint1 hint2 hint3

theorem thm2A_weak_identity_proof (a b : Vec3) (hab : a ≤ b) (Bp bt : Vec3 → Vec3)
    (p rho : Vec3 → ℝ) (g : ℝ → ℝ) (ψ : Vec3 → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (hdiff : ∀ x ∈ openBox a b,
      DifferentiableAt ℝ Bp x ∧ DifferentiableAt ℝ bt x ∧ DifferentiableAt ℝ p x)
    (hMHS : ∀ x ∈ openBox a b,
      divMat (fun y => maxwellStress (Bp y + bt y) - p y • (1 : Mat3)) x = (rho x * g (x 2)) • zhat)
    (hpot : ∀ x ∈ openBox a b, divMat (fun y => maxwellStress (Bp y)) x = 0)
    (hw0 : ∀ x ∈ Set.Icc a b,
      (x 0 = a 0 ∨ x 0 = b 0 ∨ x 1 = a 1 ∨ x 1 = b 1 ∨ x 2 = b 2) → testField ψ x = 0)
    (hbt0 : ∀ x ∈ Set.Icc a b, x 2 = a 2 → bt x 2 = 0)
    (hcont : ContinuousOn (fun x => (maxwellStress (Bp x + bt x) - maxwellStress (Bp x) -
      p x • (1 : Mat3)) *ᵥ testField ψ x) (Set.Icc a b))
    (hint1 : IntegrableOn (fun x => bt x ⬝ᵥ (symJac (testField ψ) x *ᵥ Bp x)) (Set.Icc a b))
    (hint2 : IntegrableOn (fun x => bt x ⬝ᵥ (symJac (testField ψ) x *ᵥ bt x)) (Set.Icc a b)) :
    (1 / (4 * π)) * boxBottomIntegral a b (fun x =>
        (testField ψ x 0 * bt x 0 + testField ψ x 1 * bt x 1) * (Bp x 2 + bt x 2)) =
      -∫ x in Set.Icc a b, ((1 / (2 * π)) * (bt x ⬝ᵥ (symJac (testField ψ) x *ᵥ Bp x)) +
        (1 / (4 * π)) * (bt x ⬝ᵥ (symJac (testField ψ) x *ᵥ bt x))) := by
  have h := flowWeak a b hab Bp bt (fun _ => 0) p (fun _ => 0)
    (fun x => rho x * g (x 2)) ψ hψ
    (fun x hx => ⟨(hdiff x hx).1, (hdiff x hx).2.1, (hdiff x hx).2.2,
      differentiableAt_const _, differentiableAt_const _⟩)
    (by simpa using hMHS) hpot hw0 hbt0 (fun _ _ _ => rfl) (by simpa using hcont)
    hint1 hint2 (by simp)
  simpa using h

end SolarMHSVirial

namespace SolarMHSVirial
open Matrix Real MeasureTheory Filter Topology

theorem thm3_pinned_identity_proof (a b : Vec3) (hab : a ≤ b) (Q : Vec3 → Mat3)
    (hQsym : ∀ x, (Q x).IsSymm) (Bp Bobs : Vec3 → Vec3) (p rho : Vec3 → ℝ) (g : ℝ → ℝ)
    (ψ : Vec3 → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (hdiff : ∀ x ∈ openBox a b,
      DifferentiableAt ℝ Q x ∧ DifferentiableAt ℝ Bp x ∧ DifferentiableAt ℝ p x)
    (hMHS : ∀ x ∈ openBox a b,
      divMat (fun y => liftedStress (Q y) - p y • (1 : Mat3)) x = (rho x * g (x 2)) • zhat)
    (hpot : ∀ x ∈ openBox a b, divMat (fun y => maxwellStress (Bp y)) x = 0)
    (hw0 : ∀ x ∈ Set.Icc a b,
      (x 0 = a 0 ∨ x 0 = b 0 ∨ x 1 = a 1 ∨ x 1 = b 1 ∨ x 2 = b 2) → testField ψ x = 0)
    (hpin : ∀ x ∈ Set.Icc a b, x 2 = a 2 →
      Q x 0 2 = Bobs x 2 * Bobs x 0 ∧ Q x 1 2 = Bobs x 2 * Bobs x 1 ∧ Bp x 2 = Bobs x 2)
    (hcont : ContinuousOn (fun x => (liftedStress (Q x) - maxwellStress (Bp x) -
      p x • (1 : Mat3)) *ᵥ testField ψ x) (Set.Icc a b))
    (hint : IntegrableOn (fun x => frob (Q x - vecMulVec (Bp x) (Bp x)) (symJac (testField ψ) x))
      (Set.Icc a b)) :
    (1 / (4 * π)) * boxBottomIntegral a b (fun x =>
        (testField ψ x 0 * (Bobs x 0 - Bp x 0) + testField ψ x 1 * (Bobs x 1 - Bp x 1)) *
          Bobs x 2) =
      -(1 / (4 * π)) *
        ∫ x in Set.Icc a b, frob (Q x - vecMulVec (Bp x) (Bp x)) (symJac (testField ψ) x) := by
  let w := testField ψ
  let F := fun x => liftedStress (Q x) - p x • (1 : Mat3)
  let T := fun x => F x - maxwellStress (Bp x)
  have hdF (x : Vec3) (hx : x ∈ openBox a b) (i j : Fin 3) :
      DifferentiableAt ℝ (fun y => F y i j) x := by
    obtain ⟨hQ, _, hp⟩ := hdiff x hx
    have hq (k l : Fin 3) : DifferentiableAt ℝ (fun y => Q y k l) x :=
      differentiableAt_pi.mp (differentiableAt_pi.mp hQ k) l
    have htr : DifferentiableAt ℝ (fun y => (Q y).trace) x :=
      DifferentiableAt.fun_sum fun k _ => hq k k
    simp only [F, liftedStress, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (((hq i j).sub ((htr.const_mul _).mul_const _)).const_mul _).sub (hp.mul_const _)
  have hsym (x : Vec3) : (T x).IsSymm := by
    simp only [T, F, liftedStress, IsSymm, transpose_sub, transpose_smul, transpose_one,
      (hQsym x).eq, (maxwellSymm _).eq]
  have hT (x : Vec3) : T x = liftedStress (Q x) - maxwellStress (Bp x) - p x • (1 : Mat3) := by
    unfold T F
    abel
  have hc : ContinuousOn (fun x => T x *ᵥ w x) (Set.Icc a b) := by
    simp_rw [hT]
    exact hcont
  rw [boxBottomIntegral, ← integral_const_mul, neg_mul, ← integral_const_mul]
  apply boxGreen hab T w _ (fun x => (1 / (4 * π)) *
    ((w x 0 * (Bobs x 0 - Bp x 0) + w x 1 * (Bobs x 1 - Bp x 1)) * Bobs x 2))
    (fun x hx i j => (hdF x hx i j).sub (maxwellDiff (hdiff x hx).2.1 i j))
    (fun x => (streamComponents (hψ.contDiffAt (x := x))).1)
    hsym hw0 hc (hint.const_mul _)
  · intro x hx
    have hdiv : divMat T x = (rho x * g (x 2)) • zhat := by
      rw [divMat_sub (F := F) (G := fun y => maxwellStress (Bp y))
        (hdF x hx) (maxwellDiff (hdiff x hx).2.1), hpot x hx, sub_zero]
      exact hMHS x hx
    have hsy := symJacSymm w x
    have hz : w x 2 = 0 := rfl
    have htr := (sec32_strain_proof ψ hψ x).2.1
    have h := pressureFreeVolume (Q x) (symJac w x) (Bp x) (w x) (p x) 0 0 hsy htr hz
    rw [hdiv, horizontalVertical, zero_add, hT]
    simp only [zero_mul, add_zero] at h
    rw [h, frobTrace _ _ hsy, Matrix.mul_sub, trace_sub, mul_vecMulVec, trace_vecMulVec,
      dotProduct_comm (symJac w x *ᵥ Bp x) (Bp x)]
    rfl
  · intro x hx h0
    obtain ⟨hx0, hx1, hb⟩ := hpin x hx h0
    have hz : w x 2 = 0 := rfl
    rw [hT, pressureFreeBoundary _ _ (Bobs x) _ _ (hx0.trans (mul_comm _ _))
      (hx1.trans (mul_comm _ _)) hb hz]
    simp [dotProduct, Fin.sum_univ_three, hz, mul_assoc]

end SolarMHSVirial

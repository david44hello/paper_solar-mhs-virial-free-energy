-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import SolarMHSVirial.Proofs.ShearMatrix
public import SolarMHSVirial.Proofs.ShearScalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

namespace SolarMHSVirial
open Filter
open MeasureTheory Matrix

def flux (T : Vec3 → Mat3) (w : Vec3 → Vec3) (j : Fin 3) (x : Vec3) :=
  ∑ i, w x i * T x i j

theorem fluxDiff {T : Vec3 → Mat3} {w : Vec3 → Vec3} {x : Vec3}
    (ht : ∀ i j, DifferentiableAt ℝ (fun y => T y i j) x)
    (hw : DifferentiableAt ℝ w x) (j : Fin 3) :
    DifferentiableAt ℝ (flux T w j) x :=
  DifferentiableAt.fun_sum fun i _ =>
    ((hasFDerivAt_pi'.mp hw.hasFDerivAt i).differentiableAt).mul (ht i j)

theorem fluxDivergence {T : Vec3 → Mat3} {w : Vec3 → Vec3} {x : Vec3}
    (ht : ∀ i j, DifferentiableAt ℝ (fun y => T y i j) x)
    (hw : DifferentiableAt ℝ w x) (hs : (T x).IsSymm) :
    ∑ j, fderiv ℝ (flux T w j) x (Pi.single j 1) =
      w x ⬝ᵥ divMat T x + frob (T x) (symJac w x) := by
  have hwd := fun i => (hasFDerivAt_pi'.mp hw.hasFDerivAt i).differentiableAt
  have hpiece (j : Fin 3) : fderiv ℝ (flux T w j) x (Pi.single j 1) =
      ∑ i, (w x i * fderiv ℝ (fun y => T y i j) x (Pi.single j 1) +
        T x i j * pd w x i j) := by
    unfold flux
    rw [fderiv_fun_sum (A := fun i y => w y i * T y i j)
      (fun i _ => (hwd i).mul (ht i j)), _root_.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [fderiv_fun_mul (hwd i) (ht i j), fderiv_apply hw i]
    rfl
  have hsym : (∑ i, ∑ j, T x i j * pd w x i j) = frob (T x) (symJac w x) := by
    have he : (∑ i, ∑ j, T x i j * pd w x j i) = ∑ i, ∑ j, T x i j * pd w x i j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [show T x j i = T x i j from congrFun (congrFun hs.eq i) j]
    simp only [frob, symJac, ← mul_div_assoc, mul_add]
    simp only [← Finset.sum_div, Finset.sum_add_distrib, he]
    ring
  simp_rw [hpiece]
  rw [Finset.sum_comm, ← hsym]
  simp [dotProduct, divMat, Finset.mul_sum, Finset.sum_add_distrib]

theorem faceMembership {a b : Vec3} {j : Fin 3} {z : ℝ} {y : Fin 2 → ℝ}
    (hz : z ∈ Set.Icc (a j) (b j))
    (hy : y ∈ Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove)) :
    (j.insertNth z y : Vec3) ∈ Set.Icc a b :=
  ⟨Fin.le_insertNth_iff.mpr ⟨hz.1, hy.1⟩, Fin.insertNth_le_iff.mpr ⟨hz.2, hy.2⟩⟩

/-- The open box differs from the closed box by a null set. -/
theorem aeOpenBox (a b : Vec3) :
    ∀ᵐ x ∂volume.restrict (Set.Icc a b), x ∈ Set.pi Set.univ (fun i => Set.Ioo (a i) (b i)) := by
  have he : Set.pi Set.univ (fun i => Set.Ioo (a i) (b i)) =ᵐ[volume] Set.Icc a b := by
    rw [volume_pi]
    exact Measure.univ_pi_Ioo_ae_eq_Icc
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [he] with x hx
  exact (iff_of_eq hx).mpr

/-- A box version of the stress Green identity. The only nonzero boundary
term is the bottom face, whose outward normal is minus the vertical vector. -/
theorem boxGreen {a b : Vec3} (hab : a ≤ b) (T : Vec3 → Mat3) (w : Vec3 → Vec3)
    (source boundary : Vec3 → ℝ)
    (ht : ∀ x ∈ Set.pi Set.univ (fun i => Set.Ioo (a i) (b i)), ∀ i j,
      DifferentiableAt ℝ (fun y => T y i j) x)
    (hw : ∀ x, DifferentiableAt ℝ w x)
    (hs : ∀ x, (T x).IsSymm)
    (hwall : ∀ x ∈ Set.Icc a b,
      (x 0 = a 0 ∨ x 0 = b 0 ∨ x 1 = a 1 ∨ x 1 = b 1 ∨ x 2 = b 2) → w x = 0)
    (hc : ContinuousOn (fun x => T x *ᵥ w x) (Set.Icc a b))
    (hi : IntegrableOn source (Set.Icc a b))
    (hsrc : ∀ x ∈ Set.pi Set.univ (fun i => Set.Ioo (a i) (b i)),
      w x ⬝ᵥ divMat T x + frob (T x) (symJac w x) = source x)
    (hbot : ∀ x ∈ Set.Icc a b, x 2 = a 2 → w x ⬝ᵥ T x *ᵥ zhat = boundary x) :
    boxBottomIntegral a b boundary = -∫ x in Set.Icc a b, source x := by
  let D := fun j x => fderiv ℝ (flux T w j) x
  have he : (fun x => ∑ j, D j x (Pi.single j 1)) =ᵐ[volume.restrict (Set.Icc a b)] source := by
    filter_upwards [aeOpenBox a b] with x hx
    exact (fluxDivergence (ht x hx) (hw x) (hs x)).trans (hsrc x hx)
  have hd := fun x hx => fluxDiff (ht x hx) (hw x)
  have hi' := (integrable_congr he).mpr hi
  have hf (j : Fin 3) : ContinuousOn (flux T w j) (Set.Icc a b) := by
    have heq : flux T w j = fun x => (T x *ᵥ w x) j := by
      ext x
      simp only [flux, mulVec, dotProduct]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm, show T x i j = T x j i from congrFun (congrFun (hs x).eq j) i]
    rw [heq]
    exact (continuous_apply j).comp_continuousOn hc
  rw [← integral_congr_ae he,
    integral_divergence_of_hasFDerivAt_off_countable' a b hab (flux T w) D ∅
      Set.countable_empty hf (fun x hx j => (hd x hx.1 j).hasFDerivAt) hi']
  have hz (j : Fin 3) (z : ℝ) (hz : z ∈ Set.Icc (a j) (b j))
      (he : z = b j ∨ (j ≠ 2 ∧ z = a j)) :
      (∫ y in Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove), flux T w j (j.insertNth z y)) = 0 := by
    have hfz : Set.EqOn (fun y => flux T w j (j.insertNth z y))
        (fun _ => (0 : ℝ)) (Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove)) := by
      intro y hy
      have zero : w (j.insertNth z y) = 0 := by
        apply hwall _ (faceMembership hz hy)
        have he' : (j.insertNth z y : Vec3) j = b j ∨
            (j ≠ 2 ∧ (j.insertNth z y : Vec3) j = a j) := by simpa using he
        clear he
        fin_cases j <;> simp only [Fin.zero_eta, Fin.reduceFinMk, ne_eq, not_true_eq_false,
          false_and, or_false] at he' <;> tauto
      simp [flux, zero]
    rw [setIntegral_congr_fun measurableSet_Icc hfz]
    simp
  rw [Finset.sum_eq_single (2 : Fin 3)]
  · rw [hz 2 (b 2) ⟨hab 2, le_rfl⟩ (.inl rfl), zero_sub, neg_neg, boxBottomIntegral]
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    have hx : (Fin.insertNth (2 : Fin 3) (a 2) y : Vec3) ∈ Set.Icc a b :=
      faceMembership ⟨le_rfl, hab 2⟩ hy
    dsimp only
    rw [← hbot _ hx (by simp)]
    simp [flux, dotProduct, mulVec, zhat, Fin.sum_univ_three]
  · intro j _ hj
    rw [hz j (b j) ⟨hab j, le_rfl⟩ (.inl rfl), hz j (a j) ⟨le_rfl, hab j⟩
      (.inr ⟨hj, rfl⟩), sub_zero]
  · simp

end SolarMHSVirial

namespace SolarMHSVirial
open Matrix

/-- Symmetry of mixed partial derivatives for a twice continuously
differentiable stream function. -/
theorem streamMixed {ψ : Vec3 → ℝ} {x : Vec3} (h : ContDiffAt ℝ 2 ψ x)
    (i j : Fin 3) : pd2 ψ x i j = pd2 ψ x j i := by
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he (v : Vec3) := fderiv_clm_apply hd (differentiableAt_const v)
  simp only [pd2, he, fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact h.isSymmSndFDerivAt (by simp) _ _

/-- The stream-function test is horizontal and divergence-free. Along
with these cancellations we get all six independent strain components. -/
theorem streamComponents {ψ : Vec3 → ℝ} {x : Vec3} (h : ContDiffAt ℝ 2 ψ x) :
    let w := testField ψ
    let S := symJac w x
    DifferentiableAt ℝ w x ∧ w x 2 = 0 ∧ div w x = 0 ∧ S.trace = 0 ∧
      S 0 0 = -pd2 ψ x 0 1 ∧ S 1 1 = pd2 ψ x 0 1 ∧ S 2 2 = 0 ∧
      S 0 1 = (pd2 ψ x 0 0 - pd2 ψ x 1 1) / 2 ∧
      S 0 2 = -pd2 ψ x 1 2 / 2 ∧ S 1 2 = pd2 ψ x 0 2 / 2 := by
  intro w S
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hp (j : Fin 3) : DifferentiableAt ℝ (fun y => fderiv ℝ ψ y (Pi.single j 1)) x :=
    hd.clm_apply (differentiableAt_const _)
  have hw : DifferentiableAt ℝ w x := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · exact (hp 1).neg
    · exact hp 0
    · exact differentiableAt_const _
  have he (i j : Fin 3) : pd w x i j =
      fderiv ℝ (fun y => w y i) x (Pi.single j 1) := by rw [fderiv_apply hw i]; rfl
  have h0 (j : Fin 3) : pd w x 0 j = -pd2 ψ x j 1 := by
    rw [he]
    simp [w, testField, pd2, fderiv_fun_neg]
  have h1 (j : Fin 3) : pd w x 1 j = pd2 ψ x j 0 := he 1 j
  have h2 (j : Fin 3) : pd w x 2 j = 0 := by rw [he]; simp [w, testField]
  refine ⟨hw, rfl, ?_⟩
  simp only [S, symJac, div, trace, diag_apply, Fin.sum_univ_three, h0, h1, h2,
    streamMixed h 1 0, streamMixed h 2 1, streamMixed h 2 0]
  repeat' first | constructor | ring

end SolarMHSVirial

namespace SolarMHSVirial
open Matrix Real MeasureTheory Filter Topology

theorem sec32_strain_proof (ψ : Vec3 → ℝ) (hψ : ContDiff ℝ 2 ψ) (x : Vec3) :
    symJac (testField ψ) x =
        !![-(pd2 ψ x 0 1), (pd2 ψ x 0 0 - pd2 ψ x 1 1) / 2, -(pd2 ψ x 1 2) / 2;
           (pd2 ψ x 0 0 - pd2 ψ x 1 1) / 2, pd2 ψ x 0 1, pd2 ψ x 0 2 / 2;
           -(pd2 ψ x 1 2) / 2, pd2 ψ x 0 2 / 2, 0] ∧
      (symJac (testField ψ) x).trace = 0 ∧ div (testField ψ) x = 0 := by
  obtain ⟨_, _, hd, ht, h00, h11, h22, h01, h02, h12⟩ :=
    streamComponents (hψ.contDiffAt (x := x))
  have hs (i j : Fin 3) : symJac (testField ψ) x j i = symJac (testField ψ) x i j := by
    simp [symJac, add_comm]
  refine ⟨?_, ht, hd⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hs 0 1, hs 0 2, hs 1 2, h00, h11, h22, h01, h02, h12]

theorem thm2A_stress_split_proof (Bp b : Vec3) :
    maxwellStress (Bp + b) = maxwellStress Bp + linStress Bp b + maxwellStress b := by
  ext i j
  simp only [maxwellStress, linStress, add_dotProduct, dotProduct_add, dotProduct_comm b Bp,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, vecMulVec_apply, Pi.add_apply,
    smul_eq_mul]
  ring

theorem thm2A_contractions_proof (Bp b : Vec3) (S : Mat3) (hS : S.IsSymm) (htr : S.trace = 0)
    (p : ℝ) :
    frob (linStress Bp b) S = (1 / (2 * π)) * (b ⬝ᵥ (S *ᵥ Bp)) ∧
      frob (maxwellStress b) S = (1 / (4 * π)) * (b ⬝ᵥ (S *ᵥ b)) ∧
      frob (p • (1 : Mat3)) S = 0 := by
  have he : (S *ᵥ b) ⬝ᵥ Bp = b ⬝ᵥ S *ᵥ Bp := by
    rw [dotProduct_comm]
    simpa only [hS.eq] using dotProduct_transpose_mulVec S Bp b
  simp only [frobTrace _ _ hS, maxwellStress, linStress, Matrix.mul_sub, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_one, mul_vecMulVec, trace_smul, trace_add, trace_sub,
    trace_vecMulVec, htr, smul_eq_mul, he, dotProduct_comm (S *ᵥ b) b,
    dotProduct_comm (S *ᵥ Bp) b]
  exact ⟨by ring, by ring, by ring⟩

theorem thm2A_boundary_terms_proof (Bp b w : Vec3) (p : ℝ) (hw : w 2 = 0) (hb : b 2 = 0) :
    w ⬝ᵥ (maxwellStress b *ᵥ zhat) = 0 ∧
      w ⬝ᵥ (linStress Bp b *ᵥ zhat) = (1 / (4 * π)) * ((w 0 * b 0 + w 1 * b 1) * Bp 2) ∧
      w ⬝ᵥ ((p • (1 : Mat3)) *ᵥ zhat) = 0 := by
  simp [maxwellStress, linStress, dotProduct, mulVec, zhat, Fin.sum_univ_three,
    vecMulVec_apply, Matrix.one_apply, hw, hb]
  ring

theorem thm2A_root_bound_proof (C1 C2 I E : ℝ) (hC1 : 0 ≤ C1) (hC2 : 0 < C2) (hE : 0 ≤ E)
    (h : |I| ≤ C1 * Real.sqrt E + C2 * E) :
    closedFormLB C1 C2 I ≤ E ∧ (I ≠ 0 → 0 < closedFormLB C1 C2 I) := by
  exact SolarMHSVirial.Shear.shearQuadratic hC1 hC2 hE h

theorem thm2A_arcade_proof (W Epot Epol Etor Efree : ℝ) (hEpot : 0 < Epot) (hpol : Epot ≤ Epol)
    (htor : 0 ≤ Etor) (hW : 0 ≤ W) (hWb : W ≤ 2 * Real.sqrt (Etor * Epol))
    (hfree : Efree = Epol + Etor - Epot) : arcadeLB W Epot ≤ Efree := by
  obtain ⟨hlo, hhi⟩ := SolarMHSVirial.Shear.arcadeEnvelope hEpot.le hpol htor hW hWb
  rw [hfree, add_comm Epol Etor, arcadeLB]
  split
  · exact hlo ‹_›
  · exact hhi (le_of_not_ge ‹_›)

end SolarMHSVirial
